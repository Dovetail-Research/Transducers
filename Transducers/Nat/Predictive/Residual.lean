import Transducers.Nat.InterfaceFuture
import Transducers.Nat.Predictive.Sequences

/-!
# Residual interfaces

A *finite history* `h` is a number `h.1` of steps, with the actions and observations at times `0, …,
h.1 - 1`. The *residual* of an interface `I` at `h` (the paper's `I_h`, Eq. (4)) is the law of the
observations after `h`, given the actions after `h`, re-indexed to start at time `0`.

The paper defines `I_h` by conditioning on `h`, which only determines it when `h` has positive
probability. Instead we read the residual off the Ionescu-Tulcea trajectory of `I`: lay `h` out as
the trajectory up to time `h.1`, and run `Kernel.traj` from there. This is defined for every
history, and involves no choice of conditional law.

Everything in this file follows from one identity, `StepInterface.resid_map_splitFin`: after `h`,
the next `j` observations are drawn from `StepInterface.horizon`, which only sees the next `j`
actions, and the observations after them from the residual at the extended history. Its consequences
are:

* the next `j` observations only depend on the next `j` actions
  (`StepInterface.resid_map_restrictFin`), so the steps `u` have a probability
  `StepInterface.extProb h u` after `h`;
* the chain rule `StepInterface.resid_cylinder`: the probability of the steps `u` followed by an
  event `B` is `extProb h u` times the probability of `B` under the residual at `h` extended by `u`;
* at extensions of positive probability, the residual is the conditional law of Eq. (4)
  (`StepInterface.condResid_resid`).

## Main results

* `StepInterface.resid`: the residual of an interface at a finite history.
* `StepInterface.resid_map_splitFin`: splitting the residual after `j` steps.
* `StepInterface.resid_cylinder`, `StepInterface.extProb_append`: the chain rule.
* `StepInterface.condResid_resid`: the residual agrees with Eq. (4).
-/

open MeasureTheory ProbabilityTheory Finset Preorder ProbabilityTheory.Kernel

open scoped ENNReal

noncomputable section

variable {A O : Type}

/-! ### Finite histories -/

/-- A finite history: a number `k` of steps, with the actions and observations at times
`0, …, k - 1`. -/
abbrev FinHist (A O : Type) := Σ k : ℕ, (Fin k → A) × (Fin k → O)

namespace FinHist

/-- The empty history. -/
def empty : FinHist A O := ⟨0, Fin.elim0, Fin.elim0⟩

/-- The history `h` followed by the history `u`. -/
def append (h u : FinHist A O) : FinHist A O :=
  ⟨h.1 + u.1, Fin.append h.2.1 u.2.1, Fin.append h.2.2 u.2.2⟩

/-- A single step: the action `x` and the observation `y`. -/
def single (x : A) (y : O) : FinHist A O := ⟨1, fun _ ↦ x, fun _ ↦ y⟩

/-- The history of the first `n` steps of the actions `a` and the observations `o`. -/
def pref (n : ℕ) (a : ℕ → A) (o : ℕ → O) : FinHist A O := ⟨n, restrictFin n a, restrictFin n o⟩

lemma append_eq_self (h : FinHist A O) (b : Fin 0 → A) (w : Fin 0 → O) :
    h.append ⟨0, b, w⟩ = h := by
  refine Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))
  all_goals
    simp only [append]
    exact fin_append_apply_of_lt _ _ i i.isLt

lemma pref_succ (n : ℕ) (a : ℕ → A) (o : ℕ → O) :
    pref (n + 1) a o = (pref n a o).append (single (a n) (o n)) := by
  have key : ∀ {β : Type} (x : ℕ → β),
      restrictFin (n + 1) x = Fin.append (restrictFin n x) (fun _ : Fin 1 ↦ x n) := fun x ↦ by
    rw [restrictFin_succ, Fin.append_right_eq_snoc]
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (key a) (key o)))

lemma append_pref_succ (h : FinHist A O) (a : ℕ → A) (o : ℕ → O) (n : ℕ) :
    h.append (pref (n + 1) a o) = (h.append (pref n a o)).append (single (a n) (o n)) := by
  have key : ∀ {β : Type} (b : Fin h.1 → β) (x : ℕ → β),
      Fin.append b (restrictFin (n + 1) x) =
        (Fin.append (m := h.1 + n) (n := 1) (Fin.append b (restrictFin n x)) (fun _ ↦ x n) :
          Fin (h.1 + (n + 1)) → β) := fun b x ↦ by
    rw [restrictFin_succ, Fin.append_snoc, Fin.append_right_eq_snoc]
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (key _ _) (key _ _)))

end FinHist

variable [MeasurableSpace A] [MeasurableSpace O]

namespace StepInterface

variable (I : StepInterface A O)

/-! ### Residuals -/

/-- The observations of a trajectory of `traj I.step` from time `k` on. -/
def obsFrom (k : ℕ) (ω : Π n, (ℕ → A) × (Fin n → O)) : ℕ → O := fun n ↦ obsOf ω (k + n)

@[fun_prop]
lemma measurable_obsFrom (k : ℕ) : Measurable (obsFrom (A := A) (O := O) k) :=
  Measurable.of_eval fun n ↦ (measurable_pi_apply (k + n)).comp measurable_obsOf

/-- The observations from time `k` on, given the trajectory up to time `k`: run `traj` from
time `k`. -/
def trajObs (k : ℕ) : Kernel (Π i : Iic k, (ℕ → A) × (Fin i → O)) (ℕ → O) :=
  (traj (X := fun n ↦ (ℕ → A) × (Fin n → O)) I.step k).map (obsFrom k)

instance (k : ℕ) : IsMarkovKernel (I.trajObs k) :=
  IsMarkovKernel.map _ (measurable_obsFrom k)

lemma trajObs_apply (k : ℕ) (x : Π i : Iic k, (ℕ → A) × (Fin i → O)) :
    I.trajObs k x = (traj (X := fun n ↦ (ℕ → A) × (Fin n → O)) I.step k x).map (obsFrom k) :=
  Kernel.map_apply _ (measurable_obsFrom k) _

lemma measurable_layout_glue {k : ℕ} (b : Fin k → A) (w : Fin k → O) :
    Measurable fun c : ℕ → A ↦ layout k (glue b c) w := by
  unfold layout
  fun_prop

/-- **The residual of `I` at the history `h`** (the paper's `I_h`): given the actions `c` after
`h`, lay out `h` followed by `c` as the trajectory up to time `h.1`, and read off the observations
from time `h.1` on. -/
def resid (h : FinHist A O) : Kernel (ℕ → A) (ℕ → O) :=
  (I.trajObs h.1).comap (fun c ↦ layout h.1 (glue h.2.1 c) h.2.2) (measurable_layout_glue _ _)

instance (h : FinHist A O) : IsMarkovKernel (I.resid h) :=
  IsMarkovKernel.comap _ _

lemma resid_apply (h : FinHist A O) (c : ℕ → A) :
    I.resid h c = I.trajObs h.1 (layout h.1 (glue h.2.1 c) h.2.2) :=
  rfl

/-- The residual at the empty history is the observation kernel. -/
lemma resid_empty : I.resid FinHist.empty = I.obsKernel := by
  ext1 c
  have hstart : layout 0 c (Fin.elim0 : Fin 0 → O) = start c := by
    funext i
    refine Prod.ext rfl (funext fun j ↦ ?_)
    exact absurd (j.2.trans_le (mem_Iic.1 i.2)) j.val.not_lt_zero
  have hobs : obsFrom (A := A) (O := O) 0 = obsOf := by
    funext ω n
    simp only [obsFrom, Nat.zero_add]
  rw [resid_apply, FinHist.empty, glue_elim0, trajObs_apply, obsKernel_apply_traj, hstart, hobs]

/-- The residual at `h` extended by the actions `b` and the observations `v`, as a kernel in `v`. -/
def residAfter (h : FinHist A O) {j : ℕ} (b : Fin j → A) (c : ℕ → A) :
    Kernel (Fin j → O) (ℕ → O) :=
  (I.trajObs (h.1 + j)).comap
    (fun v ↦ layout (h.1 + j) (glue (Fin.append h.2.1 b) c) (Fin.append h.2.2 v))
    ((measurable_layout _ _).comp (measurable_fin_append_right _))

instance (h : FinHist A O) {j : ℕ} (b : Fin j → A) (c : ℕ → A) :
    IsMarkovKernel (I.residAfter h b c) :=
  IsMarkovKernel.comap _ _

lemma residAfter_apply (h : FinHist A O) {j : ℕ} (b : Fin j → A) (c : ℕ → A) (v : Fin j → O) :
    I.residAfter h b c v = I.resid (h.append ⟨j, b, v⟩) c :=
  rfl

/-! ### The next observations -/

/-- **The law of the next `j` observations**, after `k` observations `w`, given the actions `b` up
to time `k + j`: draw them one by one from the interface. -/
def horizon (k : ℕ) : (j : ℕ) → (Fin (k + j) → A) → (Fin k → O) → Measure (Fin j → O)
  | 0, _, _ => Measure.dirac Fin.elim0
  | j + 1, b, w =>
    (horizon k j (Fin.init b) w ⊗ₘ (I.κ (k + j)).1.comap (fun v ↦ (b, Fin.append w v))
      (measurable_const.prodMk (measurable_fin_append_right w))).map (fun p ↦ Fin.snoc p.1 p.2)

lemma horizon_zero (k : ℕ) (b : Fin (k + 0) → A) (w : Fin k → O) :
    I.horizon k 0 b w = Measure.dirac Fin.elim0 :=
  rfl

lemma horizon_succ (k j : ℕ) (b : Fin (k + (j + 1)) → A) (w : Fin k → O) :
    I.horizon k (j + 1) b w =
      (I.horizon k j (Fin.init b) w ⊗ₘ (I.κ (k + j)).1.comap (fun v ↦ (b, Fin.append w v))
        (measurable_const.prodMk (measurable_fin_append_right w))).map
        (fun p ↦ Fin.snoc p.1 p.2) :=
  rfl

instance (k j : ℕ) (b : Fin (k + j) → A) (w : Fin k → O) :
    IsProbabilityMeasure (I.horizon k j b w) := by
  induction j with
  | zero => rw [horizon_zero]; infer_instance
  | succ j ih =>
    rw [horizon_succ]
    have := ih (Fin.init b)
    infer_instance

/-- The trajectory from time `k` up to time `k + j` is laid out from the next `j` observations,
drawn from `horizon`. -/
lemma partialTraj_layout (k j : ℕ) (a : ℕ → A) (w : Fin k → O) :
    partialTraj (X := fun n ↦ (ℕ → A) × (Fin n → O)) I.step k (k + j) (layout k a w) =
      (I.horizon k j (restrictFin (k + j) a) w).map
        (fun v ↦ layout (k + j) a (Fin.append w v)) := by
  induction j with
  | zero =>
    have hL : Measurable fun v : Fin 0 → O ↦ layout (k + 0) a (Fin.append w v) :=
      (measurable_layout _ _).comp (measurable_fin_append_right w)
    change partialTraj _ k k _ = _
    rw [partialTraj_self, Kernel.id_apply, horizon_zero, Measure.map_dirac' hL]
    congr 1
    funext i
    refine Prod.ext rfl (funext fun l ↦ ?_)
    simp only [layout]
    rw [fin_append_apply_of_lt _ _ _ (by have := l.isLt; have := mem_Iic.1 i.2; simp; omega)]
  | succ j ih =>
    have hL : Measurable fun v : Fin j → O ↦ layout (k + j) a (Fin.append w v) :=
      (measurable_layout _ _).comp (measurable_fin_append_right w)
    have hL' : Measurable fun v : Fin (j + 1) → O ↦
        layout (k + j + 1) a (Fin.append w v : Fin (k + (j + 1)) → O) :=
      (measurable_layout _ _).comp (measurable_fin_append_right w)
    change partialTraj (X := fun n ↦ (ℕ → A) × (Fin n → O)) I.step k (k + j + 1)
      (layout k a w) =
      (I.horizon k (j + 1) (restrictFin (k + j + 1) a) w).map
        (fun v : Fin (j + 1) → O ↦ layout (k + j + 1) a (Fin.append w v : Fin (k + (j + 1)) → O))
    rw [partialTraj_succ_eq_comp (Nat.le_add_right k j),
      Kernel.comp_apply, ih, Measure.bind_map hL.aemeasurable (Kernel.measurable _).aemeasurable,
      horizon_succ, Measure.map_map hL' measurable_fin_snoc, Measure.compProd_eq_comp_prod,
      Measure.map_comp _ _ (hL'.comp measurable_fin_snoc)]
    congr 1
    funext v
    rw [partialTraj_succ_self_layout, map_id_prod_apply _ (hL'.comp measurable_fin_snoc),
      comap_apply]
    congr 1
    funext o
    simp only [Function.comp_apply, Fin.append_snoc]

/-- The next `j` observations, read off the trajectory up to time `k + j`. -/
def firstObs (k j : ℕ) (x : Π i : Iic (k + j), (ℕ → A) × (Fin i → O)) : Fin j → O :=
  fun i ↦ (x ⟨k + i + 1, mem_Iic.2 (by have := i.isLt; omega)⟩).2 (Fin.last (k + i))

@[fun_prop]
lemma measurable_firstObs (k j : ℕ) : Measurable (firstObs (A := A) (O := O) k j) := by
  unfold firstObs
  fun_prop

omit [MeasurableSpace A] [MeasurableSpace O] in
lemma firstObs_layout (k j : ℕ) (a : ℕ → A) (w : Fin k → O) (v : Fin j → O) :
    firstObs k j (layout (k + j) a (Fin.append w v)) = v := by
  funext i
  simp only [firstObs, layout]
  rw [fin_append_apply_of_le _ _ _ (by simp)]
  congr 1
  ext
  simp

/-! ### Splitting the residual -/

/-- Splitting the observations from time `k` on after `j` more of them, at the level of the
trajectory: split it at time `k + j` with `partialTraj_compProd_traj`, and lay out its first part
with `partialTraj_layout`. -/
lemma trajObs_layout_map_splitFin (k j : ℕ) (a : ℕ → A) (w : Fin k → O) :
    (I.trajObs k (layout k a w)).map (splitFin j) =
      I.horizon k j (restrictFin (k + j) a) w ⊗ₘ
        (I.trajObs (k + j)).comap (fun v ↦ layout (k + j) a (Fin.append w v))
          ((measurable_layout _ _).comp (measurable_fin_append_right w)) := by
  set μ := I.horizon k j (restrictFin (k + j) a) w
  have hL : Measurable fun v : Fin j → O ↦ layout (k + j) a (Fin.append w v) :=
    (measurable_layout _ _).comp (measurable_fin_append_right w)
  calc (I.trajObs k (layout k a w)).map (splitFin j)
      = (traj (X := fun n ↦ (ℕ → A) × (Fin n → O)) I.step k (layout k a w)).map
          (fun ω ↦ (firstObs k j (frestrictLe (k + j) ω), obsFrom (k + j) ω)) := by
        rw [trajObs_apply, Measure.map_map (measurable_splitFin j) (measurable_obsFrom k)]
        congr 1
        funext ω
        refine Prod.ext rfl (funext fun n ↦ ?_)
        simp only [Function.comp_apply, splitFin, shiftBy, obsFrom, Nat.add_assoc]
    _ = (partialTraj (X := fun n ↦ (ℕ → A) × (Fin n → O)) I.step k (k + j) (layout k a w) ⊗ₘ
          traj (X := fun n ↦ (ℕ → A) × (Fin n → O)) I.step (k + j)).map
          (fun p ↦ (firstObs k j p.1, obsFrom (k + j) p.2)) := by
        rw [partialTraj_compProd_traj (Nat.le_add_right k j),
          Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
    _ = ((μ ⊗ₘ (traj (X := fun n ↦ (ℕ → A) × (Fin n → O)) I.step (k + j)).comap _ hL).map
          (fun p ↦ (layout (k + j) a (Fin.append w p.1), p.2))).map
          (fun p ↦ (firstObs k j p.1, obsFrom (k + j) p.2)) := by
        rw [partialTraj_layout, Measure.map_compProd_eq μ _ hL (g := fun _ ω ↦ ω) measurable_snd _
          fun v ↦ by rw [comap_apply, Measure.map_id']]
    _ = (μ ⊗ₘ (traj (X := fun n ↦ (ℕ → A) × (Fin n → O)) I.step (k + j)).comap _ hL).map
          (fun p ↦ ((fun v ↦ v) p.1, obsFrom (k + j) p.2)) := by
        have hLp : Measurable fun p : (Fin j → O) × (Π n, (ℕ → A) × (Fin n → O)) ↦
            (layout (k + j) a (Fin.append w p.1), p.2) := (hL.comp measurable_fst).prodMk
          measurable_snd
        rw [Measure.map_map (by fun_prop) hLp]
        congr 1
        funext p
        simp only [Function.comp_apply, firstObs_layout]
    _ = _ := by
        rw [Measure.map_compProd_eq μ _ (f := fun v : Fin j → O ↦ v) measurable_id'
          (g := fun _ ω ↦ obsFrom (k + j) ω) ((measurable_obsFrom _).comp measurable_snd)
          ((I.trajObs (k + j)).comap _ hL) fun v ↦ by
            rw [comap_apply, comap_apply, trajObs_apply], Measure.map_id']

/-- **Splitting the residual.** After the history `h`, on the actions `b` and then `c`, the next
`j` observations are drawn from `horizon`, and the observations after them from the residual at
the extended history. -/
theorem resid_map_splitFin (h : FinHist A O) {j : ℕ} (b : Fin j → A) (c : ℕ → A) :
    (I.resid h (glue b c)).map (splitFin j) =
      I.horizon h.1 j (Fin.append h.2.1 b) h.2.2 ⊗ₘ I.residAfter h b c := by
  rw [resid_apply, ← glue_append, trajObs_layout_map_splitFin, restrictFin_glue]
  rfl

/-- **The next `j` observations only depend on the next `j` actions**: they have law `horizon`. -/
theorem resid_map_restrictFin (h : FinHist A O) (j : ℕ) (a : ℕ → A) :
    (I.resid h a).map (restrictFin j) =
      I.horizon h.1 j (Fin.append h.2.1 (restrictFin j a)) h.2.2 := by
  have hs := congrArg Measure.fst (I.resid_map_splitFin h (restrictFin j a) (shiftBy j a))
  rw [glue_restrictFin_shiftBy, Measure.fst_compProd, Measure.fst,
    Measure.map_map measurable_fst (measurable_splitFin j)] at hs
  exact hs

lemma resid_glue_map_restrictFin (h : FinHist A O) {j : ℕ} (b : Fin j → A) (c : ℕ → A) :
    (I.resid h (glue b c)).map (restrictFin j) = I.horizon h.1 j (Fin.append h.2.1 b) h.2.2 := by
  rw [resid_map_restrictFin, restrictFin_glue]

lemma resid_map_restrictFin_congr (h : FinHist A O) (n : ℕ) {x y : ℕ → A}
    (hxy : ∀ i < n, x i = y i) :
    (I.resid h x).map (restrictFin n) = (I.resid h y).map (restrictFin n) := by
  rw [resid_map_restrictFin, resid_map_restrictFin,
    show restrictFin n x = restrictFin n y from funext fun i ↦ hxy i i.isLt]

/-! ### The chain rule -/

/-- The probability of the steps `u` after the history `h`. -/
def extProb (h u : FinHist A O) : ℝ≥0∞ :=
  I.horizon h.1 u.1 (Fin.append h.2.1 u.2.1) h.2.2 {u.2.2}

lemma extProb_ne_top (h u : FinHist A O) : I.extProb h u ≠ ∞ :=
  measure_ne_top _ _

variable [MeasurableSingletonClass O]

/-- The probability of the steps `⟨j, b, w⟩` after `h`, on any later actions `c`. -/
lemma extProb_eq (h : FinHist A O) {j : ℕ} (b : Fin j → A) (w : Fin j → O) (c : ℕ → A) :
    I.extProb h ⟨j, b, w⟩ = I.resid h (glue b c) (restrictFin j ⁻¹' {w}) := by
  rw [← Measure.map_apply (measurable_restrictFin j) (measurableSet_singleton w),
    resid_glue_map_restrictFin]
  rfl

/-- **The chain rule.** After `h`, the probability of the steps `⟨j, b, w⟩` followed by the event
`B` is the probability of the steps times the probability of `B` under the residual at `h`
extended by the steps. -/
theorem resid_cylinder (h : FinHist A O) {j : ℕ} (b : Fin j → A) (w : Fin j → O) (c : ℕ → A)
    {B : Set (ℕ → O)} (hB : MeasurableSet B) :
    I.resid h (glue b c) (restrictFin j ⁻¹' {w} ∩ shiftBy j ⁻¹' B) =
      I.extProb h ⟨j, b, w⟩ * I.resid (h.append ⟨j, b, w⟩) c B := by
  have e : (restrictFin j ⁻¹' {w} ∩ shiftBy j ⁻¹' B : Set (ℕ → O)) =
      splitFin j ⁻¹' ({w} ×ˢ B) := rfl
  rw [e, ← Measure.map_apply (measurable_splitFin j) ((measurableSet_singleton w).prod hB),
    resid_map_splitFin, Measure.compProd_apply_prod (measurableSet_singleton w) hB,
    lintegral_singleton, residAfter_apply, mul_comm]
  rfl

/-- **The chain rule for steps.** -/
theorem extProb_append [Nonempty A] (h u v : FinHist A O) :
    I.extProb h (u.append v) = I.extProb h u * I.extProb (h.append u) v := by
  obtain ⟨j, b, w⟩ := u
  obtain ⟨m, b', w'⟩ := v
  set c : ℕ → A := fun _ ↦ Classical.arbitrary A
  change I.extProb h ⟨j + m, Fin.append b b', Fin.append w w'⟩ = _
  rw [I.extProb_eq h _ _ c, I.extProb_eq _ b' w' c, glue_append,
    ← I.resid_cylinder h b w _ (measurable_restrictFin m (measurableSet_singleton w'))]
  congr 1
  ext o
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, restrictFin_add,
    fin_append_inj]

/-! ### The residual by conditioning -/

omit [MeasurableSingletonClass O] in
/-- **The residual of a kernel at a history by conditioning** (Eq. (4)): given the actions of `u`
and then `c`, condition on the observations of `u`, and drop the first `u.1` observations. -/
def _root_.ProbabilityTheory.Kernel.condResid (ν : Kernel (ℕ → A) (ℕ → O)) (u : FinHist A O)
    (c : ℕ → A) : Measure (ℕ → O) :=
  ((ν (glue u.2.1 c))[|restrictFin u.1 ⁻¹' {u.2.2}]).map (shiftBy u.1)

/-- **The residual is the conditional law.** After `h`, conditioning on steps `u` of positive
probability gives the residual at `h` extended by `u`. -/
theorem condResid_resid (h u : FinHist A O) (hu : I.extProb h u ≠ 0) :
    (I.resid h).condResid u = ⇑(I.resid (h.append u)) := by
  obtain ⟨j, b, w⟩ := u
  funext c
  ext B hB
  change ((I.resid h (glue b c))[|restrictFin j ⁻¹' {w}]).map (shiftBy j) B = _
  rw [Measure.map_apply (measurable_shiftBy j) hB,
    cond_apply (measurable_restrictFin j (measurableSet_singleton w)), ← I.extProb_eq h b w c,
    I.resid_cylinder h b w c hB, ← mul_assoc, ENNReal.inv_mul_cancel hu (I.extProb_ne_top _ _),
    one_mul]

end StepInterface
