import Transducers.Interface
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# The history transducer of an interface

An interface is the interface of a transducer whose state at time `d` is the history so far: the
actions and observations up to time `d`. To have a single state space, the history is stored as
the time `d` together with a pair of paths `(T → A) × (T → O)`, continued after time `d` by the
initial state (`Hist T A O`).

The run of the transducer is a deterministic function `histPath` of the observations. For it to be
causal and Markov, the observations after each time `d` must be drawn from a kernel that only sees
the actions and the observations up to `d`: a *future kernel* of the interface at `d`
(`Interface.IsFutureKernel`). Given future kernels at every time:
* up to time `d`, the history is read off the actions and observations up to time `d`;
* after time `d`, it is read off the state at time `d` and the later actions and observations.

Future kernels are conditional kernels of the interface. They exist when time is countable and the
observations live in a standard Borel space (`Interface.hasFutureKernels_of_countable`). For
interfaces given step by step over `ℕ`, they come from the Ionescu-Tulcea construction instead,
with no assumption on the observations (`StepInterface.toTransducer`).

## Main results

* `Interface.IsFutureKernel`, `Interface.HasFutureKernels`: future kernels.
* `Interface.toTransducer`: the history transducer of an interface with future kernels.
* `Interface.interface_toTransducer`: from every initial state, its interface is `I`.
* `Interface.hasFutureKernels_of_countable`: over a countable time, with standard Borel
  observations, every interface has future kernels.
* `Interface.exists_transducer`: so every such interface is the interface of a transducer started
  in some state.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel

noncomputable section

variable {T A O : Type} [LinearOrder T] [MeasurableSpace T] [MeasurableSpace A] [MeasurableSpace O]

/-! ### Histories -/

/-- The states of the history transducer: a time `d`, and the actions and observations up to
time `d` (continued arbitrarily after `d`). -/
abbrev Hist (T A O : Type) := T × (T → A) × (T → O)

/-- The run of the history transducer from the initial state `s`, on actions `a` and observations
`o`: at time `d` the state is the history up to time `d`, continued by `s`. -/
def histPath (s : Hist T A O) (a : T → A) (o : T → O) : T → (Hist T A O) × O :=
  fun d ↦ ((d, padAfter d a s.2.1, padAfter d o s.2.2), o d)

lemma measurable_histPath :
    Measurable fun p : ((Hist T A O) × (T → A)) × (T → O) ↦ histPath p.1.1 p.1.2 p.2 := by
  unfold histPath
  fun_prop

lemma measurable_histPath' (s : Hist T A O) (a : T → A) : Measurable (histPath s a) :=
  measurable_histPath.comp (measurable_prodMk_left (x := (s, a)))

omit [MeasurableSpace T] [MeasurableSpace A] [MeasurableSpace O] in
/-- The history up to time `d` only depends on the actions and observations up to time `d`. -/
lemma restrictIic_histPath (d : T) (s : Hist T A O) {a a' : T → A} {o o' : T → O}
    (ha : restrictIic d a = restrictIic d a') (ho : restrictIic d o = restrictIic d o') :
    restrictIic d (histPath s a o) = restrictIic d (histPath s a' o') := by
  funext e
  obtain ⟨e, he⟩ := e
  have hle : ∀ {β : Type} {x y : T → β}, restrictIic d x = restrictIic d y → ∀ i ≤ e, x i = y i :=
    fun h i hi ↦ congrFun h ⟨i, Set.mem_Iic.2 (hi.trans (Set.mem_Iic.1 he))⟩
  simp only [restrictIic, histPath]
  refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))
    (hle ho e le_rfl)
  all_goals
    simp only [padAfter]
    split_ifs with hi
    · first | exact hle ha i hi | exact hle ho i hi
    · rfl

omit [MeasurableSpace T] [MeasurableSpace A] [MeasurableSpace O] in
/-- After time `d`, continuing the histories by a state at time `d` instead of by the initial
state `s` makes no difference. -/
lemma restrictIoi_histPath (d : T) (s : Hist T A O) (m : T) (x a : T → A) (y o : T → O) :
    restrictIoi d (histPath (m, padAfter d x s.2.1, padAfter d y s.2.2) a o) =
      restrictIoi d (histPath s a o) := by
  funext e
  obtain ⟨e, he⟩ := e
  have he' : d < e := Set.mem_Ioi.1 he
  simp only [restrictIoi, histPath]
  refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))) rfl
  all_goals
    simp only [padAfter]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (h2.trans he'.le) h1

/-- The history up to time `d`, from the initial state `s`, the actions `a` and the observations
`v` up to time `d`. -/
def pastHist (d : T) (s : Hist T A O) (a : T → A) (v : Set.Iic d → O) :
    Set.Iic d → (Hist T A O) × O :=
  restrictIic d (histPath s a ((splitIicIoi d).symm (v, restrictIoi d s.2.2)))

lemma measurable_pastHist (d : T) :
    Measurable fun p : ((Hist T A O) × (T → A)) × (Set.Iic d → O) ↦
      pastHist d p.1.1 p.1.2 p.2 := by
  unfold pastHist histPath
  fun_prop

/-- The history after time `d`, from the state `z` at time `d`, the actions `c` and the
observations `w` after time `d`. -/
def futureHist (d : T) (z : Hist T A O) (c : Set.Ioi d → A) (w : Set.Ioi d → O) :
    Set.Ioi d → (Hist T A O) × O :=
  restrictIoi d (histPath z ((splitIicIoi d).symm (restrictIic d z.2.1, c))
    ((splitIicIoi d).symm (restrictIic d z.2.2, w)))

lemma measurable_futureHist (d : T) :
    Measurable fun p : ((Hist T A O) × (Set.Ioi d → A)) × (Set.Ioi d → O) ↦
      futureHist d p.1.1 p.1.2 p.2 := by
  unfold futureHist histPath
  fun_prop

namespace Interface

variable (I : Interface T A O)

/-! ### Future kernels -/

omit [MeasurableSpace T] in
/-- A **future kernel** of `I` at time `d`: the observations after `d` are drawn from `F`, given
the actions and the observations up to `d`. -/
def IsFutureKernel (I : Interface T A O) (d : T)
    (F : Kernel ((T → A) × (Set.Iic d → O)) (Set.Ioi d → O)) : Prop :=
  ∀ a, (I a).map (splitIicIoi d) =
    (I a).map (restrictIic d) ⊗ₘ F.comap (Prod.mk a) measurable_prodMk_left

omit [MeasurableSpace T] in
/-- An interface **has future kernels** if it has a Markov future kernel at every time. -/
def HasFutureKernels : Prop :=
  (d : T) → ∃ F : Kernel ((T → A) × (Set.Iic d → O)) (Set.Ioi d → O),
    IsMarkovKernel F ∧ I.IsFutureKernel d F

omit [MeasurableSpace T] in
/-- **Over a countable time, with standard Borel observations, every interface has future
kernels**: the conditional kernels of the observations after `d` given those up to `d`. -/
theorem hasFutureKernels_of_countable [Countable T] [StandardBorelSpace O] [Nonempty O] :
    I.HasFutureKernels := by
  intro d
  let κ : Kernel (T → A) ((Set.Iic d → O) × (Set.Ioi d → O)) :=
    I.toKernel.map (splitIicIoi d)
  have : IsMarkovKernel κ := IsMarkovKernel.map _ (MeasurableEquiv.measurable _)
  refine ⟨κ.condKernel, inferInstance, fun a ↦ ?_⟩
  have hdis := congrArg (fun k ↦ k a) (κ.disintegrate κ.condKernel)
  rw [compProd_apply_eq_compProd_sectR, Kernel.fst_apply, Kernel.map_apply _
    (MeasurableEquiv.measurable _), Measure.map_map measurable_fst
    (MeasurableEquiv.measurable _)] at hdis
  exact hdis.symm

/-! ### The history kernel -/

/-- The kernel of the history transducer: draw the observations from the interface, and record
the history in the state. -/
def histKernel : Kernel ((Hist T A O) × (T → A)) (T → (Hist T A O) × O) :=
  (Kernel.id ×ₖ I.toKernel.comap Prod.snd measurable_snd).map
    (fun p ↦ histPath p.1.1 p.1.2 p.2)

instance : IsMarkovKernel I.histKernel :=
  IsMarkovKernel.map _ measurable_histPath

lemma histKernel_apply (s : Hist T A O) (a : T → A) :
    I.histKernel (s, a) = (I a).map (histPath s a) := by
  rw [histKernel, map_id_prod_apply _ measurable_histPath, comap_apply]

/-- The past of the history kernel up to time `d`, given the initial state and the actions up to
time `d`. -/
def pastKernel (d : T) :
    Kernel ((Hist T A O) × (Set.Iic d → A)) (Set.Iic d → (Hist T A O) × O) :=
  (Kernel.id ×ₖ (I.toKernel.map (restrictIic d)).comap
      (fun p : (Hist T A O) × (Set.Iic d → A) ↦
        (splitIicIoi d).symm (p.2, restrictIoi d p.1.2.1)) (by fun_prop)).map
    (fun q ↦ pastHist d q.1.1 ((splitIicIoi d).symm (q.1.2, restrictIoi d q.1.1.2.1)) q.2)

lemma measurable_pastKernel_fun (d : T) :
    Measurable fun q : ((Hist T A O) × (Set.Iic d → A)) × (Set.Iic d → O) ↦
      pastHist d q.1.1 ((splitIicIoi d).symm (q.1.2, restrictIoi d q.1.1.2.1)) q.2 :=
  (measurable_pastHist d).comp
    (f := fun q : ((Hist T A O) × (Set.Iic d → A)) × (Set.Iic d → O) ↦
      ((q.1.1, (splitIicIoi d).symm (q.1.2, restrictIoi d q.1.1.2.1)), q.2))
    (by fun_prop)

instance (d : T) : IsMarkovKernel (I.pastKernel d) :=
  have : IsMarkovKernel (I.toKernel.map (restrictIic d)) :=
    IsMarkovKernel.map _ (measurable_restrictIic d)
  IsMarkovKernel.map _ (measurable_pastKernel_fun d)

lemma pastKernel_apply (d : T) (s : Hist T A O) (a : T → A) :
    I.pastKernel d (s, restrictIic d a) =
      ((I a).map (restrictIic d)).map (pastHist d s a) := by
  rw [pastKernel, map_id_prod_apply _ (measurable_pastKernel_fun d), comap_apply,
    Kernel.map_apply _ (measurable_restrictIic d), I.anticipationFree d _ a (by simp)]
  congr 1
  funext v
  exact restrictIic_histPath d s (by simp) rfl

/-- The future of the history kernel after time `d`, given the state at time `d` and the actions
after time `d`: draw the observations from the future kernel `F`, given the actions and
observations recorded in the state. -/
def futureKernel (d : T) (F : Kernel ((T → A) × (Set.Iic d → O)) (Set.Ioi d → O)) :
    Kernel ((Hist T A O) × (Set.Ioi d → A)) (Set.Ioi d → (Hist T A O) × O) :=
  (Kernel.id ×ₖ F.comap
      (fun p : (Hist T A O) × (Set.Ioi d → A) ↦
        ((splitIicIoi d).symm (restrictIic d p.1.2.1, p.2), restrictIic d p.1.2.2))
      (by fun_prop)).map
    (fun q ↦ futureHist d q.1.1 q.1.2 q.2)

omit [MeasurableSpace T] in
instance (d : T) (F : Kernel ((T → A) × (Set.Iic d → O)) (Set.Ioi d → O)) [IsMarkovKernel F] :
    IsMarkovKernel (futureKernel (T := T) (A := A) d F) :=
  IsMarkovKernel.map _ (measurable_futureHist d)

lemma futureKernel_apply (d : T) (F : Kernel ((T → A) × (Set.Iic d → O)) (Set.Ioi d → O))
    [IsMarkovKernel F] (z : Hist T A O) (c : Set.Ioi d → A) :
    futureKernel d F (z, c) =
      (F ((splitIicIoi d).symm (restrictIic d z.2.1, c), restrictIic d z.2.2)).map
        (futureHist d z c) := by
  rw [futureKernel, map_id_prod_apply _ (measurable_futureHist d), comap_apply]

/-- **The history kernel is causal and Markov**, as soon as the interface has future kernels. -/
theorem isCausalMarkov_histKernel (hI : I.HasFutureKernels) : I.histKernel.IsCausalMarkov := by
  intro d
  obtain ⟨F, hF, hsplit⟩ := hI d
  refine ⟨I.pastKernel d, futureKernel d F, inferInstance, inferInstance, fun s a ↦ ?_⟩
  let g : (Set.Iic d → O) → (Set.Ioi d → O) → Set.Ioi d → (Hist T A O) × O :=
    fun v w ↦ restrictIoi d (histPath s a ((splitIicIoi d).symm (v, w)))
  have hg : Measurable fun p : (Set.Iic d → O) × (Set.Ioi d → O) ↦ g p.1 p.2 := by
    unfold g histPath
    fun_prop
  have hpast : Measurable (pastHist d s a) :=
    (measurable_pastHist d).comp (measurable_prodMk_left (x := (s, a)))
  -- The history is read off the observations up to time `d` and after time `d`.
  have hread : splitIicIoi d ∘ histPath s a =
      (fun p ↦ (pastHist d s a p.1, g p.1 p.2)) ∘ splitIicIoi d := by
    funext o
    simp only [Function.comp_apply, splitIicIoi_apply, g, splitIicIoi_symm_restrict]
    exact Prod.ext (restrictIic_histPath d s rfl (by simp)) rfl
  -- After time `d`, the history only depends on the state at time `d`.
  have hfuture : ∀ v, (F.comap (Prod.mk a) measurable_prodMk_left v).map (g v) =
      (futureKernel d F).comap (fun z ↦ ((z ⟨d, Set.mem_Iic.2 le_rfl⟩).1, restrictIoi d a))
        (by fun_prop) (pastHist d s a v) := by
    intro v
    rw [comap_apply, comap_apply]
    change _ = futureKernel d F ((d, padAfter d a s.2.1,
      padAfter d ((splitIicIoi d).symm (v, restrictIoi d s.2.2)) s.2.2), restrictIoi d a)
    rw [futureKernel_apply]
    simp only [restrictIic_padAfter, splitIicIoi_symm_restrict, restrictIic_splitIicIoi_symm]
    congr 1
    funext w
    simp only [futureHist, g, restrictIic_padAfter, splitIicIoi_symm_restrict,
      restrictIic_splitIicIoi_symm]
    exact (restrictIoi_histPath d s _ _ _ _ _).symm
  rw [histKernel_apply, Measure.map_map (MeasurableEquiv.measurable _) (measurable_histPath' s a),
    hread, ← Measure.map_map (g := fun p ↦ (pastHist d s a p.1, g p.1 p.2))
      (f := splitIicIoi d) ((hpast.comp measurable_fst).prodMk hg)
      (MeasurableEquiv.measurable _),
    hsplit a, Measure.map_compProd_eq _ _ hpast hg _ hfuture, I.pastKernel_apply]

/-! ### The history transducer -/

/-- **The history transducer of an interface** with future kernels. Its state at time `d` is the
history of actions and observations up to time `d`. -/
def toTransducer (hI : I.HasFutureKernels) : Transducer T A O where
  S := Hist T A O
  K := ⟨I.histKernel, inferInstance⟩
  causalMarkov := I.isCausalMarkov_histKernel hI

/-- From every initial state, the history transducer has the kernel of the interface. -/
theorem coe_interface_toTransducer (hI : I.HasFutureKernels) (s : Hist T A O) :
    ↑((I.toTransducer hI).interface s) = (I : Kernel (T → A) (T → O)) := by
  ext1 a
  erw [Transducer.interface_apply (t := I.toTransducer hI) (s := s)]
  change (I.histKernel (s, a)).map (fun (y : T → (Hist T A O) × O) n ↦ (y n).2) = _
  rw [histKernel_apply, Measure.map_map (by fun_prop) (measurable_histPath' s a)]
  exact Measure.map_id

/-- **From every initial state, the history transducer has the interface `I`.** -/
theorem interface_toTransducer (hI : I.HasFutureKernels) (s : Hist T A O) :
    (I.toTransducer hI).interface s = I :=
  Interface.ext (I.coe_interface_toTransducer hI s)

/-- **Every interface over a countable time, with standard Borel observations, is the interface
of a transducer** started in some state. -/
theorem exists_transducer [Countable T] [StandardBorelSpace O] [Nonempty O] [Nonempty T]
    [Nonempty A] : ∃ (t : Transducer T A O) (s : t.S), t.interface s = I := by
  obtain ⟨s⟩ : Nonempty (Hist T A O) := inferInstance
  exact ⟨I.toTransducer I.hasFutureKernels_of_countable, s,
    I.interface_toTransducer I.hasFutureKernels_of_countable s⟩

end Interface
