import Transducers.Nat.Predictive.EpsilonMinimal
import Transducers.Nat.Predictive.EpsilonStationary
import Transducers.Stationary.Predictive

/-!
# Minimality of the ε-transducer among stationary transducers

The second part of [1] Proposition 1 for stationary transducers, with predictive in the sense of
`Transducer.IsPredictive` instead of the literal [1] Definition 6.

A transducer over `ℕ` is stationary when it is once moved to the positive times along
`Nat.succOrderIso`. Then after time `n` its observations are drawn from the interface of the state
at `n`, on the remaining actions. If it is also predictive, this interface is almost surely a
function of the observable past, and conditioning on a past of positive probability recovers it:
so the transducer is predictive in the sense of [1] Definition 6
(`Transducer.IsInterfacePredictive`), and the minimality of the ε-transducer applies.

Everything assumes countable actions and observations with measurable singletons. Countable
actions cannot be dropped: predictiveness only constrains the interface of a state along each
action path, and with uncountably many paths a state may deviate from the residual on a different
null set for each path.

## Main results

* `Transducer.IsStationary.map_futureObs_of_reindexIso`: after time `n`, the observations are drawn
  from the interface of the state at `n`.
* `Transducer.IsPredictive.isInterfacePredictive`: a stationary predictive transducer is predictive
  in the sense of [1] Definition 6.
* `Transducer.IsPredictive.isReduction_epsTransducer`: [1] Proposition 1, second part, for
  stationary transducers.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel

open scoped ENNReal

noncomputable section

variable {A O : Type} [MeasurableSpace A] [MeasurableSpace O]

/-! ### Laws of the first observations -/

/-- The observations of an anticipation-free kernel at times `< N` only depend on the actions at
times `< N`. -/
lemma ProbabilityTheory.Kernel.AnticipationFree.map_restrictFin_eq {ν : Kernel (ℕ → A) (ℕ → O)}
    [IsMarkovKernel ν] (hν : ν.AnticipationFree) {N : ℕ} {x x' : ℕ → A}
    (h : ∀ i < N, x i = x' i) : (ν x).map (restrictFin N) = (ν x').map (restrictFin N) := by
  rcases N with _ | N
  · ext1 S hS
    rw [Measure.map_apply (measurable_restrictFin 0) hS,
      Measure.map_apply (measurable_restrictFin 0) hS]
    rcases (Set.subsingleton_of_subsingleton (s := S)).eq_empty_or_singleton with rfl | ⟨w, rfl⟩
    · simp
    · rw [show restrictFin 0 ⁻¹' {w} = Set.univ from
        Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _, measure_univ, measure_univ]
  · exact hν.map_restrictFin N x x' fun i hi ↦ h i (by omega)

/-- The residual by conditioning of an anticipation-free kernel is anticipation-free: its
observations at times `< m` only depend on the actions at times `< m`. -/
lemma ProbabilityTheory.Kernel.AnticipationFree.condResid_congr [MeasurableSingletonClass O]
    {ν : Kernel (ℕ → A) (ℕ → O)} [IsMarkovKernel ν] (hν : ν.AnticipationFree) (u : FinHist A O)
    {m : ℕ} {c c' : ℕ → A} (hc : ∀ i < m, c i = c' i) {B : Set (Fin m → O)}
    (hB : MeasurableSet B) :
    ν.condResid u c (restrictFin m ⁻¹' B) = ν.condResid u c' (restrictFin m ⁻¹' B) := by
  obtain ⟨j, b, w⟩ := u
  -- Both conditioning events only depend on the first `j + m` observations.
  have hglue : ∀ i < j + m, glue b c i = glue b c' i := fun i hi ↦ by
    by_cases hij : i < j
    · exact glue_of_lt b c c' hij
    · simp only [glue, hij, dite_false]
      exact hc _ (by omega)
  have key : ∀ S, MeasurableSet S → ν (glue b c) (restrictFin (j + m) ⁻¹' S) =
      ν (glue b c') (restrictFin (j + m) ⁻¹' S) := fun S hS ↦ by
    rw [← Measure.map_apply (measurable_restrictFin _) hS,
      ← Measure.map_apply (measurable_restrictFin _) hS, hν.map_restrictFin_eq hglue]
  have hcast : Measurable fun x : Fin (j + m) → O ↦ fun i : Fin j ↦ x (Fin.castAdd m i) := by
    fun_prop
  have hnat : Measurable fun x : Fin (j + m) → O ↦ fun i : Fin m ↦ x (Fin.natAdd j i) := by
    fun_prop
  have hE : MeasurableSet (restrictFin j ⁻¹' {w} : Set (ℕ → O)) :=
    measurable_restrictFin j (measurableSet_singleton w)
  change ((ν (glue b c))[|restrictFin j ⁻¹' {w}]).map (shiftBy j) _ =
    ((ν (glue b c'))[|restrictFin j ⁻¹' {w}]).map (shiftBy j) _
  rw [Measure.map_apply (measurable_shiftBy j) (measurable_restrictFin m hB),
    Measure.map_apply (measurable_shiftBy j) (measurable_restrictFin m hB), cond_apply hE,
    cond_apply hE,
    show (restrictFin j ⁻¹' {w} : Set (ℕ → O)) =
      restrictFin (j + m) ⁻¹' ((fun x i ↦ x (Fin.castAdd m i)) ⁻¹' {w}) from rfl,
    show restrictFin (j + m) ⁻¹' ((fun x i ↦ x (Fin.castAdd m i)) ⁻¹' {w}) ∩
        shiftBy j ⁻¹' (restrictFin m ⁻¹' B) =
      restrictFin (j + m) ⁻¹' ((fun x i ↦ x (Fin.castAdd m i)) ⁻¹' {w} ∩
        (fun x i ↦ x (Fin.natAdd j i)) ⁻¹' B) from rfl,
    key _ (hcast (measurableSet_singleton w)),
    key _ ((hcast (measurableSet_singleton w)).inter (hnat hB))]

namespace Transducer

/-- The interface of a state, on a measurable set of observation paths. -/
lemma interface_apply_set (t : Transducer ℕ A O) (s : t.S) (a : ℕ → A) {X : Set (ℕ → O)}
    (hX : MeasurableSet X) : t.interface s a X = t (s, a) ((fun y i ↦ (y i).2) ⁻¹' X) := by
  rw [interface_apply, Measure.map_apply (by fun_prop) hX]

/-! ### Stationarity over `ℕ` -/

/-- **After time `n`, a stationary transducer draws its observations from the interface of the
state at `n`**, on the actions after `n`, jointly with the observations up to `n` and the state at
`n`. Here stationary means stationary once moved to the positive times along `Nat.succOrderIso`. -/
theorem IsStationary.map_futureObs_of_reindexIso {t : Transducer ℕ A O}
    (hst : (t.reindexIso Nat.succOrderIso).IsStationary) (n : ℕ) (s : t.S) (a : ℕ → A) :
    (t (s, a)).map (fun y ↦ ((pastObs n y, (y n).1), unshiftIoi n (futureObs n y))) =
      (t (s, a)).map (fun y ↦ (pastObs n y, (y n).1)) ⊗ₘ
        (t.toKernel.comap (fun p : (Set.Iic n → O) × t.S ↦ (p.2, unshiftIoi n (restrictIoi n a)))
          (by fun_prop)).map (fun w i ↦ (w i).2) := by
  set e := Nat.succOrderIso with he
  set t' := t.reindexIso e
  set d := e n
  let a' : Set.Ioi (0 : ℕ) → A := pullPath e.symm a
  have ha' : pullPath e a' = a := rfl
  have hK : ∀ z b, t' (z, b) = (t (z, pullPath e b)).map (pullPath e.symm) :=
    fun z b ↦ t.reindex_K_apply e.to_galoisConnection e.symm.strictMono z b
  -- Read the past and the future of `t'` at `d` in the times of `t`.
  have hP : Set.MapsTo e (Set.Iic n) (Set.Iic d) := fun _ hi ↦ e.monotone hi
  let P : (Set.Iic d → O) → (Set.Iic n → O) := hP.pull
  let R : (Set.Ioi (0 : ℕ) → O) → ℕ → O := pullPath e
  have hPm : Measurable P := by fun_prop
  have hRm : Measurable R := by fun_prop
  have hobs : Measurable fun w : Set.Ioi (0 : ℕ) → t.S × O ↦ fun x ↦ (w x).2 := by fun_prop
  let κ := (t.toKernel.comap (fun p : (Set.Iic n → O) × t.S ↦ (p.2, unshiftIoi n (restrictIoi n a)))
    (by fun_prop)).map (fun w i ↦ (w i).2)
  have hR := Measure.map_compProd_eq ((t' (s, a')).map fun y ↦ (pastObs d y, (y d).1))
    ((t'.toKernel.comap (fun p : (Set.Iic d → O) × t'.S ↦ (p.2, shiftAfter d a'))
      (by fun_prop)).map fun w x ↦ (w x).2) (f := fun x ↦ (P x.1, x.2)) (by fun_prop)
    (g := fun _ w ↦ R w) (hRm.comp measurable_snd) κ fun x ↦ by
      rw [Kernel.map_apply _ hobs, comap_apply, hK, Measure.map_map hobs (by fun_prop),
        Measure.map_map hRm (hobs.comp (by fun_prop)), Kernel.map_apply _ (by fun_prop),
        comap_apply]
      rfl
  beta_reduce at hR
  have h := congrArg (Measure.map fun q ↦ ((P q.1.1, q.1.2), R q.2)) (hst.map_pastObs d s a')
  rw [hR, hK, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop)
    (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h

/-! ### Predictive in the sense of [1] Definition 6 -/

variable [Countable A] [MeasurableSingletonClass A] [Countable O] [MeasurableSingletonClass O]

omit [MeasurableSingletonClass A] in
/-- **A stationary predictive transducer is predictive in the sense of [1] Definition 6.** -/
theorem IsPredictive.isInterfacePredictive {t : Transducer ℕ A O}
    (hst : (t.reindexIso Nat.succOrderIso).IsStationary) (hp : t.IsPredictive) :
    t.IsInterfacePredictive := by
  intro s n a
  set b := restrictFin (n + 1) a
  have hobs : Measurable fun y : ℕ → t.S × O ↦ fun i ↦ (y i).2 := by fun_prop
  have hπ : Measurable fun y : ℕ → t.S × O ↦ (pastObs n y, (y n).1) := by fun_prop
  -- For each future `c` of actions, the two sides agree on cylinders, almost surely.
  have claim : ∀ c : ℕ → A, ∀ᵐ y ∂t (s, a), ∀ (m : ℕ) (v : Fin m → O),
      t.interface (y n).1 c (restrictFin m ⁻¹' {v}) =
        (t.interface s).toKernel.condResid (FinHist.pref (n + 1) a fun i ↦ (y i).2) c
          (restrictFin m ⁻¹' {v}) := by
    intro c
    set a' := glue b c
    -- The claim only depends on the run up to time `n`, whose law is the same under `a'`.
    let Q : (Set.Iic n → t.S × O) → Prop := fun z ↦ ∀ (m : ℕ) (v : Fin m → O),
      t.interface (z ⟨n, Set.mem_Iic.2 le_rfl⟩).1 c (restrictFin m ⁻¹' {v}) =
        (t.interface s).toKernel.condResid
          ⟨n + 1, b, fun i ↦ (z ⟨i, Set.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩).2⟩ c
          (restrictFin m ⁻¹' {v})
    have hQ : MeasurableSet {z | Q z} := by
      simp only [Q, Set.ofPred_forall]
      refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun v ↦
        measurableSet_eq_fun (β := ℝ≥0∞) ?_ ?_
      · simp_rw [interface_apply_set _ _ _ (measurable_restrictFin m (measurableSet_singleton v))]
        exact (Kernel.measurable_coe _ (hobs (measurable_restrictFin m
          (measurableSet_singleton v)))).comp (by fun_prop)
      · have hg : Measurable fun z : Set.Iic n → t.S × O ↦
            fun i : Fin (n + 1) ↦ (z ⟨i, Set.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩).2 := by fun_prop
        exact (measurable_of_countable fun w : Fin (n + 1) → O ↦
          (t.interface s).toKernel.condResid ⟨n + 1, b, w⟩ c (restrictFin m ⁻¹' {v})).comp hg
    have hlaw : (t (s, a)).map (restrictIic n) = (t (s, a')).map (restrictIic n) :=
      t.K_map_restrictIic n s a a' (funext fun i ↦ by
        simp [restrictIic, a', glue, b, restrictFin, Nat.lt_succ_iff.2 (Set.mem_Iic.1 i.2)])
    suffices h : ∀ᵐ y ∂t (s, a'), Q (restrictIic n y) by
      have h' := (ae_map_iff (measurable_restrictIic n).aemeasurable hQ).2 h
      rw [← hlaw] at h'
      exact (ae_map_iff (measurable_restrictIic n).aemeasurable hQ).1 h'
    -- Under `a'`, the interface of the state at `n` is a function `H` of the past.
    obtain ⟨G, hG, hGa⟩ := hp s n
    let μπ := (t (s, a')).map fun y ↦ (pastObs n y, (y n).1)
    let H : (Set.Iic n → O) → Measure (ℕ → O) := fun v ↦ (G (a', v)).map (unshiftIoi n)
    have h2 : (t (s, a')).map (fun y ↦ ((pastObs n y, (y n).1), unshiftIoi n (futureObs n y))) =
        μπ ⊗ₘ (G.comap (fun p : (Set.Iic n → O) × t.S ↦ (a', p.1)) (by fun_prop)).map
          (unshiftIoi n) := by
      have h := congrArg (Measure.map fun q ↦ (q.1, unshiftIoi n q.2)) (hGa a')
      rwa [Measure.map_map (by fun_prop) (by fun_prop),
        Measure.compProd_map_snd _ _ (measurable_unshiftIoi n)] at h
    have hc : unshiftIoi n (restrictIoi n a') = c := shiftBy_glue b c
    have h1 := hst.map_futureObs_of_reindexIso n s a'
    simp only [hc] at h1
    have hae := ae_of_ae_map hπ.aemeasurable (Kernel.ae_eq_of_compProd_eq (h1.symm.trans h2))
    -- Conditioning on a past of positive probability gives `H`.
    have hw : Measurable fun y : ℕ → t.S × O ↦ restrictFin (n + 1) fun i ↦ (y i).2 := by
      fun_prop
    have hpos := ae_of_ae_map hw.aemeasurable
      (ae_measure_singleton_ne_zero ((t (s, a')).map fun y ↦ restrictFin (n + 1) fun i ↦ (y i).2))
    filter_upwards [hae, hpos] with y hy hy'
    have hstate : t.interface (y n).1 c = H (pastObs n y) := by
      rw [Kernel.map_apply _ (by fun_prop), comap_apply, Kernel.map_apply _ (by fun_prop),
        comap_apply] at hy
      rw [interface_apply, hy]
    -- The event that the past is that of `y`.
    have hset : (fun y' : ℕ → t.S × O ↦ fun i ↦ (y' i).2) ⁻¹'
        (restrictFin (n + 1) ⁻¹' {restrictFin (n + 1) fun i ↦ (y i).2}) =
        (fun y' ↦ (pastObs n y', (y' n).1)) ⁻¹' {p | p.1 = pastObs n y} := by
      ext y'
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        funext i
        exact congrFun h ⟨i, Nat.lt_succ_iff.2 (Set.mem_Iic.1 i.2)⟩
      · intro h
        funext i
        exact congrFun h ⟨i, Set.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩
    have hS : MeasurableSet {p : (Set.Iic n → O) × t.S | p.1 = pastObs n y} :=
      measurable_fst (measurableSet_singleton _)
    have hq : μπ {p | p.1 = pastObs n y} ≠ 0 := by
      rw [Measure.map_apply hπ hS, ← hset]
      rw [Measure.map_apply hw (measurableSet_singleton _)] at hy'
      exact hy'
    have hcond : (t.interface s).toKernel.condResid (FinHist.pref (n + 1) a fun i ↦ (y i).2) c =
        H (pastObs n y) := by
      ext1 B hB
      change (((t.interface s) (glue b c))[|restrictFin (n + 1) ⁻¹'
        {restrictFin (n + 1) fun i ↦ (y i).2}]).map (shiftBy (n + 1)) B = _
      rw [Measure.map_apply (measurable_shiftBy _) hB,
        cond_apply (measurable_restrictFin _ (measurableSet_singleton _)),
        interface_apply_set _ _ _ (measurable_restrictFin _ (measurableSet_singleton _)),
        interface_apply_set _ _ _ ((measurable_restrictFin _ (measurableSet_singleton _)).inter
          (measurable_shiftBy _ hB)), Set.preimage_inter, hset,
        show (fun y' : ℕ → t.S × O ↦ fun i ↦ (y' i).2) ⁻¹' (shiftBy (n + 1) ⁻¹' B) =
          (fun y' ↦ unshiftIoi n (futureObs n y')) ⁻¹' B from rfl,
        ← Measure.map_apply hπ hS,
        show (fun y' ↦ (pastObs n y', (y' n).1)) ⁻¹' {p | p.1 = pastObs n y} ∩
          (fun y' ↦ unshiftIoi n (futureObs n y')) ⁻¹' B =
          (fun y' ↦ ((pastObs n y', (y' n).1), unshiftIoi n (futureObs n y'))) ⁻¹'
            ({p | p.1 = pastObs n y} ×ˢ B) from rfl,
        ← Measure.map_apply (by fun_prop) (hS.prod hB),
        h2, Measure.compProd_apply_prod hS hB,
        setLIntegral_congr_fun hS
          (g := fun _ ↦ H (pastObs n y) B) fun p hp ↦ by
            rw [Kernel.map_apply _ (by fun_prop), comap_apply]
            simp only [Set.mem_ofPred_eq] at hp
            rw [hp],
        MeasureTheory.setLIntegral_const, ← mul_comm, mul_assoc]
      change _ * (μπ _ * (μπ _)⁻¹) = _
      rw [ENNReal.mul_inv_cancel hq (measure_ne_top _ _), mul_one]
    intro m v
    change t.interface (y n).1 c _ = (t.interface s).toKernel.condResid
      (FinHist.pref (n + 1) a fun i ↦ (y i).2) c _
    rw [hstate, hcond]
  -- Extend from countably many futures to all of them.
  let ext : (Σ m, Fin m → A) → ℕ → A := fun p ↦ glue p.2 fun _ ↦ a 0
  filter_upwards [ae_all_iff.2 fun p ↦ claim (ext p)] with y hy
  funext c
  refine measure_eq_of_map_restrictFin fun m ↦ Measure.ext_iff_singleton.2 fun v ↦ ?_
  have hcm : ∀ i < m, c i = ext ⟨m, restrictFin m c⟩ i := fun i hi ↦ by
    simp [ext, glue, restrictFin, hi]
  rw [Measure.map_apply (measurable_restrictFin m) (measurableSet_singleton v),
    Measure.map_apply (measurable_restrictFin m) (measurableSet_singleton v),
    ← Measure.map_apply (measurable_restrictFin m) (measurableSet_singleton v),
    (t.interface _).anticipationFree.map_restrictFin_eq hcm,
    Measure.map_apply (measurable_restrictFin m) (measurableSet_singleton v),
    (t.interface s).anticipationFree.condResid_congr _ hcm (measurableSet_singleton v),
    hy ⟨m, restrictFin m c⟩ m v]

/-- **The ε-transducer is the minimal stationary predictive transducer** ([1] Proposition 1, second
part). Let `t` be stationary and predictive, implement `I` from the state `s₀`, and let the
interface of each of its states be the residual of a state of `E(I)`. Then `t` reduces to
`E(I)`. -/
theorem IsPredictive.isReduction_epsTransducer {I : StepInterface A O} {t : Transducer ℕ A O}
    (hst : (t.reindexIso Nat.succOrderIso).IsStationary) (hp : t.IsPredictive) (s₀ : t.S)
    (himpl : t.interface s₀ = I.toInterface)
    (hres : ∀ s, ∃ c : I.EpsState, ↑(t.interface s) = I.residQ c.val) :
    t.IsReduction I.epsTransducer :=
  (hp.isInterfacePredictive hst).isReduction_epsTransducer s₀ himpl hres

end Transducer
