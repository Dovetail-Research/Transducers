import Transducers.Nat.Predictive.EpsilonTransducer
import Transducers.Hom

/-!
# Minimality of the ε-transducer

The second part of Proposition 1: every predictive transducer implementing an interface `I` reduces
to the ε-transducer `E(I)`.

Here *predictive* is the paper's Definition 6 read literally (`Transducer.IsInterfacePredictive`):
from every initial state `s`, at every time `n`, almost surely the interface of the state at time
`n` (run from time `0`) is the residual of the interface of `s` at the history so far, defined by
conditioning as in Eq. (4) (`ProbabilityTheory.Kernel.condResid`). By
`StepInterface.condResid_resid` this is the residual of `StepInterface.resid` whenever the history
has positive probability, so the ε-transducer is predictive in this sense, and a predictive
transducer follows the runs of the ε-transducer. Since the states of `t` must be sent to states of
`E(I)` by a single map, the interface of each state must be a residual of `I`, which we assume.

Everything assumes countable actions and observations with measurable singletons.

## Main results

* `Transducer.IsInterfacePredictive`: the paper's Definition 6.
* `StepInterface.isInterfacePredictive_epsTransducer`: the ε-transducer is predictive in this sense.
* `Transducer.IsInterfacePredictive.isReduction_epsTransducer`: Proposition 1, second part.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel

open scoped ENNReal

noncomputable section

variable {A O : Type} [MeasurableSpace A] [MeasurableSpace O]

/-! ### Predictive transducers in the sense of the paper -/

/-- **Predictive transducers** (Definition 6, literally): from every initial state `s`, at every
time `n`, almost surely the interface of the state at time `n` is the residual of the interface of
`s` at the history up to time `n`. -/
def Transducer.IsInterfacePredictive (t : Transducer ℕ A O) : Prop :=
  ∀ (s : t.S) (n : ℕ) (a : ℕ → A), ∀ᵐ y ∂t.K.1 (s, a),
    ⇑(t.interface (y n).1).K.1 =
      (t.interface s).K.1.condResid (FinHist.pref (n + 1) a fun m ↦ (y m).2)

namespace Transducer

variable [Countable A] [MeasurableSingletonClass A] [Countable O] [MeasurableSingletonClass O]

omit [MeasurableSingletonClass A] in
/-- The set of states with a given anticipation-free interface is measurable. -/
lemma measurableSet_interface_K_eq (t : Transducer ℕ A O) (J : Kernel (ℕ → A) (ℕ → O))
    [IsMarkovKernel J] (hJ : ∀ n x y, (∀ i < n, x i = y i) →
      (J x).map (restrictFin n) = (J y).map (restrictFin n)) :
    MeasurableSet {s | (t.interface s).K.1 = J} := by
  have hobs : Measurable fun y : ℕ → t.S × O ↦ fun m ↦ (y m).2 := by fun_prop
  -- Equality of the interfaces reduces to countably many finite-dimensional probabilities.
  have hset : {s | (t.interface s).K.1 = J} =
      ⋂ (n : ℕ) (b : Fin (n + 1) → A) (w : Fin (n + 1) → O),
      {s | t.K.1 (s, extendFin n b) ((fun y m ↦ (y m).2) ⁻¹' (restrictFin (n + 1) ⁻¹' {w})) =
        (J (extendFin n b)).map (restrictFin (n + 1)) {w}} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hs n b w
      rw [← Measure.map_apply hobs (measurable_restrictFin _ (measurableSet_singleton w)),
        ← interface_K_apply, hs, Measure.map_apply (measurable_restrictFin _)
          (measurableSet_singleton w)]
    · intro hs
      ext1 x
      refine measure_eq_of_map_restrictFin fun m ↦ ?_
      rcases m with _ | n
      · exact Measure.ext_iff_singleton.2 fun w ↦ by
          rw [show ({w} : Set (Fin 0 → O)) = Set.univ from Set.eq_univ_of_forall fun v ↦
            Subsingleton.elim _ _, measure_univ, measure_univ]
      · have hext : ∀ i < n + 1, x i = extendFin n (restrictFin (n + 1) x) i := fun i hi ↦ by
          simp [extendFin, restrictFin, hi]
        rw [(t.interface s).anticipationFree.map_restrictFin n x _ fun i hi ↦
          hext i (by omega), hJ (n + 1) x _ hext]
        refine Measure.ext_iff_singleton.2 fun w ↦ ?_
        rw [← hs n (restrictFin (n + 1) x) w, Measure.map_apply (measurable_restrictFin _)
          (measurableSet_singleton w), interface_K_apply, Measure.map_apply hobs
          (measurable_restrictFin _ (measurableSet_singleton w))]
  rw [hset]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun w ↦ ?_
  exact measurableSet_eq_fun ((Kernel.measurable_coe _ (hobs (measurable_restrictFin _
    (measurableSet_singleton w)))).comp measurable_prodMk_right) measurable_const

/-- **The ε-transducer is predictive in the sense of Definition 6.** -/
theorem _root_.StepInterface.isInterfacePredictive_epsTransducer (I : StepInterface A O) :
    I.epsTransducer.IsInterfacePredictive := by
  intro (s : I.EpsState) n a
  obtain ⟨h, hs⟩ : ∃ h, s.val = ⟦h⟧ := ⟨s.val.out, (Quotient.out_eq _).symm⟩
  have hsK : (I.epsTransducer.interface s).K.1 = I.resid h := by
    rw [StepInterface.interface_K_epsTransducer, hs]; rfl
  have hK : I.epsTransducer.K.1 (s, a) = (I.residQ s.val a).map (s.path a) := rfl
  -- The property only depends on the state at time `n` and the first `n + 1` observations.
  have hm : Measurable fun y : ℕ → I.EpsState × O ↦
      ((y n).1, restrictFin (n + 1) fun m ↦ (y m).2) :=
    (measurable_fst.comp (measurable_pi_apply n)).prodMk
      ((measurable_restrictFin _).comp (by fun_prop))
  have hset := hm ((Set.to_countable {p : I.EpsState × (Fin (n + 1) → O) |
    ⇑(I.epsTransducer.interface p.1).K.1 =
      (I.epsTransducer.interface s).K.1.condResid
        ⟨n + 1, restrictFin (n + 1) a, p.2⟩}).measurableSet)
  rw [hK]
  refine (ae_map_iff (s.measurable_path' a).aemeasurable hset).2 ?_
  rw [hs, StepInterface.residQ_mk]
  filter_upwards [I.ae_run_eq h a, I.ae_extProb_pref_ne_zero h (n + 1) a] with o ho hp
  have key : ⇑(I.epsTransducer.interface (s.run a o (n + 1))).K.1 =
      (I.epsTransducer.interface s).K.1.condResid (FinHist.pref (n + 1) a o) := by
    rw [StepInterface.interface_K_epsTransducer, StepInterface.EpsState.run_val, hs, ho, hsK,
      I.condResid_resid h _ hp]
    rfl
  exact key

/-- **The ε-transducer is the minimal predictive transducer** (Proposition 1, second part). Let `t`
be predictive (in the sense of Definition 6), implement `I` from the state `s₀`, and let the
interface of each of its states be the residual of a state of `E(I)`. Then `t` reduces to
`E(I)`. -/
theorem IsInterfacePredictive.isReduction_epsTransducer {I : StepInterface A O}
    {t : Transducer ℕ A O} (ht : t.IsInterfacePredictive) (s₀ : t.S)
    (himpl : t.interface s₀ = I.toInterface)
    (hres : ∀ s, ∃ c : I.EpsState, (t.interface s).K.1 = I.residQ c.val) :
    t.IsReduction I.epsTransducer := by
  classical
  -- Each state goes to the state of `E(I)` with the same interface.
  let φ : t.S → I.EpsState := fun s ↦ (hres s).choose
  have hφ : ∀ s, (t.interface s).K.1 = I.residQ (φ s).val := fun s ↦ (hres s).choose_spec
  have hφ_iff : ∀ s c, φ s = c ↔ (t.interface s).K.1 = I.residQ c.val := fun s c ↦
    ⟨fun h ↦ h ▸ hφ s, fun h ↦ StepInterface.EpsState.eq_of_residQ_eq ((hφ s).symm.trans h)⟩
  have hφm : Measurable φ := by
    refine measurable_to_countable' fun c ↦ ?_
    have : φ ⁻¹' {c} = {s | (t.interface s).K.1 = I.residQ c.val} := by
      ext s
      exact hφ_iff s c
    rw [this]
    obtain ⟨h, hh⟩ : ∃ h, c.val = ⟦h⟧ := ⟨c.val.out, (Quotient.out_eq _).symm⟩
    rw [hh, StepInterface.residQ_mk]
    exact t.measurableSet_interface_K_eq _ fun n x y hxy ↦ I.resid_map_restrictFin_congr h n hxy
  have hobs : Measurable fun y : ℕ → t.S × O ↦ fun m ↦ (y m).2 := by fun_prop
  -- Almost surely, the run of `t` is sent to the run of `E(I)`.
  have hrun : ∀ s a, ∀ᵐ y ∂t.K.1 (s, a), ∀ n,
      φ (y n).1 = (φ s).run a (fun m ↦ (y m).2) (n + 1) := by
    intro s a
    obtain ⟨h, hh⟩ : ∃ h, (φ s).val = ⟦h⟧ := ⟨(φ s).val.out, (Quotient.out_eq _).symm⟩
    have hs : (t.interface s).K.1 = I.resid h := by rw [hφ, hh]; rfl
    have hlaw : (t.K.1 (s, a)).map (fun y m ↦ (y m).2) = I.resid h a := by
      rw [← interface_K_apply, hs]
    have hpos := ae_of_ae_map hobs.aemeasurable (hlaw ▸ ae_all_iff.2 fun n ↦
      I.ae_extProb_pref_ne_zero h (n + 1) a)
    have hrunE := ae_of_ae_map hobs.aemeasurable (hlaw ▸ I.ae_run_eq h a)
    filter_upwards [ae_all_iff.2 (ht s · a), hpos, hrunE] with y hy hp hr n
    rw [hφ_iff, ← DFunLike.coe_fn_eq, hy n, hs, I.condResid_resid h _ (hp n),
      StepInterface.EpsState.run_val, hh, hr (n + 1)]
    rfl
  -- The reduction.
  let hom : t.Hom I.epsTransducer :=
    { φ := φ
      hφ := hφm
      f := id
      hf := measurable_id
      g := id
      hg := measurable_id
      compat := by
        ext1 ⟨s, a⟩
        rw [comap_apply, map_apply _ (by fun_prop)]
        change I.epsKernel (φ s, a) = _
        rw [StepInterface.epsKernel_apply, ← hφ, interface_K_apply,
          Measure.map_map ((φ s).measurable_path' a) hobs]
        refine Measure.map_congr ?_
        filter_upwards [hrun s a] with y hy
        funext n
        exact Prod.ext (hy n).symm rfl }
  refine ⟨hom, ?_, rfl, rfl⟩
  -- Every state of `E(I)` is reached.
  suffices hsurj : ∀ q, I.Reachable q → ∃ s, (φ s).val = q by
    intro c
    obtain ⟨s, hs⟩ := hsurj c.val c.reachable
    exact ⟨s, StepInterface.EpsState.ext hs⟩
  intro q hq
  induction hq with
  | empty =>
    refine ⟨s₀, I.residQ_injective ?_⟩
    rw [← hφ, himpl, StepInterface.toInterface_K,
      StepInterface.residQ_mk, StepInterface.resid_empty]
  | @upd q u hq ih =>
    obtain ⟨s', hs'⟩ := ih
    obtain ⟨h, hh⟩ : ∃ h, q = ⟦h⟧ := ⟨q.out, (Quotient.out_eq _).symm⟩
    subst hh
    have hs : (t.interface s').K.1 = I.resid h := by rw [hφ, hs']; rfl
    rw [StepInterface.upd_mk]
    split_ifs with hu
    swap
    · exact ⟨s', hs'⟩
    obtain ⟨j, b, w⟩ := u
    rcases j with _ | m
    · exact ⟨s', by rw [FinHist.append_eq_self]; exact hs'⟩
    -- Run `t` on the actions of `u`, and pick a run whose history is `u`.
    set a := glue b fun _ ↦ b 0
    have hE : t.K.1 (s', a) ((fun y m ↦ (y m).2) ⁻¹' (restrictFin (m + 1) ⁻¹' {w})) ≠ 0 := by
      rw [← Measure.map_apply hobs (measurable_restrictFin _ (measurableSet_singleton w)),
        ← interface_K_apply, hs, ← Measure.map_apply (measurable_restrictFin _)
          (measurableSet_singleton w), I.resid_glue_map_restrictFin]
      exact hu
    obtain ⟨y, hyw, hy⟩ : ∃ y : ℕ → t.S × O, restrictFin (m + 1) (fun n ↦ (y n).2) = w ∧
        ⇑(t.interface (y m).1).K.1 =
          (t.interface s').K.1.condResid (FinHist.pref (m + 1) a fun n ↦ (y n).2) := by
      by_contra hcon
      refine hE (measure_mono_null (t := {y | ¬ ⇑(t.interface (y m).1).K.1 =
        (t.interface s').K.1.condResid (FinHist.pref (m + 1) a fun n ↦ (y n).2)})
        (fun y hy h' ↦ hcon ⟨y, hy, h'⟩) (ae_iff.1 (ht s' m a)))
    have hpref : FinHist.pref (m + 1) a (fun n ↦ (y n).2) = ⟨m + 1, b, w⟩ :=
      Sigma.ext rfl (heq_of_eq (Prod.ext (restrictFin_glue b fun _ ↦ b 0) hyw))
    refine ⟨(y m).1, I.residQ_injective ?_⟩
    rw [← hφ, StepInterface.residQ_mk]
    refine DFunLike.coe_fn_eq.1 ?_
    rw [hy, hpref, hs, I.condResid_resid h _ hu]

end Transducer
