import Transducers.Transducer

/-!
# Anticipation-free kernels

When the index type `T` carries a preorder (thought of as time), a kernel from action paths to
observation paths is *anticipation-free* if its observations up to index `d` only depend on the
actions up to index `d`: it cannot react to inputs from the future.

The outputs of a transducer up to index `d` only depend on the actions up to index `d`
(`Transducer.K_map_restrictIic`), so forgetting its states gives an anticipation-free kernel: see
`Transducer.interface`.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

variable {T A O : Type} [MeasurableSpace A] [MeasurableSpace O]

/-- A kernel from action paths to observation paths is anticipation-free if, for every index `d`,
the law of its observations at indices `≤ d` only depends on the actions at indices `≤ d`. -/
def ProbabilityTheory.Kernel.AnticipationFree [Preorder T] (κ : Kernel (T → A) (T → O)) : Prop :=
  ∀ (d : T) (x y : T → A), restrictIic d x = restrictIic d y →
    (κ x).map (restrictIic d) = (κ y).map (restrictIic d)

namespace Transducer

variable [LinearOrder T] (t : Transducer T A O)

/-- The outputs of a transducer at indices `≤ d` only depend on the initial state and on the
actions at indices `≤ d`. -/
lemma K_map_restrictIic (d : T) (s : t.S) (a b : T → A) (hab : restrictIic d a = restrictIic d b) :
    (t.K.1 (s, a)).map (restrictIic d) = (t.K.1 (s, b)).map (restrictIic d) := by
  obtain ⟨past, future, _, _, h⟩ := t.causalMarkov d
  have key : ∀ x, (t.K.1 (s, x)).map (restrictIic d) = past (s, restrictIic d x) := fun x ↦ by
    have hx := congrArg (Measure.map Prod.fst) (h s x)
    rwa [Measure.map_map measurable_fst (by fun_prop), ← Measure.fst, Measure.fst_compProd] at hx
  rw [key, key, hab]

end Transducer
