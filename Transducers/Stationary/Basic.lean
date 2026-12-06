import Transducers.AnticipationFree

/-!
# Stationary transducers

A transducer is *stationary* if its law does not depend on time: after every time `d`, it
continues as if started afresh from the state at `d`, on the remaining actions.

Time is an ordered cancellative additive monoid `T` (such as `ℕ`, `ℤ`, `ℝ` or `ℝ≥0`), and a
stationary transducer runs on the positive times `Set.Ioi (0 : T)`. Its initial state is then the
state at time `0`, and the times after `d` are the translates `d + x` of the positive times `x`.
So the future after `d` has the same shape as a whole run, and stationarity compares the two
directly. Over all of `T` this would not work: the state at an index is the state *after* that
index, so restarting from the state at `d` would replay the step at `d`.

For `T = ℕ`, the positive times are `1, 2, …`, and stationarity is the paper's assumption that
the transition kernel does not depend on the time step.

## Main results

* `shiftAfter`: the part of a path after `d`, re-indexed to start after `0`.
* `Transducer.IsStationary`: stationary transducers.
* `Transducer.IsStationary.map_obs`: after `d`, the observations are drawn from the observation
  kernel of the state at `d`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel

noncomputable section

variable {T A O : Type} [AddCommMonoid T] [LinearOrder T] [IsOrderedCancelAddMonoid T]
  [MeasurableSpace A] [MeasurableSpace O]

/-- The part of a path after the time `d`, re-indexed to start after `0`. -/
def shiftAfter {β : Type} (d : Set.Ioi (0 : T)) (y : Set.Ioi (0 : T) → β) :
    Set.Ioi (0 : T) → β :=
  fun x ↦ y ⟨d + x, add_pos d.2 x.2⟩

@[fun_prop]
lemma measurable_shiftAfter {β : Type} [MeasurableSpace β] (d : Set.Ioi (0 : T)) :
    Measurable (shiftAfter (β := β) d) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

namespace Transducer

variable (t : Transducer (Set.Ioi (0 : T)) A O)

/-- **Stationary transducers.** After every time `d`, the transducer continues as if started
afresh from the state at `d`, on the actions after `d`: the run splits into its part up to `d`,
followed by `t.K` itself from the state at `d`. -/
def IsStationary : Prop :=
  ∀ (d : Set.Ioi (0 : T)) (s : t.S) (a : Set.Ioi (0 : T) → A),
    (t.K.1 (s, a)).map (fun y ↦ (restrictIic d y, shiftAfter d y)) =
      (t.K.1 (s, a)).map (restrictIic d) ⊗ₘ
        t.K.1.comap (fun z ↦ ((z ⟨d, Set.mem_Iic.2 le_rfl⟩).1, shiftAfter d a)) (by fun_prop)

variable {t}

/-- **After `d`, the observations are drawn from the observation kernel of the state at `d`**, on
the actions after `d`: the kernel on the right is `t.obsKernel (z d).1 (shiftAfter d a)` at the
past `z` (`Transducer.obsKernel_apply`). -/
theorem IsStationary.map_obs (ht : t.IsStationary) (d : Set.Ioi (0 : T)) (s : t.S)
    (a : Set.Ioi (0 : T) → A) :
    (t.K.1 (s, a)).map (fun y ↦ (restrictIic d y, shiftAfter d fun e ↦ (y e).2)) =
      (t.K.1 (s, a)).map (restrictIic d) ⊗ₘ
        (t.K.1.comap (fun z ↦ ((z ⟨d, Set.mem_Iic.2 le_rfl⟩).1, shiftAfter d a))
          (by fun_prop)).map (fun y e ↦ (y e).2) := by
  have hobs : Measurable fun w : Set.Ioi (0 : T) → t.S × O ↦ fun e ↦ (w e).2 := by fun_prop
  have hlhs : (t.K.1 (s, a)).map (fun y ↦ (restrictIic d y, shiftAfter d fun e ↦ (y e).2)) =
      ((t.K.1 (s, a)).map (fun y ↦ (restrictIic d y, shiftAfter d y))).map
        (fun p ↦ (p.1, fun e ↦ (p.2 e).2)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have key := Measure.map_compProd_eq ((t.K.1 (s, a)).map (restrictIic d))
    (t.K.1.comap (fun z ↦ ((z ⟨d, Set.mem_Iic.2 le_rfl⟩).1, shiftAfter d a)) (by fun_prop))
    (f := fun z ↦ z) measurable_id' (g := fun _ w e ↦ (w e).2) (hobs.comp measurable_snd)
    ((t.K.1.comap (fun z ↦ ((z ⟨d, Set.mem_Iic.2 le_rfl⟩).1, shiftAfter d a))
      (by fun_prop)).map (fun y e ↦ (y e).2)) fun z ↦ (Kernel.map_apply _ hobs _).symm
  rw [Measure.map_id'] at key
  rw [hlhs, ht d s a]
  exact key

end Transducer
