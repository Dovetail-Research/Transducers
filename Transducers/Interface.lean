import Transducers.AnticipationFree

/-!
# Interfaces

An *interface* over a linearly ordered time `T` is an anticipation-free Markov kernel from action
paths to observation paths: it gives the law of the observations given the actions, and its
observations up to time `d` only depend on the actions up to time `d`.

Every transducer started in a state `s` has an interface, `Transducer.interface t s` (the
`I_{T,s}` of the paper): run it from `s` and forget the states. Conversely, an interface is a
transducer that forgets its state.

In discrete time, interfaces are usually given step by step, by the law of the next observation
given the history so far: see `StepInterface`.

## Main results

* `Interface`: interfaces.
* `Transducer.interface`: the interface of a transducer started in a state.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel

noncomputable section

variable {T A O : Type} [LinearOrder T] [MeasurableSpace A] [MeasurableSpace O]

/-- **Interfaces**: anticipation-free Markov kernels from action paths to observation paths. -/
@[ext]
structure Interface (T A O : Type) [LinearOrder T] [MeasurableSpace A] [MeasurableSpace O] where
  /-- The law of the observations given the actions. -/
  K : MarkovKernel (T → A) (T → O)
  /-- The observations up to time `d` only depend on the actions up to time `d`. -/
  anticipationFree : K.1.AnticipationFree

/-- **The interface of a transducer** started in the state `s` (the paper's `I_{T,s}`): run the
transducer from `s`, and forget the states. -/
def Transducer.interface (t : Transducer T A O) (s : t.S) : Interface T A O where
  K := ⟨(t.K.1.comap (Prod.mk s) measurable_prodMk_left).map fun y d ↦ (y d).2,
    IsMarkovKernel.map _ (by fun_prop)⟩
  anticipationFree d a b hab := by
    have hpast : ∀ x : T → A,
        (((t.K.1.comap (Prod.mk s) measurable_prodMk_left).map fun y d ↦ (y d).2) x).map
          (restrictIic d) =
        ((t.K.1 (s, x)).map (restrictIic d)).map fun (v : Set.Iic d → t.S × O) e ↦ (v e).2 :=
      fun x ↦ by
        rw [Kernel.map_apply _ (by fun_prop), comap_apply,
          Measure.map_map (measurable_restrictIic d) (by fun_prop),
          Measure.map_map (by fun_prop) (measurable_restrictIic d)]
        rfl
    rw [hpast, hpast, t.K_map_restrictIic d s a b hab]

lemma Transducer.interface_K_apply (t : Transducer T A O) (s : t.S) (a : T → A) :
    (t.interface s).K.1 a = (t.K.1 (s, a)).map fun y d ↦ (y d).2 := by
  rw [Transducer.interface, Kernel.map_apply _ (by fun_prop), comap_apply]
