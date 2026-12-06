import Transducers.Nat.InterfaceFuture
import Transducers.Predictive.Basic

/-!
# The history transducer of a step interface

A step interface has future kernels with no assumption on the observations: the Ionescu-Tulcea
construction draws the observations after time `d` from `StepInterface.futureObs d`
(`StepInterface.obsKernel_map_splitIicIoi`). So it has a history transducer, whose state at time
`n` is the history so far.

## Main results

* `StepInterface.hasFutureKernels`: the interface of a step interface has future kernels.
* `StepInterface.toTransducer`: the history transducer of a step interface.
* `StepInterface.interface_toTransducer`: from every initial state, its interface is the one
  given by the step interface.
* `StepInterface.isDeterministic_toTransducer`, `StepInterface.isPredictive_toTransducer`: it is
  deterministic, hence predictive.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel

noncomputable section

variable {A O : Type} [MeasurableSpace A] [MeasurableSpace O]

namespace StepInterface

variable (I : StepInterface A O)

/-- **The interface of a step interface has future kernels**, given by `futureObs`. -/
theorem hasFutureKernels : I.toInterface.HasFutureKernels :=
  fun d ↦ ⟨I.futureObs d, inferInstance, I.obsKernel_map_splitIicIoi d⟩

/-- **The history transducer of a step interface.** Its state at time `n` is the history of
actions and observations up to time `n`. -/
def toTransducer : Transducer ℕ A O :=
  I.toInterface.toTransducer I.hasFutureKernels

/-- From every initial state, the history transducer has the interface given by `I`. -/
theorem interface_toTransducer (s : Hist ℕ A O) :
    I.toTransducer.interface s = I.toInterface :=
  I.toInterface.interface_toTransducer I.hasFutureKernels s

/-- **The history transducer is deterministic**: its state is the time and the history so far. -/
theorem isDeterministic_toTransducer : I.toTransducer.IsDeterministic :=
  I.toInterface.isDeterministic_toTransducer I.hasFutureKernels

/-- **The history transducer is predictive.** -/
theorem isPredictive_toTransducer : I.toTransducer.IsPredictive :=
  I.isDeterministic_toTransducer.isPredictive

end StepInterface
