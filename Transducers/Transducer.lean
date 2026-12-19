import Transducers.Kernel

/-!
# Transducers

The definition of a transducer: a causal-Markov kernel from an initial state and an action path
to a path of states and observations.
-/

open MeasureTheory ProbabilityTheory

@[ext] -- This auto-generates a lemma saying two transducers are equal iff their fields are.
-- This structure is *the* definition of a Transducer.
-- T: The (linearly ordered) index type, thought of as time
-- A: The alphabet of actions the Transducer can take
-- O: The alphabet of observations the Transducer can make
-- The state space `S` is not a parameter: it is an (implicit) field of the structure, so
-- transducers with different state spaces but the same interface share a type.
structure Transducer (T A O : Type) [LinearOrder T] [MeasurableSpace A] [MeasurableSpace O] where
  -- S: The state space of the Transducer
  {S : Type}
  [hS : MeasurableSpace S]
  -- toKernel: The kernel taking an initial state and a path of actions to a path of states and
  -- observations. Each output carries the state reached at that index.
  toKernel : Kernel (S × (T → A)) (T → S × O)
  -- It is a Markov kernel.
  [isMarkovKernel : IsMarkovKernel toKernel]
  -- The outputs only depend on the current state and on present and past actions.
  causalMarkov : toKernel.IsCausalMarkov

namespace Transducer

variable {T A O : Type} [LinearOrder T] [MeasurableSpace A] [MeasurableSpace O]

-- Let typeclass search find the measurable space on the state space `t.S` of a Transducer, and
-- the Markov property of its kernel.
attribute [instance] hS isMarkovKernel

-- A transducer is used as its kernel: `↑t`, and `t (s, a)` is the law of the run from the
-- state `s` on the actions `a`.
attribute [coe] toKernel

instance (t : Transducer T A O) :
    CoeDep (Transducer T A O) t (Kernel (t.S × (T → A)) (T → t.S × O)) :=
  ⟨t.toKernel⟩

instance : CoeFun (Transducer T A O) fun t ↦ t.S × (T → A) → Measure (T → t.S × O) :=
  ⟨fun t ↦ t.toKernel⟩

end Transducer
