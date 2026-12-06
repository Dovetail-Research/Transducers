import Transducers.Reindex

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
* `Interface.reindex`, `Transducer.interface_reindex`: reindexing an interface along an order
  isomorphism of times, compatibly with reindexing transducers.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel

noncomputable section

variable {T T' A O : Type} [LinearOrder T] [LinearOrder T'] [MeasurableSpace A]
  [MeasurableSpace O]

/-- **Interfaces**: anticipation-free Markov kernels from action paths to observation paths. -/
@[ext]
structure Interface (T A O : Type) [LinearOrder T] [MeasurableSpace A] [MeasurableSpace O] where
  /-- The law of the observations given the actions. -/
  K : MarkovKernel (T → A) (T → O)
  /-- The observations up to time `d` only depend on the actions up to time `d`. -/
  anticipationFree : K.1.AnticipationFree

/-- **The interface of a transducer** started in the state `s` (the paper's `I_{T,s}`): run the
transducer from `s`, and forget the states. -/
def Transducer.interface (t : Transducer T A O) (s : t.S) : Interface T A O :=
  ⟨⟨t.obsKernel s, inferInstance⟩, t.anticipationFree_obsKernel s⟩

@[simp]
lemma Transducer.interface_K (t : Transducer T A O) (s : t.S) :
    (t.interface s).K.1 = t.obsKernel s :=
  rfl

namespace Interface

/-! ### Reindexing -/

variable (I : Interface T A O) (e : T ≃o T')

/-- The kernel of the reindexed interface: feed the actions read at `e`, and read the
observations at `e.symm`. -/
def reindexKernel : Kernel (T' → A) (T' → O) :=
  (I.K.1.comap e.pullPath (by fun_prop)).map e.symm.pullPath

instance : IsMarkovKernel (I.reindexKernel e) :=
  IsMarkovKernel.map _ (by fun_prop)

lemma reindexKernel_apply (a : T' → A) :
    I.reindexKernel e a = (I.K.1 (e.pullPath a)).map e.symm.pullPath := by
  rw [reindexKernel, Kernel.map_apply _ (by fun_prop), comap_apply]

lemma anticipationFree_reindexKernel : (I.reindexKernel e).AnticipationFree := by
  intro d x y hxy
  have hpast : ∀ z : T' → A, (I.reindexKernel e z).map (restrictIic d) =
      ((I.K.1 (e.pullPath z)).map (restrictIic (e.symm d))).map (e.pushIic d) := fun z ↦ by
    rw [reindexKernel_apply, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hr : restrictIic (e.symm d) (e.pullPath x) = restrictIic (e.symm d) (e.pullPath y) :=
    funext fun i ↦ congrFun hxy ⟨e i, Set.mem_Iic.2 (e.le_symm_apply.1 i.2)⟩
  rw [hpast, hpast, I.anticipationFree (e.symm d) _ _ hr]

/-- **Reindexing an interface** along an order isomorphism `e : T ≃o T'` of times. -/
def reindex : Interface T' A O :=
  ⟨⟨I.reindexKernel e, inferInstance⟩, I.anticipationFree_reindexKernel e⟩

lemma reindex_K_apply (a : T' → A) :
    (I.reindex e).K.1 a = (I.K.1 (e.pullPath a)).map e.symm.pullPath :=
  I.reindexKernel_apply e a

end Interface

/-- The interface of a reindexed transducer is the reindexed interface. -/
theorem Transducer.interface_reindex (t : Transducer T A O) (e : T ≃o T') (s : t.S) :
    (t.reindex e).interface s = (t.interface s).reindex e := by
  refine Interface.ext (Subtype.ext (Kernel.ext fun a ↦ ?_))
  change (t.reindex e).obsKernel s a = _
  rw [obsKernel_reindex]
  exact ((t.interface s).reindex_K_apply e a).symm
