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
* `Interface.reindex`, `Transducer.interface_reindex`: reindexing an interface along a change of
  time, compatibly with reindexing transducers.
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

variable (I : Interface T A O) (f : T → T') (g : T' → T)

/-- The kernel of the reindexed interface: feed the actions read at `f`, and read the
observations at `g`. -/
def reindexKernel : Kernel (T' → A) (T' → O) :=
  (I.K.1.comap (pullPath f) (by fun_prop)).map (pullPath g)

instance : IsMarkovKernel (I.reindexKernel f g) :=
  IsMarkovKernel.map _ (by fun_prop)

omit [LinearOrder T'] in
lemma reindexKernel_apply (a : T' → A) :
    I.reindexKernel f g a = (I.K.1 (pullPath f a)).map (pullPath g) := by
  rw [reindexKernel, Kernel.map_apply _ (by fun_prop), comap_apply]

variable {f g}

lemma anticipationFree_reindexKernel (hfg : GaloisConnection f g) :
    (I.reindexKernel f g).AnticipationFree := by
  intro d x y hxy
  have hO : Set.MapsTo g (Set.Iic d) (Set.Iic (g d)) := fun _ hj ↦ hfg.monotone_u hj
  have hpast : ∀ z : T' → A, (I.reindexKernel f g z).map (restrictIic d) =
      ((I.K.1 (pullPath f z)).map (restrictIic (g d))).map hO.pull := fun z ↦ by
    rw [reindexKernel_apply, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hr : restrictIic (g d) (pullPath f x) = restrictIic (g d) (pullPath f y) :=
    funext fun i ↦ congrFun hxy ⟨f i, Set.mem_Iic.2 (hfg.l_le i.2)⟩
  rw [hpast, hpast, I.anticipationFree (g d) _ _ hr]

/-- **Reindexing an interface** along maps `f : T → T'` and `g : T' → T` forming a Galois
connection: feed the actions read at `f`, and read the observations at `g`. -/
def reindex (hfg : GaloisConnection f g) : Interface T' A O :=
  ⟨⟨I.reindexKernel f g, inferInstance⟩, I.anticipationFree_reindexKernel hfg⟩

lemma reindex_K_apply (hfg : GaloisConnection f g) (a : T' → A) :
    (I.reindex hfg).K.1 a = (I.K.1 (pullPath f a)).map (pullPath g) :=
  I.reindexKernel_apply f g a

/-- **Reindexing an interface along an order isomorphism** `e : T ≃o T'`. -/
abbrev reindexIso (e : T ≃o T') : Interface T' A O :=
  I.reindex e.to_galoisConnection

end Interface

/-- The interface of a reindexed transducer is the reindexed interface. -/
theorem Transducer.interface_reindex (t : Transducer T A O) {f : T → T'} {g : T' → T}
    (hfg : GaloisConnection f g) (hg : StrictMono g) (s : t.S) :
    (t.reindex hfg hg).interface s = (t.interface s).reindex hfg := by
  refine Interface.ext (Subtype.ext (Kernel.ext fun a ↦ ?_))
  change (t.reindex hfg hg).obsKernel s a = _
  rw [obsKernel_reindex]
  exact ((t.interface s).reindex_K_apply hfg a).symm
