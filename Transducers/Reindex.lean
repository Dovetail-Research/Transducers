import Transducers.Interface

/-!
# Reindexing transducers along a change of time

A transducer over `T` can be run over `T'`, given maps `f : T → T'` and `g : T' → T`: feed it the
actions read at `f`, and read its outputs at `g`. The result is a transducer over `T'`, with the
same states, as soon as
* `f` and `g` form a Galois connection (`f i ≤ d' ↔ i ≤ g d'`): the actions read in the past of
  `g d'` are those in the past of `d'`;
* `g` is strictly monotone: the outputs in the past and the future of `d'` are read in the past and
  the future of `g d'`.

An order isomorphism `e : T ≃o T'` gives such maps, `e` and `e.symm` (`Transducer.reindexIso`).
Others change the speed of time: on `ℕ`, `f i = ⌈i / 2⌉` and `g j = 2 * j` run a transducer every
other step, holding each action for two steps.

## Main results

* `Set.MapsTo.pull`: read a family on a set at the images of the indices of another set.
* `Transducer.reindex`: the transducer over `T'`.
* `Transducer.reindexIso`: reindexing along an order isomorphism.
* `Interface.reindex`, `Transducer.interface_reindex`: reindexing an interface, compatibly with
  reindexing transducers.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel

noncomputable section

variable {T T' A O : Type} [LinearOrder T] [LinearOrder T'] [MeasurableSpace A]
  [MeasurableSpace O]

section Pull

variable {α α' β : Type} [MeasurableSpace β]

/-- Read a path over `α'` at the indices `f i`. -/
def pullPath (f : α → α') (x : α' → β) : α → β := fun i ↦ x (f i)

@[fun_prop]
lemma measurable_pullPath (f : α → α') : Measurable (pullPath (β := β) f) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- Read a family over `t` at the indices `f i`, `i ∈ s`. -/
def Set.MapsTo.pull {f : α → α'} {s : Set α} {t : Set α'} (h : Set.MapsTo f s t) (x : t → β) :
    s → β :=
  fun i ↦ x ⟨f i, h i.2⟩

@[fun_prop]
lemma Set.MapsTo.measurable_pull {f : α → α'} {s : Set α} {t : Set α'} (h : Set.MapsTo f s t) :
    Measurable (h.pull (β := β)) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

end Pull

namespace Transducer

variable (t : Transducer T A O) (f : T → T') (g : T' → T)

/-- The kernel of the reindexed transducer: run `t` on the actions read at `f`, and read the
outputs at `g`. -/
def reindexKernel : Kernel (t.S × (T' → A)) (T' → t.S × O) :=
  (t.K.1.comap (fun p ↦ (p.1, pullPath f p.2)) (by fun_prop)).map (pullPath g)

instance : IsMarkovKernel (t.reindexKernel f g) :=
  IsMarkovKernel.map _ (by fun_prop)

omit [LinearOrder T'] in
lemma reindexKernel_apply (s : t.S) (a : T' → A) :
    t.reindexKernel f g (s, a) = (t.K.1 (s, pullPath f a)).map (pullPath g) := by
  rw [reindexKernel, Kernel.map_apply _ (by fun_prop), comap_apply]

variable {f g}

/-- The reindexed kernel is causal and Markov: split it at `d'` by splitting `t` at `g d'`. -/
lemma isCausalMarkov_reindexKernel (hfg : GaloisConnection f g) (hg : StrictMono g) :
    (t.reindexKernel f g).IsCausalMarkov := by
  intro d'
  have hIicA : Set.MapsTo f (Set.Iic (g d')) (Set.Iic d') := fun _ hi ↦ hfg.l_le hi
  have hIoiA : Set.MapsTo f (Set.Ioi (g d')) (Set.Ioi d') := fun _ hi ↦
    lt_of_not_ge fun h ↦ (not_le_of_gt hi) (hfg.le_u h)
  have hIicO : Set.MapsTo g (Set.Iic d') (Set.Iic (g d')) := fun _ hj ↦ hfg.monotone_u hj
  have hIoiO : Set.MapsTo g (Set.Ioi d') (Set.Ioi (g d')) := fun _ hj ↦ hg hj
  obtain ⟨past, future, _, _, hsplit⟩ := t.causalMarkov (g d')
  refine ⟨(past.comap (fun p ↦ (p.1, hIicA.pull p.2)) (by fun_prop)).map hIicO.pull,
    (future.comap (fun p ↦ (p.1, hIoiA.pull p.2)) (by fun_prop)).map hIoiO.pull,
    IsMarkovKernel.map _ (by fun_prop), IsMarkovKernel.map _ (by fun_prop), fun s a ↦ ?_⟩
  have hpush : Measurable fun p : (Set.Iic (g d') → t.S × O) × (Set.Ioi (g d') → t.S × O) ↦
      (hIicO.pull p.1, hIoiO.pull p.2) := by fun_prop
  calc (t.reindexKernel f g (s, a)).map (splitIicIoi d')
      = ((t.K.1 (s, pullPath f a)).map (splitIicIoi (g d'))).map
          (fun p ↦ (hIicO.pull p.1, hIoiO.pull p.2)) := by
        rw [reindexKernel_apply, Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map hpush (by fun_prop)]
        rfl
    _ = _ := by
        let future' : Kernel (t.S × (Set.Ioi d' → A)) (Set.Ioi d' → t.S × O) :=
          (future.comap (fun p ↦ (p.1, hIoiA.pull p.2)) (by fun_prop)).map hIoiO.pull
        have : IsMarkovKernel future' := IsMarkovKernel.map _ (by fun_prop)
        rw [hsplit]
        refine (Measure.map_compProd_eq _ _ (by fun_prop) (g := fun _ w ↦ hIoiO.pull w)
          (by fun_prop) (future'.comap (fun z ↦ ((z ⟨d', Set.mem_Iic.2 le_rfl⟩).1,
            restrictIoi d' a)) (by fun_prop)) fun x ↦ ?_).trans ?_
        · rw [comap_apply, comap_apply, Kernel.map_apply _ (by fun_prop), comap_apply]
          rfl
        · rw [Kernel.map_apply _ (by fun_prop), comap_apply]
          rfl

/-- **Reindexing a transducer** along maps `f : T → T'` and `g : T' → T` forming a Galois
connection, with `g` strictly monotone: the same states, run on the actions read at `f`, with the
outputs read at `g`. -/
abbrev reindex (hfg : GaloisConnection f g) (hg : StrictMono g) : Transducer T' A O where
  S := t.S
  K := ⟨t.reindexKernel f g, inferInstance⟩
  causalMarkov := t.isCausalMarkov_reindexKernel hfg hg

variable (hfg : GaloisConnection f g) (hg : StrictMono g)

lemma reindex_K_apply (s : t.S) (a : T' → A) :
    (t.reindex hfg hg).K.1 (s, a) = (t.K.1 (s, pullPath f a)).map (pullPath g) :=
  t.reindexKernel_apply f g s a

/-- **Reindexing a transducer along an order isomorphism** `e : T ≃o T'`: run on the actions read
at `e`, with the outputs read at `e.symm`. -/
abbrev reindexIso (e : T ≃o T') : Transducer T' A O :=
  t.reindex e.to_galoisConnection e.symm.strictMono

end Transducer

/-! ### Reindexing interfaces -/

namespace Interface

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
  rw [Interface.reindex_K_apply, interface_K_apply, interface_K_apply, reindex_K_apply,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
