import Transducers.AnticipationFree

/-!
# Reindexing transducers along an isomorphism of time

An order isomorphism `e : T ≃o T'` of index types moves a transducer over `T` to a transducer
over `T'` with the same states: feed it the actions read at `e`, and read its outputs at `e.symm`.
The causal-Markov property is carried along, since `e` maps the past and the future of an index
to the past and the future of its image.

## Main results

* `Transducer.reindex`: the transducer over `T'`.
* `Transducer.obsKernel_reindex`: its observation kernel is the reindexed observation kernel.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel

noncomputable section

variable {T T' A O : Type} [LinearOrder T] [LinearOrder T'] [MeasurableSpace A]
  [MeasurableSpace O]

namespace OrderIso

variable {β : Type} [MeasurableSpace β] (e : T ≃o T')

/-- Read a path over `T'` at the indices `e i`. -/
def pullPath (x : T' → β) : T → β := fun i ↦ x (e i)

@[fun_prop]
lemma measurable_pullPath : Measurable (e.pullPath (β := β)) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

omit [MeasurableSpace β] in
lemma pullPath_symm_pullPath (x : T → β) : e.pullPath (e.symm.pullPath x) = x :=
  funext fun i ↦ congrArg x (e.symm_apply_apply i)

/-- Read the past of `d'` at the indices `e i`, `i ≤ e.symm d'`. -/
def pullIic (d' : T') (x : Set.Iic d' → β) : Set.Iic (e.symm d') → β :=
  fun i ↦ x ⟨e i, Set.mem_Iic.2 (e.le_symm_apply.1 i.2)⟩

@[fun_prop]
lemma measurable_pullIic (d' : T') : Measurable (e.pullIic (β := β) d') :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- Read the future of `d'` at the indices `e i`, `i > e.symm d'`. -/
def pullIoi (d' : T') (x : Set.Ioi d' → β) : Set.Ioi (e.symm d') → β :=
  fun i ↦ x ⟨e i, Set.mem_Ioi.2 (e.symm_apply_lt.1 i.2)⟩

@[fun_prop]
lemma measurable_pullIoi (d' : T') : Measurable (e.pullIoi (β := β) d') :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- Read the past of `e.symm d'` at the indices `e.symm j`, `j ≤ d'`. -/
def pushIic (d' : T') (x : Set.Iic (e.symm d') → β) : Set.Iic d' → β :=
  fun j ↦ x ⟨e.symm j, Set.mem_Iic.2 (e.symm.monotone j.2)⟩

@[fun_prop]
lemma measurable_pushIic (d' : T') : Measurable (e.pushIic (β := β) d') :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- Read the future of `e.symm d'` at the indices `e.symm j`, `j > d'`. -/
def pushIoi (d' : T') (x : Set.Ioi (e.symm d') → β) : Set.Ioi d' → β :=
  fun j ↦ x ⟨e.symm j, Set.mem_Ioi.2 (e.symm.strictMono j.2)⟩

@[fun_prop]
lemma measurable_pushIoi (d' : T') : Measurable (e.pushIoi (β := β) d') :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

end OrderIso

namespace Transducer

variable (t : Transducer T A O) (e : T ≃o T')

/-- The kernel of the reindexed transducer: run `t` on the actions read at `e`, and read the
outputs at `e.symm`. -/
def reindexKernel : Kernel (t.S × (T' → A)) (T' → t.S × O) :=
  (t.K.1.comap (fun p ↦ (p.1, e.pullPath p.2)) (by fun_prop)).map e.symm.pullPath

instance : IsMarkovKernel (t.reindexKernel e) :=
  IsMarkovKernel.map _ (by fun_prop)

lemma reindexKernel_apply (s : t.S) (a : T' → A) :
    t.reindexKernel e (s, a) = (t.K.1 (s, e.pullPath a)).map e.symm.pullPath := by
  rw [reindexKernel, Kernel.map_apply _ (by fun_prop), comap_apply]

/-- The reindexed kernel is causal and Markov: split it at `d'` by splitting `t` at
`e.symm d'`. -/
lemma isCausalMarkov_reindexKernel : (t.reindexKernel e).IsCausalMarkov := by
  intro d'
  obtain ⟨past, future, _, _, hsplit⟩ := t.causalMarkov (e.symm d')
  refine ⟨(past.comap (fun p ↦ (p.1, e.pullIic d' p.2)) (by fun_prop)).map (e.pushIic d'),
    (future.comap (fun p ↦ (p.1, e.pullIoi d' p.2)) (by fun_prop)).map (e.pushIoi d'),
    IsMarkovKernel.map _ (by fun_prop), IsMarkovKernel.map _ (by fun_prop), fun s a ↦ ?_⟩
  have hpush : Measurable fun p : (Set.Iic (e.symm d') → t.S × O) ×
      (Set.Ioi (e.symm d') → t.S × O) ↦ (e.pushIic d' p.1, e.pushIoi d' p.2) := by fun_prop
  calc (t.reindexKernel e (s, a)).map (splitIicIoi d')
      = ((t.K.1 (s, e.pullPath a)).map (splitIicIoi (e.symm d'))).map
          (fun p ↦ (e.pushIic d' p.1, e.pushIoi d' p.2)) := by
        rw [reindexKernel_apply, Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map hpush (by fun_prop)]
        rfl
    _ = _ := by
        let future' : Kernel (t.S × (Set.Ioi d' → A)) (Set.Ioi d' → t.S × O) :=
          (future.comap (fun p ↦ (p.1, e.pullIoi d' p.2)) (by fun_prop)).map (e.pushIoi d')
        have : IsMarkovKernel future' := IsMarkovKernel.map _ (by fun_prop)
        rw [hsplit]
        refine (Measure.map_compProd_eq _ _ (by fun_prop) (g := fun _ w ↦ e.pushIoi d' w)
          (by fun_prop) (future'.comap (fun z ↦ ((z ⟨d', Set.mem_Iic.2 le_rfl⟩).1,
            restrictIoi d' a)) (by fun_prop)) fun x ↦ ?_).trans ?_
        · rw [comap_apply, comap_apply, Kernel.map_apply _ (by fun_prop), comap_apply]
          rfl
        · rw [Kernel.map_apply _ (by fun_prop), comap_apply]
          rfl

/-- **Reindexing a transducer** along an order isomorphism `e : T ≃o T'` of index types: the same
states, run on the actions read at `e`, with the outputs read at `e.symm`. -/
abbrev reindex : Transducer T' A O where
  S := t.S
  K := ⟨t.reindexKernel e, inferInstance⟩
  causalMarkov := t.isCausalMarkov_reindexKernel e

lemma reindex_K_apply (s : t.S) (a : T' → A) :
    (t.reindex e).K.1 (s, a) = (t.K.1 (s, e.pullPath a)).map e.symm.pullPath :=
  t.reindexKernel_apply e s a

/-- The observation kernel of the reindexed transducer is the reindexed observation kernel. -/
theorem obsKernel_reindex (s : t.S) (a : T' → A) :
    (t.reindex e).obsKernel s a = (t.obsKernel s (e.pullPath a)).map e.symm.pullPath := by
  rw [Transducer.obsKernel_apply (t.reindex e), reindex_K_apply, obsKernel_apply,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end Transducer
