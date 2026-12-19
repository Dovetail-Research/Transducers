import Transducers.Hom.Basic
import Transducers.EpsHom.TotalVariation

/-!
# Approximate homomorphisms of transducers

An *ε-homomorphism* ([1] Definition 8) keeps the maps `φ`, `f` and `g` of a homomorphism
(`Transducer.HomData`), but only asks the two transducers to agree up to `ε` in total variation, on
their outputs up to a horizon `τ`: running `t'` from the translated state on the translated
actions, and pushing the outputs of `t` forward along `φ` and `f`, give laws on the paths up to `τ`
at distance at most `ε`.

In discrete time, a stationary transducer runs on the positive times `Set.Ioi (0 : ℕ)`, and the
horizon `τ = 1` compares a single step: this is [1] Definition 8. [1] also compares
initial distributions; here transducers have no initial distribution, and the results are stated
from each initial state.

Total variation is Mathlib's `etvDist`, which is twice that of [1]: this rescales `ε`, and leaves
the results unchanged.

## Main results

* `Transducer.HomData.tvDistIic`: the distance up to a horizon that ε-homomorphisms bound.
* `Transducer.EpsHom t t' ε τ`: ε-homomorphisms up to the horizon `τ`.
* `Transducer.Hom.toEpsHom`: a homomorphism is a `0`-homomorphism.
* `Transducer.EpsHom.comp`: ε-homomorphisms compose, adding their errors ([1] Proposition 2).
* `Transducer.IsEpsReduction`: approximate reductions, which compose in the same way.
-/

open MeasureTheory ProbabilityTheory Kernel

open scoped ENNReal

variable {T A O A' O' A'' O'' : Type} [LinearOrder T] [MeasurableSpace A] [MeasurableSpace O]
  [MeasurableSpace A'] [MeasurableSpace O'] [MeasurableSpace A''] [MeasurableSpace O'']
  (t : Transducer T A O) (t' : Transducer T A' O') (t'' : Transducer T A'' O'')

variable {t t'} in
/-- The total variation distance, on the paths up to `d`, between running `t'` from `φ s` on the
translated actions and pushing the run of `t` from `s` on `a` forward along `φ` and `f`. -/
noncomputable def Transducer.HomData.tvDistIic (h : t.HomData t') (d : T) (s : t.S) (a : T → A) :
    ℝ≥0∞ :=
  etvDist ((t' (h.φ s, fun e ↦ h.g (a e))).map (restrictIic d))
    (((t (s, a)).map fun y e ↦ Prod.map h.φ h.f (y e)).map (restrictIic d))

/-- An **ε-homomorphism up to the horizon `τ`** ([1] Definition 8, with `τ = 1` in
discrete time): measurable maps `φ` on states, `f` on observations and `g` on actions such that,
from every state `s` and on every action path `a`, running `t'` from `φ s` on the translated
actions and pushing the outputs of `t` forward along `φ` and `f` give laws on the paths up to `τ`
at total variation distance at most `ε`. -/
structure Transducer.EpsHom (ε : ℝ≥0∞) (τ : T) extends t.HomData t' where
  tvDistIic_le : ∀ s a, toHomData.tvDistIic τ s a ≤ ε

variable {t t' t''} {ε ε' : ℝ≥0∞} {τ : T}

/-- **A homomorphism is a `0`-homomorphism**, up to every horizon. -/
def Transducer.Hom.toEpsHom (h : t.Hom t') (τ : T) : t.EpsHom t' 0 τ where
  toHomData := h.toHomData
  tvDistIic_le s a := by rw [HomData.tvDistIic, h.compat_apply, etvDist_self]

namespace Transducer.EpsHom

/-- An ε-homomorphism is an ε'-homomorphism for every `ε' ≥ ε`. -/
def mono (h : t.EpsHom t' ε τ) (hε : ε ≤ ε') : t.EpsHom t' ε' τ where
  toHomData := h.toHomData
  tvDistIic_le s a := (h.tvDistIic_le s a).trans hε

variable (t) in
/-- The identity `0`-homomorphism. -/
protected def id (τ : T) : t.EpsHom t 0 τ :=
  (Hom.id t).toEpsHom τ

/-- **ε-homomorphisms compose, adding their errors** ([1] Proposition 2): an `ε`-homomorphism
from `t` to `t'` followed by an `ε'`-homomorphism from `t'` to `t''` is an
`ε + ε'`-homomorphism. -/
def comp (h' : t'.EpsHom t'' ε' τ) (h : t.EpsHom t' ε τ) : t.EpsHom t'' (ε + ε') τ where
  φ := h'.φ ∘ h.φ
  f := h'.f ∘ h.f
  g := h'.g ∘ h.g
  tvDistIic_le s a := by
    let push' : (T → t'.S × O') → T → t''.S × O'' := fun y d ↦ Prod.map h'.φ h'.f (y d)
    -- Pushing forward along `h'` commutes with looking up to `τ`, and does not increase distances.
    have hcomm : ∀ ν : Measure (T → t'.S × O'), (ν.map push').map (restrictIic τ) =
        (ν.map (restrictIic τ)).map fun z e ↦ Prod.map h'.φ h'.f (z e) := fun ν ↦ by
      rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop)
        (by fun_prop)]
      rfl
    have hpush : ((t (s, a)).map fun y d ↦ Prod.map (h'.φ ∘ h.φ) (h'.f ∘ h.f) (y d)) =
        ((t (s, a)).map fun y d ↦ Prod.map h.φ h.f (y d)).map push' := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [HomData.tvDistIic, hpush, add_comm]
    refine (etvDist_triangle _ (((t' (h.φ s, fun d ↦ h.g (a d))).map push').map
      (restrictIic τ)) _).trans (add_le_add (h'.tvDistIic_le (h.φ s) fun d ↦ h.g (a d)) ?_)
    rw [hcomm, hcomm]
    exact (etvDist_map_le (by fun_prop)).trans (h.tvDistIic_le s a)

@[simp] lemma comp_φ (h' : t'.EpsHom t'' ε' τ) (h : t.EpsHom t' ε τ) :
    (h'.comp h).φ = h'.φ ∘ h.φ := rfl
@[simp] lemma comp_f (h' : t'.EpsHom t'' ε' τ) (h : t.EpsHom t' ε τ) :
    (h'.comp h).f = h'.f ∘ h.f := rfl
@[simp] lemma comp_g (h' : t'.EpsHom t'' ε' τ) (h : t.EpsHom t' ε τ) :
    (h'.comp h).g = h'.g ∘ h.g := rfl

end Transducer.EpsHom

/-! ### Approximate reductions -/

section Reduction

variable {t t' t'' : Transducer T A O}

/-- `t'` is an **ε-reduction** of `t` up to the horizon `τ`: there is an ε-homomorphism from `t`
to `t'` which is a reduction. -/
def Transducer.IsEpsReduction (t t' : Transducer T A O) (ε : ℝ≥0∞) (τ : T) : Prop :=
  ∃ h : t.EpsHom t' ε τ, h.reduction

lemma Transducer.IsReduction.isEpsReduction (h : t.IsReduction t') (τ : T) :
    t.IsEpsReduction t' 0 τ :=
  ⟨h.reduction.toEpsHom τ, h.reduction_spec⟩

lemma Transducer.IsEpsReduction.refl (t : Transducer T A O) (τ : T) : t.IsEpsReduction t 0 τ :=
  (Transducer.IsReduction.refl t).isEpsReduction τ

lemma Transducer.IsEpsReduction.mono (h : t.IsEpsReduction t' ε τ) (hε : ε ≤ ε') :
    t.IsEpsReduction t' ε' τ :=
  ⟨h.choose.mono hε, h.choose_spec⟩

/-- **Approximate reductions compose, adding their errors** ([1] Proposition 2). -/
lemma Transducer.IsEpsReduction.trans (h : t.IsEpsReduction t' ε τ)
    (h' : t'.IsEpsReduction t'' ε' τ) : t.IsEpsReduction t'' (ε + ε') τ := by
  obtain ⟨h, hs, hf, hg⟩ := h
  obtain ⟨h', hs', hf', hg'⟩ := h'
  refine ⟨h'.comp h, hs'.comp hs, ?_, ?_⟩
  · rw [Transducer.EpsHom.comp_f, hf', hf]; rfl
  · rw [Transducer.EpsHom.comp_g, hg', hg]; rfl

end Reduction
