import Transducers.Linear.Hankel
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-!
# Contractive linear transducers

A linear transducer `G = (V, ξ, λ, {M_σ})` is *contractive* for a norm on `V` ([1] Definition 9)
if `‖ξ‖ ≤ 1`, `‖λ‖ ≤ 1` and every `M_σ` is nonexpansive. Then no word increases the norm of a
state, and the formal series is bounded by `1`.

The norm is given explicitly, as a `Seminorm ℝ G.V`: contractivity depends on it, and a
seminorm is all the definition needs. ([1] asks for a norm.)

The Hankel transducer of a series `F` bounded by `1` is contractive for the *prediction norm*
`‖r‖ = sup_v |r(v)|` ([1], after Definition 9).

## Main results

* `LinearTransducer.IsContractive`: [1] Definition 9.
* `LinearTransducer.IsContractive.abs_series_le_one`: the series of a contractive transducer is
  bounded by `1`.
* `predNorm F`: the prediction norm on the span of the Hankel rows of `F`.
* `LinearTransducer.hankel_isContractive`: the Hankel transducer is contractive for the
  prediction norm.
-/

variable {A O : Type}

namespace LinearTransducer

/-- A linear transducer `G` is **contractive** for the seminorm `p` on its states
([1] Definition 9): `p ξ ≤ 1`, `|λ x| ≤ p x` (that is, `‖λ‖ ≤ 1`) and `p (M_σ x) ≤ p x`. -/
structure IsContractive (G : LinearTransducer A O) (p : Seminorm ℝ G.V) : Prop where
  /-- `‖ξ‖ ≤ 1`. -/
  le_one : p G.ξ ≤ 1
  /-- `‖λ‖ ≤ 1`. -/
  abs_lam_le : ∀ x, |G.lam x| ≤ p x
  /-- Every `M_σ` is nonexpansive. -/
  M_le : ∀ σ x, p (G.M σ x) ≤ p x

variable {G : LinearTransducer A O} {p : Seminorm ℝ G.V}

/-- In a contractive transducer, no word increases the norm. -/
lemma IsContractive.Mword_le (hG : G.IsContractive p) (w : List (A × O)) (x : G.V) :
    p (G.Mword w x) ≤ p x := by
  induction w generalizing x with
  | nil => simp
  | cons σ w ih => exact (ih _).trans (hG.M_le σ x)

/-- In a contractive transducer, every reachable vector `M_w ξ` has norm at most `1`. -/
lemma IsContractive.Mword_ξ_le (hG : G.IsContractive p) (w : List (A × O)) :
    p (G.Mword w G.ξ) ≤ 1 :=
  (hG.Mword_le w _).trans hG.le_one

/-- The formal series of a contractive transducer is bounded by `1`. -/
lemma IsContractive.abs_series_le_one (hG : G.IsContractive p) (w : List (A × O)) :
    |G.series w| ≤ 1 :=
  (hG.abs_lam_le _).trans (hG.Mword_ξ_le w)

end LinearTransducer

/-! ### The prediction norm -/

section PredNorm

variable (F : List (A × O) → ℝ)

/-- If `F` is bounded, so is every series in the span of its Hankel rows. -/
lemma bddAbove_abs_of_mem_hankelSpan (hF : BddAbove (Set.range fun w ↦ |F w|))
    {r : List (A × O) → ℝ} (hr : r ∈ hankelSpan F) : BddAbove (Set.range fun v ↦ |r v|) := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨u, rfl⟩ := hr
    obtain ⟨C, hC⟩ := hF
    exact ⟨C, Set.forall_mem_range.2 fun v ↦ hC ⟨u ++ v, rfl⟩⟩
  | zero => exact ⟨0, Set.forall_mem_range.2 fun v ↦ by simp⟩
  | add r s _ _ hr hs =>
    obtain ⟨C, hC⟩ := hr
    obtain ⟨D, hD⟩ := hs
    refine ⟨C + D, Set.forall_mem_range.2 fun v ↦ ?_⟩
    exact (abs_add_le _ _).trans (add_le_add (hC ⟨v, rfl⟩) (hD ⟨v, rfl⟩))
  | smul c r _ hr =>
    obtain ⟨C, hC⟩ := hr
    refine ⟨|c| * C, Set.forall_mem_range.2 fun v ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC ⟨v, rfl⟩) (abs_nonneg c)

/-- The **prediction norm** on the span of the Hankel rows of `F` ([1], after Definition 9):
`‖r‖ = sup_v |r(v)|`, the supremum of the seminorms `r ↦ |r(v)|`. It is the supremum when `F` is
bounded (`predNorm_apply`); otherwise the supremum is not defined, and the value is
unspecified. -/
noncomputable def predNorm : Seminorm ℝ (hankelSpan F) :=
  ⨆ v, (normSeminorm ℝ ℝ).comp (LinearMap.proj v ∘ₗ (hankelSpan F).subtype)

variable {F}

lemma predNorm_apply (hF : BddAbove (Set.range fun w ↦ |F w|)) (r : hankelSpan F) :
    predNorm F r = ⨆ v, |(r : List (A × O) → ℝ) v| := by
  rw [predNorm, Seminorm.iSup_apply]
  · rfl
  · exact Seminorm.bddAbove_range_iff.2 fun r ↦ bddAbove_abs_of_mem_hankelSpan F hF r.2

lemma abs_le_predNorm (hF : BddAbove (Set.range fun w ↦ |F w|)) (r : hankelSpan F)
    (v : List (A × O)) : |(r : List (A × O) → ℝ) v| ≤ predNorm F r := by
  rw [predNorm_apply hF]
  exact le_ciSup (bddAbove_abs_of_mem_hankelSpan F hF r.2) v

/-- **The Hankel transducer of a series bounded by `1` is contractive for the prediction norm**
([1], after Definition 9). -/
theorem LinearTransducer.hankel_isContractive (hF : ∀ w, |F w| ≤ 1) :
    (hankel F).IsContractive (predNorm F) := by
  have hb : BddAbove (Set.range fun w ↦ |F w|) := ⟨1, Set.forall_mem_range.2 hF⟩
  refine ⟨?_, fun r ↦ abs_le_predNorm hb r [], fun σ r ↦ ?_⟩
  · rw [predNorm_apply hb]
    exact ciSup_le fun v ↦ hF _
  · rw [predNorm_apply hb]
    exact ciSup_le fun v ↦ abs_le_predNorm hb r (σ :: v)

end PredNorm
