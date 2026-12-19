import Transducers.Linear.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The Hankel construction

The *Hankel matrix* of a formal series `F` on words ([1] Definition 4) has the entries
`H(u, v) = F(u v)`; its row at `u` is the series `h(u) = v ↦ F(u v)`. The rows span a space `V_F`,
whose dimension is the rank of the Hankel matrix.

The rows make up a linear transducer `G_F` generating `F`: start from the row `h(ε)` (the `ξ_I`
of [1]), read a letter `σ` by shifting a series `r` to `v ↦ r(σ v)`, which takes `h(u)` to
`h(u σ)`, and evaluate at the empty word (the `λ_I` of [1]). The shift is linear on all series, so
it is well defined on `V_F` as soon as it maps the rows into `V_F`.

Every linear transducer `G` whose space is spanned by its reachable vectors `M_w ξ` reduces to the
Hankel transducer of its series, along `M_w ξ ↦ h(w)` ([1] Lemma 1). So the rank of the Hankel
matrix is at most the dimension of every linear transducer generating `F`.

## Main results

* `hankelRow`, `hankelSpan`, `hankelRank`: the rows of the Hankel matrix, their span, and its
  rank ([1] Definition 4).
* `LinearTransducer.hankel F`: the Hankel transducer `G_F`, which generates `F`
  (`LinearTransducer.series_hankel`).
* `LinearTransducer.isReduction_hankel`: [1] Lemma 1.
* `LinearTransducer.hankelRank_le`: the Hankel transducer is minimal.
-/

variable {A O : Type}

/-- The **row of the Hankel matrix** of `F` at `u`: `h(u)(v) = F(u v)`. -/
def hankelRow (F : List (A × O) → ℝ) (u : List (A × O)) : List (A × O) → ℝ :=
  fun v ↦ F (u ++ v)

/-- The span `V_F` of the rows of the Hankel matrix of `F`. -/
def hankelSpan (F : List (A × O) → ℝ) : Submodule ℝ (List (A × O) → ℝ) :=
  Submodule.span ℝ (Set.range (hankelRow F))

/-- The **rank of the Hankel matrix** of `F` (`dim(I)` in [1] Definition 4). -/
noncomputable def hankelRank (F : List (A × O) → ℝ) : Cardinal :=
  Module.rank ℝ (hankelSpan F)

lemma hankelRow_mem (F : List (A × O) → ℝ) (u : List (A × O)) : hankelRow F u ∈ hankelSpan F :=
  Submodule.subset_span ⟨u, rfl⟩

/-- The shift of series by the letter `σ`: `r ↦ (v ↦ r(σ v))`. -/
def seriesShift (x : A × O) : (List (A × O) → ℝ) →ₗ[ℝ] List (A × O) → ℝ :=
  LinearMap.funLeft ℝ ℝ (List.cons x)

lemma seriesShift_hankelRow (F : List (A × O) → ℝ) (x : A × O) (u : List (A × O)) :
    seriesShift x (hankelRow F u) = hankelRow F (u ++ [x]) := by
  funext v
  simp [seriesShift, LinearMap.funLeft_apply, hankelRow]

/-- The shift maps the span of the rows into itself. -/
lemma hankelSpan_le_comap_seriesShift (F : List (A × O) → ℝ) (x : A × O) :
    hankelSpan F ≤ (hankelSpan F).comap (seriesShift x) :=
  Submodule.span_le.2 fun _ ⟨u, hu⟩ ↦ by
    rw [← hu, SetLike.mem_coe, Submodule.mem_comap, seriesShift_hankelRow]
    exact hankelRow_mem F _

namespace LinearTransducer

/-- The **Hankel transducer** `G_F = (V_F, ξ_F, λ_F, {R_σ})` of a formal series `F` ([1], after
Definition 4): the span of the rows of the Hankel matrix, starting from the row `h(ε)`, reading
letters by shifting, and evaluating at the empty word. -/
noncomputable abbrev hankel (F : List (A × O) → ℝ) : LinearTransducer A O where
  V := hankelSpan F
  ξ := ⟨hankelRow F [], hankelRow_mem F []⟩
  lam := LinearMap.proj [] ∘ₗ (hankelSpan F).subtype
  M x := (seriesShift x).restrict (hankelSpan_le_comap_seriesShift F x)

/-- The Hankel transducer reads the word `w` from the row `h(u)` into the row `h(u w)`. -/
lemma hankel_Mword_hankelRow (F : List (A × O) → ℝ) (w u : List (A × O)) :
    (((hankel F).Mword w ⟨hankelRow F u, hankelRow_mem F u⟩ : hankelSpan F) :
      List (A × O) → ℝ) = hankelRow F (u ++ w) := by
  induction w generalizing u with
  | nil => simp
  | cons x w ih =>
    rw [Mword_cons, LinearMap.comp_apply]
    have hx : (hankel F).M x ⟨hankelRow F u, hankelRow_mem F u⟩ =
        ⟨hankelRow F (u ++ [x]), hankelRow_mem F _⟩ :=
      Subtype.ext (seriesShift_hankelRow F x u)
    rw [hx, ih, List.append_assoc, List.singleton_append]

/-- The reachable vectors of the Hankel transducer are the rows: `R_w ξ_F = h(w)`. -/
lemma hankel_Mword_ξ (F : List (A × O) → ℝ) (w : List (A × O)) :
    (((hankel F).Mword w (hankel F).ξ : hankelSpan F) : List (A × O) → ℝ) = hankelRow F w :=
  hankel_Mword_hankelRow F w []

/-- **The Hankel transducer generates its series**: `λ_F (R_w ξ_F) = F(w)`. -/
@[simp] theorem series_hankel (F : List (A × O) → ℝ) : (hankel F).series = F := by
  funext w
  change ((((hankel F).Mword w (hankel F).ξ : hankelSpan F)) : List (A × O) → ℝ) [] = F w
  rw [hankel_Mword_ξ, hankelRow, List.append_nil]

variable (G : LinearTransducer A O)

/-- The span of the vectors `M_w ξ` reachable from the initial vector. -/
def reachable : Submodule ℝ G.V :=
  Submodule.span ℝ (Set.range fun w ↦ G.Mword w G.ξ)

/-- The map sending a state `x` to the series `v ↦ λ (M_v x)` it generates: it sends `M_w ξ` to
the row `h(w)` of the Hankel matrix of `F_G`. -/
def toSeries : G.V →ₗ[ℝ] List (A × O) → ℝ :=
  LinearMap.pi fun v ↦ G.lam ∘ₗ G.Mword v

lemma toSeries_Mword_ξ (w : List (A × O)) :
    G.toSeries (G.Mword w G.ξ) = hankelRow G.series w := by
  funext v
  change G.lam (G.Mword v (G.Mword w G.ξ)) = G.series (w ++ v)
  rw [series, Mword_append, LinearMap.comp_apply]

/-- The rows of the Hankel matrix of `F_G` are the images of the reachable vectors. -/
lemma map_reachable_toSeries : G.reachable.map G.toSeries = hankelSpan G.series := by
  have h : (G.toSeries ∘ fun w ↦ G.Mword w G.ξ) = hankelRow G.series :=
    funext G.toSeries_Mword_ξ
  rw [reachable, Submodule.map_span, hankelSpan, ← Set.range_comp, h]

/-- **Every linear transducer spanned by its reachable vectors reduces to the Hankel transducer
of its series** ([1] Lemma 1), along `M_w ξ ↦ h(w)`. -/
theorem isReduction_hankel (hG : G.reachable = ⊤) : G.IsReduction (hankel G.series) := by
  have hrange : ∀ x, G.toSeries x ∈ hankelSpan G.series := fun x ↦ by
    rw [← map_reachable_toSeries, hG]
    exact Submodule.mem_map_of_mem Submodule.mem_top
  let L : G.V →ₗ[ℝ] (hankel G.series).V := G.toSeries.codRestrict _ hrange
  refine ⟨⟨L, ?_, fun x ↦ ?_, ?_⟩, ?_⟩
  · exact Subtype.ext (G.toSeries_Mword_ξ [])
  · exact LinearMap.ext fun y ↦ Subtype.ext rfl
  · exact LinearMap.ext fun y ↦ rfl
  · -- Every row is the image of a reachable vector.
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro ⟨r, hr⟩ -
    rw [← map_reachable_toSeries, hG, Submodule.map_top] at hr
    obtain ⟨y, rfl⟩ := hr
    exact ⟨y, rfl⟩

/-- **The Hankel transducer is minimal**: the rank of the Hankel matrix of `F_G` is at most the
dimension of `G`. -/
theorem hankelRank_le : hankelRank G.series ≤ Module.rank ℝ G.V := by
  rw [hankelRank, ← map_reachable_toSeries]
  exact (rank_map_le _ _).trans (Submodule.rank_le _)

end LinearTransducer
