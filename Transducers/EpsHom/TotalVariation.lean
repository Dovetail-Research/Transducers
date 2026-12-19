import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Total variation

Facts about Mathlib's total variation distance `etvDist` that Mathlib does not have yet. Note that
`etvDist` takes values in `[0, 2]` on probability measures: it is twice the total variation
distance of [1].

## Main results

* `MeasureTheory.tsub_le_etvDist`: the difference of total masses is at most the distance.
* `MeasureTheory.etvDist_map_le`: pushing forward does not increase the distance.
* `MeasureTheory.etvDist_le_two_mul`: between probability measures, the distance is at most `2 δ`
  as soon as each set has at most `δ` more mass under the first.
* `MeasureTheory.etvDist_compProd_le_left`: following two measures by the same Markov kernel does
  not increase their distance.
* `MeasureTheory.etvDist_compProd_le_right`: following a measure by two Markov kernels at distance
  at most `ε` everywhere gives measures at distance at most `ε`.
-/

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ ν : Measure α}

/-- The difference of the total masses of two finite measures is at most their distance. -/
lemma tsub_le_etvDist [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ν Set.univ - μ Set.univ ≤ etvDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  rw [hs.etvDist_eq, ← measure_add_measure_compl hs.measurableSet,
    ← measure_add_measure_compl (μ := μ) hs.measurableSet, tsub_le_iff_right]
  have hc : ν sᶜ ≤ μ sᶜ := by
    simpa [hs.measurableSet.compl] using hs.ge_on_compl Set.univ
  calc ν s + ν sᶜ ≤ (ν s - μ s + μ s) + μ sᶜ := add_le_add le_tsub_add hc
    _ = ν s - μ s + 0 + (μ s + μ sᶜ) := by ring
    _ ≤ ν s - μ s + (μ sᶜ - ν sᶜ) + (μ s + μ sᶜ) := by gcongr; exact zero_le

/-- **Pushing forward does not increase the total variation distance.** -/
lemma etvDist_map_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → β} (hf : Measurable f) :
    etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition (μ.map f) (ν.map f)
  have hA : MeasurableSet (f ⁻¹' s) := hf hs.measurableSet
  rw [hs.etvDist_eq, Measure.map_apply hf hs.measurableSet, Measure.map_apply hf hs.measurableSet,
    Measure.map_apply hf hs.measurableSet.compl, Measure.map_apply hf hs.measurableSet.compl,
    Set.preimage_compl, ← etvDist_restrict_add_compl hA]
  refine add_le_add ?_ ?_
  · simpa [hA] using tsub_le_etvDist (μ := μ.restrict (f ⁻¹' s)) (ν := ν.restrict (f ⁻¹' s))
  · simpa [hA.compl, etvDist_comm] using
      tsub_le_etvDist (μ := ν.restrict (f ⁻¹' s)ᶜ) (ν := μ.restrict (f ⁻¹' s)ᶜ)

/-! ### Probability measures -/

section Probability

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α}

/-- For probability measures, the distance is twice the excess mass of the first measure on the
complement of a Hahn decomposition. -/
lemma IsHahnDecomposition.etvDist_eq_two_mul (hs : IsHahnDecomposition μ ν s) :
    etvDist μ ν = 2 * (μ sᶜ - ν sᶜ) := by
  rw [hs.etvDist_eq, two_mul]
  congr 1
  -- The two excesses agree, since both measures have total mass `1`.
  have hle : μ s ≤ ν s := by simpa [hs.measurableSet] using hs.le_on Set.univ
  have htot : μ s + μ sᶜ = ν s + ν sᶜ := by
    rw [measure_add_measure_compl hs.measurableSet, measure_add_measure_compl hs.measurableSet,
      measure_univ, measure_univ]
  rw [← add_tsub_cancel_of_le hle, add_assoc] at htot
  rw [ENNReal.add_right_inj (measure_ne_top _ _)] at htot
  rw [htot, ENNReal.add_sub_cancel_right (measure_ne_top _ _)]

omit [IsProbabilityMeasure μ] in
/-- Integrating a function bounded by `1`, a Hahn decomposition bounds the difference. -/
lemma IsHahnDecomposition.lintegral_le (hs : IsHahnDecomposition μ ν s) {f : α → ℝ≥0∞}
    (hf1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + (μ sᶜ - ν sᶜ) := by
  rw [← lintegral_add_compl f hs.measurableSet, ← lintegral_add_compl (μ := ν) f hs.measurableSet,
    add_assoc]
  refine add_le_add (lintegral_mono' hs.le_on le_rfl) ?_
  rw [← Measure.sub_add_cancel_of_le hs.ge_on_compl, lintegral_add_measure, add_comm]
  refine add_le_add le_rfl ?_
  calc ∫⁻ x, f x ∂(μ.restrict sᶜ - ν.restrict sᶜ)
      ≤ ∫⁻ _, 1 ∂(μ.restrict sᶜ - ν.restrict sᶜ) := lintegral_mono hf1
    _ = μ sᶜ - ν sᶜ := by
      rw [lintegral_one, Measure.sub_apply MeasurableSet.univ hs.ge_on_compl,
        Measure.restrict_apply_univ, Measure.restrict_apply_univ]

/-- **The distance bounds integrals of functions bounded by `1`**, up to the factor `2`. -/
lemma lintegral_le_add_etvDist {f : α → ℝ≥0∞} (hf1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + etvDist μ ν / 2 := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  rw [hs.etvDist_eq_two_mul, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero
    ENNReal.ofNat_ne_top]
  exact hs.lintegral_le hf1

/-- **The distance bounds the mass of every set**, up to the factor `2`. -/
lemma measure_le_add_etvDist {A : Set α} (hA : MeasurableSet A) :
    μ A ≤ ν A + etvDist μ ν / 2 := by
  have h := lintegral_le_add_etvDist (μ := μ) (ν := ν) (f := A.indicator 1)
    fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le
  rwa [lintegral_indicator_one hA, lintegral_indicator_one hA] at h

/-- Between probability measures, the distance is at most `2 δ` as soon as each set has at most
`δ` more mass under the first. -/
lemma etvDist_le_two_mul {δ : ℝ≥0∞} (h : ∀ A, MeasurableSet A → μ A ≤ ν A + δ) :
    etvDist μ ν ≤ 2 * δ := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  rw [hs.etvDist_eq_two_mul]
  gcongr
  exact tsub_le_iff_left.2 (h _ hs.measurableSet.compl)

end Probability

/-! ### Composition-products -/

section CompProd

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {κ η : ProbabilityTheory.Kernel α β}
  [IsMarkovKernel κ] [IsMarkovKernel η]

/-- **Following two measures by the same Markov kernel does not increase their distance.** -/
lemma etvDist_compProd_le_left : etvDist (μ ⊗ₘ κ) (ν ⊗ₘ κ) ≤ etvDist μ ν := by
  refine (etvDist_le_two_mul fun A hA ↦ ?_).trans_eq
    (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top)
  rw [Measure.compProd_apply hA, Measure.compProd_apply hA]
  exact lintegral_le_add_etvDist fun _ ↦ prob_le_one

/-- **Following a measure by two Markov kernels at distance at most `ε` everywhere gives measures
at distance at most `ε`.** -/
lemma etvDist_compProd_le_right {ε : ℝ≥0∞} (h : ∀ x, etvDist (κ x) (η x) ≤ ε) :
    etvDist (μ ⊗ₘ κ) (μ ⊗ₘ η) ≤ ε := by
  refine (etvDist_le_two_mul fun A hA ↦ ?_).trans_eq
    (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top)
  rw [Measure.compProd_apply hA, Measure.compProd_apply hA]
  calc ∫⁻ x, κ x (Prod.mk x ⁻¹' A) ∂μ
      ≤ ∫⁻ x, (η x (Prod.mk x ⁻¹' A) + ε / 2) ∂μ := lintegral_mono fun x ↦
        (measure_le_add_etvDist (measurable_prodMk_left hA)).trans
          (add_le_add le_rfl (ENNReal.div_le_div_right (h x) 2))
    _ = ∫⁻ x, η x (Prod.mk x ⁻¹' A) ∂μ + ε / 2 := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

end CompProd

end MeasureTheory
