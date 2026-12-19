import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total variation

Facts about Mathlib's total variation distance `etvDist` that Mathlib does not have yet. Note that
`etvDist` takes values in `[0, 2]` on probability measures: it is twice the total variation
distance of [1].

## Main results

* `MeasureTheory.tsub_le_etvDist`: the difference of total masses is at most the distance.
* `MeasureTheory.etvDist_map_le`: pushing forward does not increase the distance.
-/

open MeasureTheory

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

end MeasureTheory
