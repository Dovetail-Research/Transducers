import Transducers.Linear.Contractive
import Transducers.Nat.Representation

/-!
# Linear transducers implementing interfaces

The *formal series* of an interface `I` over `ℕ` ([1] Section 2.2) gives, at every word
`w = (a₁, o₁) ⋯ (aₙ, oₙ)`, the probability `F_I(w) = Pr_I(o₁ ⋯ oₙ | a₁ ⋯ aₙ)` of observing
`o₁, …, oₙ` at the times `0, …, n - 1` given the actions `a₁, …, aₙ` at those times. Since `I` is
anticipation-free, the actions after time `n - 1` do not matter (`Interface.series_congr`); the
definition fills them in with `default`.

A linear transducer *implements* `I` if it generates the formal series of `I` ([1] Definition 3).
The Hankel transducer of `F_I` implements `I`, and every linear transducer implementing `I` and
spanned by its reachable vectors reduces to it ([1] Lemma 1). The formal series is a
probability, so the Hankel transducer is contractive for the prediction norm.

## Main results

* `Interface.series`: the formal series `F_I` of an interface.
* `LinearTransducer.Implements`: linear transducers implementing an interface.
* `LinearTransducer.hankel_implements`: the Hankel transducer of `F_I` implements `I`.
* `LinearTransducer.Implements.isReduction_hankel`: [1] Lemma 1 for interfaces.
* `Interface.hankel_isContractive`: the Hankel transducer of `F_I` is contractive for the
  prediction norm.
-/

open MeasureTheory ProbabilityTheory

variable {A O : Type} [MeasurableSpace A] [MeasurableSpace O]

/-- The actions of a word, at the times `0, …, n - 1`, followed by `default`. -/
def wordActions [Inhabited A] (w : List (A × O)) : ℕ → A :=
  fun i ↦ (w.map Prod.fst).getD i default

/-- The observations of a word, at the times `0, …, n - 1`. -/
def wordObs (w : List (A × O)) : Fin w.length → O :=
  fun i ↦ (w.get i).2

namespace Interface

/-- The **formal series of an interface** `I` ([1] Section 2.2): at the word
`w = (a₁, o₁) ⋯ (aₙ, oₙ)`, the probability `Pr_I(o₁ ⋯ oₙ | a₁ ⋯ aₙ)` of the observations of `w` at
the times `0, …, n - 1`, given the actions of `w` at those times. -/
noncomputable def series [Inhabited A] (I : Interface ℕ A O) (w : List (A × O)) : ℝ :=
  (I (wordActions w) (restrictFin w.length ⁻¹' {wordObs w})).toReal

/-- The formal series of `I` does not depend on the actions after the word. -/
lemma series_congr [Inhabited A] [MeasurableSingletonClass O] (I : Interface ℕ A O)
    (w : List (A × O)) {a : ℕ → A} (ha : ∀ i (hi : i < w.length), a i = (w.get ⟨i, hi⟩).1) :
    I.series w = (I a (restrictFin w.length ⁻¹' {wordObs w})).toReal := by
  have hS : MeasurableSet ({wordObs w} : Set (Fin w.length → O)) := measurableSet_singleton _
  rw [series, ← Measure.map_apply (measurable_restrictFin _) hS,
    ← Measure.map_apply (measurable_restrictFin _) hS,
    I.anticipationFree.map_restrictFin_eq fun i hi ↦ ?_]
  simp [ha i hi, wordActions, hi]

/-- The formal series of an interface is `1` at the empty word. -/
@[simp] lemma series_nil [Inhabited A] (I : Interface ℕ A O) : I.series [] = 1 := by
  rw [series, show restrictFin (List.length ([] : List (A × O))) ⁻¹' {wordObs []} = Set.univ from
    Set.eq_univ_of_forall fun _ ↦ funext fun i ↦ i.elim0, measure_univ, ENNReal.toReal_one]

/-- The formal series of an interface is a probability. -/
lemma series_nonneg [Inhabited A] (I : Interface ℕ A O) (w : List (A × O)) : 0 ≤ I.series w :=
  ENNReal.toReal_nonneg

/-- The formal series of an interface is a probability. -/
lemma series_le_one [Inhabited A] (I : Interface ℕ A O) (w : List (A × O)) : I.series w ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma abs_series_le_one [Inhabited A] (I : Interface ℕ A O) (w : List (A × O)) :
    |I.series w| ≤ 1 :=
  abs_le.2 ⟨by linarith [I.series_nonneg w], I.series_le_one w⟩

/-- **The Hankel transducer of `F_I` is contractive for the prediction norm.** -/
theorem hankel_isContractive [Inhabited A] (I : Interface ℕ A O) :
    (LinearTransducer.hankel I.series).IsContractive (predNorm I.series) :=
  LinearTransducer.hankel_isContractive I.abs_series_le_one

end Interface

namespace LinearTransducer

variable [Inhabited A]

/-- A linear transducer **implements** an interface `I` ([1] Definition 3) if it generates the
formal series of `I`. -/
def Implements (G : LinearTransducer A O) (I : Interface ℕ A O) : Prop :=
  G.series = I.series

/-- **The Hankel transducer of `F_I` implements `I`.** -/
theorem hankel_implements (I : Interface ℕ A O) : (hankel I.series).Implements I :=
  series_hankel I.series

/-- A linear reduction of a linear transducer implementing `I` implements `I`. -/
lemma Implements.of_isReduction {G G' : LinearTransducer A O} {I : Interface ℕ A O}
    (hG : G.Implements I) (h : G.IsReduction G') : G'.Implements I :=
  h.series_eq.trans hG

/-- **Every linear transducer implementing `I` reduces to the Hankel transducer of `F_I`**
([1] Lemma 1), if it is spanned by its reachable vectors. -/
theorem Implements.isReduction_hankel {G : LinearTransducer A O} {I : Interface ℕ A O}
    (hG : G.Implements I) (hr : G.reachable = ⊤) : G.IsReduction (hankel I.series) :=
  hG ▸ G.isReduction_hankel hr

/-- **The Hankel transducer of `F_I` is a minimal linear transducer implementing `I`.** -/
theorem Implements.hankelRank_le {G : LinearTransducer A O} {I : Interface ℕ A O}
    (hG : G.Implements I) : hankelRank I.series ≤ Module.rank ℝ G.V :=
  hG ▸ G.hankelRank_le

end LinearTransducer
