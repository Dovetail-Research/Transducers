import Transducers.Nat.Predictive.Residual

/-!
# Predictive equivalence

Two histories are *predictively equivalent* if they have the same residual. By the chain rule,
extending equivalent histories by the same steps keeps them equivalent, as long as the steps have
positive probability (`StepInterface.resid_append_eq`). Steps of probability zero are dropped:
`StepInterface.upd` extends a class of histories by some steps only if they have positive
probability.

Running these updates along a path of actions and observations, almost surely nothing is dropped:
the run from the class of `h` is the class of `h` extended by the history so far
(`StepInterface.ae_run_eq`). This is what makes the ε-transducer a transducer for the residuals.

## Main results

* `StepInterface.histSetoid`: predictive equivalence of histories.
* `StepInterface.resid_append_eq`: predictive equivalence is preserved by extensions of positive
  probability.
* `StepInterface.upd`, `StepInterface.run`: updating a class of histories by some steps, and along a
  path.
* `StepInterface.ae_run_eq`: for countable observations, almost surely the run from the class of `h`
  is the class of `h` extended by the history so far.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel

noncomputable section

variable {A O : Type} [MeasurableSpace A] [MeasurableSpace O]

namespace StepInterface

variable (I : StepInterface A O)

/-! ### Predictive equivalence -/

/-- **Predictive equivalence**: two histories are equivalent if they have the same residual. -/
def histSetoid : Setoid (FinHist A O) where
  r h h' := I.resid h = I.resid h'
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

/-- The residual of a class of histories. -/
def residQ (q : Quotient I.histSetoid) : Kernel (ℕ → A) (ℕ → O) :=
  Quotient.lift I.resid (fun _ _ h ↦ h) q

instance (q : Quotient I.histSetoid) : IsMarkovKernel (I.residQ q) := by
  induction q using Quotient.inductionOn
  exact inferInstanceAs (IsMarkovKernel (I.resid _))

lemma residQ_mk (h : FinHist A O) : I.residQ ⟦h⟧ = I.resid h :=
  rfl

/-- Classes of histories are determined by their residuals. -/
lemma residQ_injective {q q' : Quotient I.histSetoid} (hq : I.residQ q = I.residQ q') : q = q' := by
  induction q using Quotient.inductionOn
  induction q' using Quotient.inductionOn
  exact Quotient.sound hq

/-- Equivalent histories give the same probability to every extension. -/
lemma extProb_eq_of_resid_eq {h h' : FinHist A O} (hh : I.resid h = I.resid h') (u : FinHist A O) :
    I.extProb h u = I.extProb h' u := by
  obtain ⟨_ | m, b, w⟩ := u
  · rfl
  · have := congrArg (fun κ : Kernel (ℕ → A) (ℕ → O) ↦
      (κ (glue b fun _ ↦ b 0)).map (restrictFin (m + 1)) {w}) hh
    simp only [resid_glue_map_restrictFin] at this
    exact this

variable [MeasurableSingletonClass O]

/-- **Extending equivalent histories.** If `h` and `h'` have the same residual, and the steps `u`
have positive probability after `h`, then `h` and `h'` extended by `u` have the same residual: both
are the residual of `h` conditioned on `u`. -/
theorem resid_append_eq {h h' : FinHist A O} (hh : I.resid h = I.resid h') (u : FinHist A O)
    (hu : I.extProb h u ≠ 0) : I.resid (h.append u) = I.resid (h'.append u) := by
  have hu' : I.extProb h' u ≠ 0 := I.extProb_eq_of_resid_eq hh u ▸ hu
  refine DFunLike.coe_injective ?_
  rw [← I.condResid_resid h u hu, ← I.condResid_resid h' u hu', hh]

/-! ### Updating classes of histories -/

open Classical in
/-- **Updating a class of histories** by the steps `u`: extend it by `u` if `u` has positive
probability, and keep it otherwise. -/
def upd (q : Quotient I.histSetoid) (u : FinHist A O) : Quotient I.histSetoid :=
  Quotient.lift (fun h ↦ if I.extProb h u ≠ 0 then ⟦h.append u⟧ else ⟦h⟧)
    (fun h h' (hh : I.resid h = I.resid h') ↦ by
      simp only [I.extProb_eq_of_resid_eq hh u]
      split_ifs with hu
      · exact Quotient.sound (I.resid_append_eq hh u (by rwa [I.extProb_eq_of_resid_eq hh u]))
      · exact Quotient.sound hh) q

open Classical in
lemma upd_mk (h u : FinHist A O) :
    I.upd ⟦h⟧ u = if I.extProb h u ≠ 0 then ⟦h.append u⟧ else ⟦h⟧ :=
  rfl

/-- The run of classes of histories from `q`, along the actions `a` and the observations `o`: at
time `n`, the class after the first `n` steps. -/
def run (q : Quotient I.histSetoid) (a : ℕ → A) (o : ℕ → O) : ℕ → Quotient I.histSetoid
  | 0 => q
  | n + 1 => I.upd (run q a o n) (FinHist.single (a n) (o n))

/-! ### Almost surely, no step is dropped -/

/-- Almost surely, the history so far has positive probability. -/
lemma ae_extProb_pref_ne_zero [Countable O] (h : FinHist A O) (n : ℕ) (a : ℕ → A) :
    ∀ᵐ o ∂I.resid h a, I.extProb h (FinHist.pref n a o) ≠ 0 := by
  have h1 := ae_measure_singleton_ne_zero ((I.resid h a).map (restrictFin n))
  rw [I.resid_map_restrictFin] at h1
  exact ae_of_ae_map (measurable_restrictFin n).aemeasurable (by rwa [I.resid_map_restrictFin])

/-- Almost surely, every step has positive probability given the history before it. -/
lemma ae_extProb_single_ne_zero [Countable O] (h : FinHist A O) (a : ℕ → A) (n : ℕ) :
    ∀ᵐ o ∂I.resid h a,
      I.extProb (h.append (FinHist.pref n a o)) (FinHist.single (a n) (o n)) ≠ 0 := by
  have : Nonempty A := ⟨a 0⟩
  filter_upwards [I.ae_extProb_pref_ne_zero h (n + 1) a] with o ho
  rw [FinHist.pref_succ, extProb_append] at ho
  exact right_ne_zero_of_mul ho

/-- **The run follows the history.** For countable observations, almost surely, at every time `n`
the run from the class of `h` is the class of `h` extended by the first `n` steps. -/
theorem ae_run_eq [Countable O] (h : FinHist A O) (a : ℕ → A) :
    ∀ᵐ o ∂I.resid h a, ∀ n, I.run ⟦h⟧ a o n = ⟦h.append (FinHist.pref n a o)⟧ := by
  filter_upwards [ae_all_iff.2 (I.ae_extProb_single_ne_zero h a)] with o ho n
  induction n with
  | zero => rw [FinHist.pref, FinHist.append_eq_self]; rfl
  | succ n ih =>
    rw [run, ih, upd_mk, ite_eq_left_of_eq_true _ _ (eq_true (ho n)), FinHist.append_pref_succ]

end StepInterface
