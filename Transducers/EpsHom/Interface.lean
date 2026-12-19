import Transducers.EpsHom.Basic
import Transducers.Stationary.Predictive
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# ε-homomorphisms approximately preserve interfaces

Between stationary transducers, an ε-homomorphism up to the horizon `τ` bounds the distance up to
every multiple of `τ`: after `n` windows of length `τ` the errors have added up to at most `n ε`.
The reason is that both transducers restart after `τ` from their state at `τ`, so the bound on
the first window applies again to each later one. Discounting the windows geometrically then
gives a distance between the interfaces of the order of `ε` ([1] Theorem 1).

In discrete time, transducers run on `Set.Ioi (0 : ℕ)` and `τ = 1`: the distance
`Interface.discDist` is then [1] Eq. (10), and `Transducer.EpsHom.discDist_interface_le` is
[1] Theorem 1, stated from each initial state (there is no initial distribution). As
`etvDist` is twice the total variation distance of [1], so are `ε` and the distances here.

## Main results

* `Interface.tvDistIic`: the worst-case distance between two interfaces up to a time.
* `Interface.discDist`: the discounted distance between interfaces ([1] Eq. (10)).
* `Transducer.HomData.tvDistIic_add_le`: between stationary transducers, the distance up to
  `d₁ + d₂` is at most the worst distance up to `d₁` plus the worst distance up to `d₂`.
* `Transducer.EpsHom.tvDistIic_succNsmul_le`: up to `(n + 1) τ`, an ε-homomorphism up to `τ` is
  an `(n + 1) ε`-homomorphism.
* `Transducer.EpsHom.discDist_interface_le`: [1] Theorem 1.
-/

open MeasureTheory ProbabilityTheory Kernel

open scoped ENNReal

noncomputable section

/-- `∑ (n + 1) γ ^ (n + 1) = γ / (1 - γ) ^ 2` for `γ < 1`. -/
lemma ENNReal.tsum_succ_mul_pow_succ {γ : ℝ≥0∞} (hγ : γ < 1) :
    ∑' n : ℕ, ((n : ℝ≥0∞) + 1) * γ ^ (n + 1) = γ / (1 - γ) ^ 2 := by
  obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ ENNReal.ofReal r = γ :=
    ⟨γ.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hγ.ne_top⟩
  have hr1 : r < 1 := ENNReal.ofReal_lt_one.1 hγ
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) * r ^ n) 1).2
    (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) hr)
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero,
    Nat.cast_add, Nat.cast_one] at h
  have hterm : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) * ENNReal.ofReal r ^ (n + 1) =
      ENNReal.ofReal (((n : ℝ) + 1) * r ^ (n + 1)) := by
    intro n
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr0,
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  have hγ' : 1 - ENNReal.ofReal r = ENNReal.ofReal (1 - r) := by
    rw [ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) h.summable, h.tsum_eq, hγ',
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_div_of_pos (by nlinarith)]

/-! ### Distances between interfaces -/

section Distance

variable {T A O : Type} [LinearOrder T] [MeasurableSpace A] [MeasurableSpace O]

/-- The **worst-case distance between two interfaces up to the time `d`**: the largest total
variation distance between their laws of the observations up to `d`, over all action paths. -/
def Interface.tvDistIic (I J : Interface T A O) (d : T) : ℝ≥0∞ :=
  ⨆ a, etvDist ((I a).map (restrictIic d)) ((J a).map (restrictIic d))

variable [AddCommMonoid T] [IsOrderedCancelAddMonoid T]

/-- The positive time `(n + 1) τ`. -/
def succNsmul (n : ℕ) (τ : Set.Ioi (0 : T)) : Set.Ioi (0 : T) :=
  ⟨(n + 1) • (τ : T), nsmul_pos τ.2 n.succ_ne_zero⟩

/-- The **discounted distance between interfaces** ([1] Eq. (10), with `τ = 1` in discrete time):
the worst-case distances up to the times `τ, 2 τ, 3 τ, …`, weighted by `γ, γ ^ 2, γ ^ 3, …`. -/
def Interface.discDist (γ : ℝ≥0∞) (τ : Set.Ioi (0 : T))
    (I J : Interface (Set.Ioi (0 : T)) A O) : ℝ≥0∞ :=
  ∑' n : ℕ, γ ^ (n + 1) * I.tvDistIic J (succNsmul n τ)

end Distance

variable {T A O A' O' : Type} [AddCommMonoid T] [LinearOrder T] [IsOrderedCancelAddMonoid T]
  [MeasurableSpace A] [MeasurableSpace O] [MeasurableSpace A'] [MeasurableSpace O']

/-! ### Splitting the paths up to `d₁ + d₂` -/

section Append

variable [ExistsAddOfLE T]

/-- Glue a path up to `d₁` and a path up to `d₂`, re-indexed to start after `d₁`, into a path up
to `d₁ + d₂`. -/
def appendIic {β : Type} (d₁ d₂ : Set.Ioi (0 : T))
    (p : (Set.Iic d₁ → β) × (Set.Iic d₂ → β)) :
    Set.Iic (⟨d₁ + d₂, add_pos d₁.2 d₂.2⟩ : Set.Ioi (0 : T)) → β :=
  fun x ↦ if hx : x.1 ≤ d₁ then p.1 ⟨x.1, hx⟩ else
    p.2 ⟨subAfter d₁ ⟨x.1, lt_of_not_ge hx⟩, by
      have h := x.2
      rw [Set.mem_Iic, ← Subtype.coe_le_coe, ← add_subAfter d₁ ⟨x.1, lt_of_not_ge hx⟩] at h
      exact Subtype.coe_le_coe.1 (le_of_add_le_add_left h)⟩

@[fun_prop]
lemma measurable_appendIic {β : Type} [MeasurableSpace β] (d₁ d₂ : Set.Ioi (0 : T)) :
    Measurable (appendIic (β := β) d₁ d₂) := by
  refine Measurable.of_eval fun x ↦ ?_
  unfold appendIic
  by_cases hx : x.1 ≤ d₁
  · simp only [hx, dite_true]; fun_prop
  · simp only [hx, dite_false]; fun_prop

lemma appendIic_restrictIic {β : Type} (d₁ d₂ : Set.Ioi (0 : T)) (y : Set.Ioi (0 : T) → β) :
    appendIic d₁ d₂ (restrictIic d₁ y, restrictIic d₂ (shiftAfter d₁ y)) =
      restrictIic ⟨d₁ + d₂, add_pos d₁.2 d₂.2⟩ y := by
  funext x
  unfold appendIic
  split_ifs with hx
  · rfl
  · exact congrArg y (Subtype.ext (add_subAfter d₁ ⟨x.1, lt_of_not_ge hx⟩))

end Append

/-! ### Chaining the windows -/

namespace Transducer

variable {t : Transducer (Set.Ioi (0 : T)) A O} {t' : Transducer (Set.Ioi (0 : T)) A' O'}

/-- **The distance between stationary transducers is subadditive in the horizon.** If an
ε₁-bound holds up to `d₁` and an ε₂-bound up to `d₂`, from every state and on every action path,
then an `ε₁ + ε₂`-bound holds up to `d₁ + d₂`.

The proof compares both runs with a hybrid: run `t` up to `d₁`, then `t'` from the image of the
state of `t` at `d₁`. The first window costs at most `ε₁`, and given the first window, the rest
costs at most `ε₂`. -/
theorem HomData.tvDistIic_add_le [ExistsAddOfLE T] (ht : t.IsStationary) (ht' : t'.IsStationary)
    (h : t.HomData t') {d₁ d₂ : Set.Ioi (0 : T)} {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : ∀ s a, h.tvDistIic d₁ s a ≤ ε₁) (h₂ : ∀ s a, h.tvDistIic d₂ s a ≤ ε₂) (s : t.S)
    (a : Set.Ioi (0 : T) → A) :
    h.tvDistIic ⟨d₁ + d₂, add_pos d₁.2 d₂.2⟩ s a ≤ ε₁ + ε₂ := by
  -- Notation: pushing paths forward, and splitting them at `d₁`.
  let push : (Set.Ioi (0 : T) → t.S × O) → Set.Ioi (0 : T) → t'.S × O' :=
    fun y e ↦ Prod.map h.φ h.f (y e)
  let pushI : (Set.Iic d₁ → t.S × O) → Set.Iic d₁ → t'.S × O' :=
    fun z e ↦ Prod.map h.φ h.f (z e)
  let split : (Set.Ioi (0 : T) → t'.S × O') → (Set.Iic d₁ → t'.S × O') × (Set.Iic d₂ → t'.S × O') :=
    fun y ↦ (restrictIic d₁ y, restrictIic d₂ (shiftAfter d₁ y))
  have hpush : Measurable push := by fun_prop
  have hpushI : Measurable pushI := by fun_prop
  have hsplit : Measurable split := by fun_prop
  let a' : Set.Ioi (0 : T) → A' := fun e ↦ h.g (a e)
  -- The kernels after `d₁`.
  let κ := t.toKernel.comap
    (fun z : Set.Iic d₁ → t.S × O ↦ ((z ⟨d₁, Set.mem_Iic.2 le_rfl⟩).1, shiftAfter d₁ a))
    (by fun_prop)
  let κ' := (t'.toKernel.comap
    (fun z : Set.Iic d₁ → t'.S × O' ↦ ((z ⟨d₁, Set.mem_Iic.2 le_rfl⟩).1, shiftAfter d₁ a'))
    (by fun_prop)).map (restrictIic d₂)
  let μ := (t (s, a)).map (restrictIic d₁)
  have : IsMarkovKernel κ := by unfold κ; infer_instance
  have : IsMarkovKernel κ' := IsMarkovKernel.map _ (by fun_prop)
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  -- Both laws up to `d₁ + d₂` are glued from the laws after the split.
  have hglue : ∀ ν : Measure (Set.Ioi (0 : T) → t'.S × O'),
      ν.map (restrictIic ⟨d₁ + d₂, add_pos d₁.2 d₂.2⟩) = (ν.map split).map (appendIic d₁ d₂) :=
    fun ν ↦ by
      rw [Measure.map_map (by fun_prop) hsplit]
      congr 1
      funext y
      exact (appendIic_restrictIic d₁ d₂ y).symm
  -- The run of `t'`, split: its first window, followed by `t'` again.
  have hQ : (t' (h.φ s, a')).map split = (t' (h.φ s, a')).map (restrictIic d₁) ⊗ₘ κ' := by
    have key := Measure.map_compProd_eq ((t' (h.φ s, a')).map (restrictIic d₁))
      (t'.toKernel.comap (fun z : Set.Iic d₁ → t'.S × O' ↦
        ((z ⟨d₁, Set.mem_Iic.2 le_rfl⟩).1, shiftAfter d₁ a')) (by fun_prop))
      measurable_id (g := fun _ w ↦ restrictIic d₂ w) (by fun_prop) κ'
      fun z ↦ (Kernel.map_apply _ (by fun_prop) _).symm
    rw [Measure.map_id, ← ht' d₁ (h.φ s) a', Measure.map_map (by fun_prop) (by fun_prop)] at key
    exact key
  -- The run of `t`, pushed forward and split: its first window, followed by `t` again.
  have hP : ((t (s, a)).map push).map split =
      (μ ⊗ₘ κ.map (fun w ↦ restrictIic d₂ (push w))).map (fun p ↦ (pushI p.1, p.2)) := by
    have key := Measure.map_compProd_eq μ κ measurable_id
      (g := fun _ w ↦ restrictIic d₂ (push w)) (by fun_prop) (κ.map _)
      fun z ↦ (Kernel.map_apply _ (by fun_prop) _).symm
    rw [Measure.map_id, ← ht d₁ s a, Measure.map_map (by fun_prop) (by fun_prop)] at key
    rw [← key, Measure.map_map hsplit hpush, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  -- The hybrid: the first window of `t`, followed by `t'` from the image of its state.
  have hH : μ.map pushI ⊗ₘ κ' = (μ ⊗ₘ κ'.comap pushI hpushI).map (fun p ↦ (pushI p.1, p.2)) :=
    (Measure.map_compProd_eq μ (κ'.comap pushI hpushI) hpushI (g := fun _ w ↦ w) measurable_snd
      κ' fun z ↦ by rw [Kernel.comap_apply, Measure.map_id']).symm
  have hμ : μ.map pushI = ((t (s, a)).map push).map (restrictIic d₁) := by
    rw [Measure.map_map hpushI (by fun_prop), Measure.map_map (by fun_prop) hpush]
    rfl
  unfold HomData.tvDistIic
  rw [hglue, hglue]
  refine (etvDist_map_le (by fun_prop)).trans ?_
  rw [hQ, hP]
  refine (etvDist_triangle _ (μ.map pushI ⊗ₘ κ') _).trans (add_le_add ?_ ?_)
  · -- The first window.
    refine etvDist_compProd_le_left.trans ?_
    rw [hμ]
    exact h₁ s a
  · -- The rest, given the first window.
    have : IsMarkovKernel (κ.map fun w ↦ restrictIic d₂ (push w)) :=
      IsMarkovKernel.map _ (by fun_prop)
    rw [hH]
    refine (etvDist_map_le (by fun_prop)).trans (etvDist_compProd_le_right fun z ↦ ?_)
    rw [Kernel.comap_apply, Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop),
      Kernel.comap_apply, Kernel.comap_apply]
    have h₂' := h₂ (z ⟨d₁, Set.mem_Iic.2 le_rfl⟩).1 (shiftAfter d₁ a)
    rw [HomData.tvDistIic, Measure.map_map (by fun_prop) (by fun_prop)] at h₂'
    exact h₂'

variable {ε : ℝ≥0∞} {τ : Set.Ioi (0 : T)}

/-- **An ε-homomorphism up to `τ` between stationary transducers is an `(n + 1) ε`-homomorphism
up to `(n + 1) τ`.** -/
theorem EpsHom.tvDistIic_succNsmul_le [ExistsAddOfLE T] (ht : t.IsStationary)
    (ht' : t'.IsStationary) (h : t.EpsHom t' ε τ) (n : ℕ) (s : t.S) (a : Set.Ioi (0 : T) → A) :
    h.tvDistIic (succNsmul n τ) s a ≤ ((n : ℝ≥0∞) + 1) * ε := by
  induction n generalizing s a with
  | zero =>
    have h1 : succNsmul 0 τ = τ := Subtype.ext (by simp [succNsmul])
    rw [h1, Nat.cast_zero, zero_add, one_mul]
    exact h.tvDistIic_le s a
  | succ n ih =>
    have h1 : succNsmul (n + 1) τ = ⟨τ + succNsmul n τ, add_pos τ.2 (succNsmul n τ).2⟩ :=
      Subtype.ext (by simp only [succNsmul]; exact succ_nsmul' (τ : T) (n + 1))
    rw [h1]
    refine (h.tvDistIic_add_le ht ht' h.tvDistIic_le ih s a).trans_eq ?_
    push_cast
    ring

omit [AddCommMonoid T] [IsOrderedCancelAddMonoid T] in
/-- From each state, an ε-homomorphism bounds the distance between the interfaces up to every
time by the distance of the runs. -/
lemma HomData.etvDist_interface_le {t : Transducer T A O} {t' : Transducer T A' O'}
    (h : t.HomData t') (d : T) (s : t.S) (a : T → A) :
    etvDist ((t'.interface (h.φ s) fun e ↦ h.g (a e)).map (restrictIic d))
      (((t.interface s a).map fun o e ↦ h.f (o e)).map (restrictIic d)) ≤ h.tvDistIic d s a := by
  have hobs : ∀ {S β : Type} [MeasurableSpace S] [MeasurableSpace β],
      Measurable fun z : Set.Iic d → S × β ↦ fun e ↦ (z e).2 := by fun_prop
  rw [Transducer.interface_apply, Transducer.interface_apply,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine le_of_eq_of_le ?_ (etvDist_map_le (hobs (S := t'.S) (β := O')))
  rw [Measure.map_map hobs (by fun_prop), Measure.map_map hobs (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **ε-homomorphisms approximately preserve interfaces** ([1] Theorem 1). Let `t` and `t'` be
stationary, with an ε-homomorphism from `t` to `t'` up to `τ` that is the identity on actions and
observations. Then from every state `s`, the interfaces of `t` from `s` and of `t'` from `φ s` are
at discounted distance at most `γ ε / (1 - γ) ^ 2`. -/
theorem EpsHom.discDist_interface_le [ExistsAddOfLE T] {t t' : Transducer (Set.Ioi (0 : T)) A O}
    (ht : t.IsStationary) (ht' : t'.IsStationary) (h : t.EpsHom t' ε τ) (hf : h.f = id)
    (hg : h.g = id) (s : t.S) {γ : ℝ≥0∞} (hγ : γ < 1) :
    (t.interface s).discDist γ τ (t'.interface (h.φ s)) ≤ γ * ε / (1 - γ) ^ 2 := by
  have hn : ∀ n : ℕ, (t.interface s).tvDistIic (t'.interface (h.φ s)) (succNsmul n τ) ≤
      ((n : ℝ≥0∞) + 1) * ε := fun n ↦ iSup_le fun a ↦ by
    rw [etvDist_comm]
    refine le_trans ?_ ((h.etvDist_interface_le _ s a).trans
      (h.tvDistIic_succNsmul_le ht ht' n s a))
    rw [hf, hg]
    simp only [id_eq, Measure.map_id']
    rfl
  calc (t.interface s).discDist γ τ (t'.interface (h.φ s))
      ≤ ∑' n : ℕ, ((n : ℝ≥0∞) + 1) * γ ^ (n + 1) * ε :=
        Summable.tsum_le_tsum (fun n ↦ by
          rw [mul_comm ((n : ℝ≥0∞) + 1), mul_assoc]
          gcongr
          exact hn n) CompleteLattice.summable CompleteLattice.summable
    _ = γ * ε / (1 - γ) ^ 2 := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_succ_mul_pow_succ hγ, div_eq_mul_inv,
        div_eq_mul_inv]
      ring

end Transducer
