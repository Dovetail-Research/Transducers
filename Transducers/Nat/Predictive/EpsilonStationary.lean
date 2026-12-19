import Transducers.Nat.Predictive.EpsilonTransducer
import Transducers.Stationary.Basic
import Transducers.Reindex

/-!
# The ε-transducer is stationary

Stationary transducers run on the positive times `Set.Ioi 0`. Moving the ε-transducer there along
the order isomorphism `Nat.succOrderIso : n ↦ n + 1` from `ℕ`, it is stationary: after every time,
it continues as the ε-transducer restarted from the state reached
(`StepInterface.epsKernel_map_splitIicIoi`).

## Main results

* `Nat.succOrderIso`: the order isomorphism `n ↦ n + 1` from `ℕ` onto the positive naturals.
* `Transducer.isStationary_reindexIso_of_restart`: a transducer over `ℕ` that continues, after
  every time, as itself restarted from the state reached is stationary once moved to the positive
  times.
* `StepInterface.isStationary_epsTransducer`: the reindexed ε-transducer is stationary.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel

noncomputable section

/-- The order isomorphism `n ↦ n + 1` from `ℕ` onto the positive naturals. -/
def Nat.succOrderIso : ℕ ≃o Set.Ioi (0 : ℕ) where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun k := k - 1
  left_inv _ := rfl
  right_inv k := Subtype.ext (by
    have : 0 < (k : ℕ) := k.2
    show (k : ℕ) - 1 + 1 = k
    omega)
  map_rel_iff' := by simp

@[simp]
lemma Nat.coe_succOrderIso (n : ℕ) : (Nat.succOrderIso n : ℕ) = n + 1 :=
  rfl

lemma Nat.succOrderIso_symm_add_one (k : Set.Ioi (0 : ℕ)) : Nat.succOrderIso.symm k + 1 = k := by
  rw [← Nat.coe_succOrderIso, OrderIso.apply_symm_apply]

variable {A O : Type} [MeasurableSpace A] [MeasurableSpace O]

/-- A transducer over `ℕ` whose run, after every time `n`, continues as the transducer itself
restarted from the state at `n`, is stationary once moved to the positive times along `n ↦ n + 1`.
-/
theorem Transducer.isStationary_reindexIso_of_restart (t : Transducer ℕ A O)
    (ht : ∀ (n : ℕ) (s : t.S) (a : ℕ → A),
      (t (s, a)).map (splitIicIoi n) = (t (s, a)).map (restrictIic n) ⊗ₘ
        ((t.toKernel.comap (fun p ↦ (p.1, unshiftIoi n p.2)) (by fun_prop)).map
          (reindexIoi n)).comap (fun z ↦ ((z ⟨n, Set.mem_Iic.2 le_rfl⟩).1, restrictIoi n a))
            (by fun_prop)) :
    (t.reindexIso Nat.succOrderIso).IsStationary := by
  set e := Nat.succOrderIso with he
  have he1 : ∀ n, (e n : ℕ) = n + 1 := Nat.coe_succOrderIso
  have he2 : ∀ k, (e.symm k : ℕ) + 1 = k := Nat.succOrderIso_symm_add_one
  intro d s a
  set n : ℕ := e.symm d with hn
  have hd : (d : ℕ) = n + 1 := (he2 d).symm
  set a' : ℕ → A := pullPath e a
  have hK : ∀ z b, (t.reindexIso e) (z, b) = (t (z, pullPath e b)).map (pullPath e.symm) :=
    fun z b ↦ t.reindex_K_apply e.to_galoisConnection e.symm.strictMono z b
  -- Reading the past of `d` off the past of `n`, and the future of `d` off the future of `n`.
  have hΦ : Set.MapsTo e.symm (Set.Iic d) (Set.Iic n) := fun _ hj ↦ e.symm.monotone hj
  have hd0 : 0 < (d : ℕ) := d.2
  have hmem : ∀ k : Set.Ioi (0 : ℕ), (d : ℕ) + k ∈ Set.Ioi 0 := fun k ↦ Set.mem_Ioi.2 (by omega)
  have hlt : ∀ k : Set.Ioi (0 : ℕ), n < e.symm ⟨d + k, hmem k⟩ := fun k ↦
    e.symm.strictMono (Subtype.coe_lt_coe.1 (by
      have : 0 < (k : ℕ) := k.2
      show (d : ℕ) < d + k
      omega))
  let Ψ : (Set.Ioi n → t.S × O) → (Set.Ioi (0 : ℕ) → t.S × O) :=
    fun w k ↦ w ⟨e.symm ⟨d + k, hmem k⟩, hlt k⟩
  have hΨ : Measurable Ψ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  set F := ((t.toKernel.comap (fun p ↦ (p.1, unshiftIoi n p.2)) (by fun_prop)).map
    (reindexIoi n)).comap
      (fun z : Set.Iic n → t.S × O ↦ ((z ⟨n, Set.mem_Iic.2 le_rfl⟩).1, restrictIoi n a'))
      (by fun_prop)
  -- After `n`, the restarted transducer is the reindexed one, restarted.
  have hfut : ∀ x, (F x).map Ψ = (t.reindexIso e).toKernel.comap
      (fun z ↦ ((z ⟨d, Set.mem_Iic.2 le_rfl⟩).1, shiftAfter d a)) (by fun_prop) (hΦ.pull x) := by
    intro x
    have hc : unshiftIoi n (restrictIoi n a') = pullPath e (shiftAfter d a) := by
      funext i
      simp only [unshiftIoi, restrictIoi, pullPath, shiftAfter, a']
      congr 1
      apply Subtype.ext
      simp only [he1]
      omega
    have hP : Ψ ∘ reindexIoi n = pullPath e.symm := by
      funext w k
      simp only [Function.comp_apply, Ψ, reindexIoi, pullPath]
      congr 1
      have h1 := he2 ⟨d + k, hmem k⟩
      have h2 := he2 k
      simp only at h1
      omega
    rw [comap_apply, Kernel.map_apply _ (by fun_prop), comap_apply, comap_apply, hK, hc,
      Measure.map_map hΨ (by fun_prop), hP]
    rfl
  calc ((t.reindexIso e) (s, a)).map (fun y ↦ (restrictIic d y, shiftAfter d y))
      = ((t (s, a')).map (splitIicIoi n)).map (fun p ↦ (hΦ.pull p.1, Ψ p.2)) := by
        rw [hK, Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
    _ = ((t (s, a')).map (restrictIic n)).map hΦ.pull ⊗ₘ (t.reindexIso e).toKernel.comap
          (fun z ↦ ((z ⟨d, Set.mem_Iic.2 le_rfl⟩).1, shiftAfter d a)) (by fun_prop) := by
        rw [ht]
        exact Measure.map_compProd_eq _ F (by fun_prop) (g := fun _ w ↦ Ψ w)
          (hΨ.comp measurable_snd) _ hfut
    _ = _ := by
        rw [hK, Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
        rfl

namespace StepInterface

variable (I : StepInterface A O) [MeasurableSingletonClass O] [Countable A]
  [MeasurableSingletonClass A] [Countable O]

/-- **The ε-transducer is stationary**, once moved to the positive times along `n ↦ n + 1`. -/
theorem isStationary_epsTransducer :
    (I.epsTransducer.reindexIso
      Nat.succOrderIso).IsStationary := by
  refine I.epsTransducer.isStationary_reindexIso_of_restart fun n s a ↦ ?_
  have hsplit := I.epsKernel_map_splitIicIoi n s a
  have hpast : I.epsPast n (s, restrictIic n a) = (I.epsKernel (s, a)).map (restrictIic n) := by
    have := congrArg Measure.fst hsplit
    rw [Measure.fst_compProd, Measure.fst, Measure.map_map measurable_fst
      (splitIicIoi n).measurable] at this
    rw [← this]
    congr 1
  rw [hpast] at hsplit
  exact hsplit

end StepInterface
