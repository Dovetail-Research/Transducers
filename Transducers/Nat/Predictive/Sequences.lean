import Transducers.Nat.Representation

/-!
# Cutting and gluing sequences

Bookkeeping for the predictive part of the library: a history is a finite sequence, its future
an infinite one, and we constantly cut a sequence `ℕ → β` into its first `j` entries and the rest,
or glue a finite sequence in front of an infinite one.

* `restrictFin j y` (from `Transducers.Nat.StepInterface`) and `shiftBy j y` are the two
  halves of `y`, and `splitFin j y` is the pair of them;
* `glue b c` follows the finite sequence `b`, then the sequence `c`; it is inverse to `splitFin`;
* `extendIic`, `unshiftIoi` and `reindexIoi` translate between `ℕ` and the intervals `Set.Iic d`,
  `Set.Ioi d` used by transducers.

We also record two facts about measures on sequences and on countable spaces.
-/

open MeasureTheory

variable {β : Type}

/-! ### Appending finite sequences -/

lemma fin_append_apply_of_lt {k j : ℕ} (w : Fin k → β) (v : Fin j → β) (i : Fin (k + j))
    (h : (i : ℕ) < k) : Fin.append w v i = w ⟨i, h⟩ := by
  conv_lhs => rw [show i = Fin.castAdd j ⟨i, h⟩ from Fin.ext rfl]
  exact Fin.append_left w v _

lemma fin_append_apply_of_le {k j : ℕ} (w : Fin k → β) (v : Fin j → β) (i : Fin (k + j))
    (h : k ≤ (i : ℕ)) : Fin.append w v i = v ⟨i - k, by have := i.isLt; omega⟩ := by
  conv_lhs => rw [show i = Fin.natAdd k ⟨i - k, by have := i.isLt; omega⟩ from
    Fin.ext (by simp only [Fin.natAdd_mk]; omega)]
  exact Fin.append_right w v _

lemma measurable_fin_append_right [MeasurableSpace β] {k j : ℕ} (w : Fin k → β) :
    Measurable (fun v : Fin j → β ↦ Fin.append w v) :=
  Measurable.of_eval fun i ↦ by
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact measurable_const
    | right i => simp only [Fin.append_right]; exact measurable_pi_apply i

lemma fin_append_inj {k j : ℕ} {w w' : Fin k → β} {v v' : Fin j → β} :
    Fin.append w v = Fin.append w' v' ↔ w = w' ∧ v = v' := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩, fun h ↦ by rw [h.1, h.2]⟩
  · simpa using congrFun h (Fin.castAdd j i)
  · simpa using congrFun h (Fin.natAdd k i)

lemma restrictFin_succ (x : ℕ → β) (n : ℕ) :
    restrictFin (n + 1) x = Fin.snoc (restrictFin n x) (x n) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [restrictFin]
  | cast i => simp [restrictFin]

/-! ### Cutting an infinite sequence -/

/-- Drop the first `j` entries of a sequence. -/
def shiftBy (j : ℕ) (y : ℕ → β) : ℕ → β := fun n ↦ y (j + n)

@[fun_prop]
lemma measurable_shiftBy [MeasurableSpace β] (j : ℕ) : Measurable (shiftBy (β := β) j) :=
  Measurable.of_eval fun n ↦ measurable_pi_apply (j + n)

/-- Cut a sequence into its first `j` entries and the rest. -/
def splitFin (j : ℕ) (y : ℕ → β) : (Fin j → β) × (ℕ → β) := (restrictFin j y, shiftBy j y)

@[fun_prop]
lemma measurable_splitFin [MeasurableSpace β] (j : ℕ) : Measurable (splitFin (β := β) j) :=
  (measurable_restrictFin j).prodMk (measurable_shiftBy j)

lemma restrictFin_add (j m : ℕ) (y : ℕ → β) :
    restrictFin (j + m) y = Fin.append (restrictFin j y) (restrictFin m (shiftBy j y)) := by
  funext i
  by_cases hi : (i : ℕ) < j
  · rw [fin_append_apply_of_lt _ _ _ hi]; rfl
  · rw [fin_append_apply_of_le _ _ _ (not_lt.1 hi)]
    simp only [restrictFin, shiftBy]
    congr 1
    omega

/-! ### Gluing a finite sequence in front of an infinite one -/

/-- Follow the entries of `b` up to time `k`, then the entries of `c`. -/
def glue {k : ℕ} (b : Fin k → β) (c : ℕ → β) : ℕ → β :=
  fun i ↦ if h : i < k then b ⟨i, h⟩ else c (i - k)

@[fun_prop]
lemma measurable_glue [MeasurableSpace β] {k : ℕ} (b : Fin k → β) : Measurable (glue b) :=
  Measurable.of_eval fun i ↦ by
    unfold glue
    split_ifs
    · exact measurable_const
    · exact measurable_pi_apply _

lemma glue_of_lt {j : ℕ} (v : Fin j → β) (r r' : ℕ → β) {i : ℕ} (hi : i < j) :
    glue v r i = glue v r' i := by
  simp [glue, hi]

lemma glue_elim0 (c : ℕ → β) : glue (Fin.elim0 : Fin 0 → β) c = c :=
  funext fun i ↦ by simp [glue]

lemma glue_append {k j : ℕ} (b : Fin k → β) (b' : Fin j → β) (c : ℕ → β) :
    glue (Fin.append b b') c = glue b (glue b' c) := by
  funext i
  simp only [glue]
  split_ifs
  all_goals first
    | omega
    | (rw [fin_append_apply_of_lt _ _ _ (by simp; omega)])
    | (rw [fin_append_apply_of_le _ _ _ (by simp; omega)])
    | (congr 1; omega)

lemma restrictFin_glue {k : ℕ} (b : Fin k → β) (c : ℕ → β) : restrictFin k (glue b c) = b :=
  funext fun i ↦ by simp [restrictFin, glue]

lemma shiftBy_glue {j : ℕ} (v : Fin j → β) (r : ℕ → β) : shiftBy j (glue v r) = r :=
  funext fun n ↦ by simp [shiftBy, glue]

/-- Gluing undoes cutting. -/
lemma glue_restrictFin_shiftBy (j : ℕ) (o : ℕ → β) : glue (restrictFin j o) (shiftBy j o) = o := by
  funext i
  simp only [glue, restrictFin, shiftBy]
  split_ifs
  · rfl
  · congr 1
    omega

/-- Repeating the first entry is gluing a constant sequence. -/
lemma extendFin_eq_glue (n : ℕ) (v : Fin (n + 1) → β) : extendFin n v = glue v fun _ ↦ v 0 :=
  rfl

lemma glue_eq_extendFin_of_lt {n : ℕ} (v : Fin (n + 1) → β) (r : ℕ → β) {i : ℕ} (hi : i < n + 1) :
    glue v r i = extendFin n v i := by
  rw [extendFin_eq_glue]
  exact glue_of_lt v r _ hi

/-! ### Intervals of `ℕ` -/

/-- Extend a sequence on `Set.Iic d` to `ℕ` by repeating its last entry. -/
def extendIic (d : ℕ) (b : Set.Iic d → β) : ℕ → β :=
  fun i ↦ if h : i ≤ d then b ⟨i, Set.mem_Iic.2 h⟩ else b ⟨d, Set.mem_Iic.2 le_rfl⟩

@[fun_prop]
lemma measurable_extendIic [MeasurableSpace β] (d : ℕ) : Measurable (extendIic (β := β) d) :=
  Measurable.of_eval fun i ↦ by
    unfold extendIic
    split_ifs <;> exact measurable_pi_apply _

lemma extendIic_restrictIic (d : ℕ) (x : ℕ → β) {i : ℕ} (hi : i ≤ d) :
    extendIic d (restrictIic d x) i = x i := by
  simp [extendIic, restrictIic, hi]

/-- Re-index a sequence on `Set.Ioi d` to start at `0`. -/
def unshiftIoi (d : ℕ) (c : Set.Ioi d → β) : ℕ → β :=
  fun m ↦ c ⟨d + 1 + m, Set.mem_Ioi.2 (by omega)⟩

@[fun_prop]
lemma measurable_unshiftIoi [MeasurableSpace β] (d : ℕ) : Measurable (unshiftIoi (β := β) d) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- Re-index a sequence starting at `0` to start after `d`. -/
def reindexIoi (d : ℕ) (y : ℕ → β) : Set.Ioi d → β := fun e ↦ y (e - (d + 1))

@[fun_prop]
lemma measurable_reindexIoi [MeasurableSpace β] (d : ℕ) : Measurable (reindexIoi (β := β) d) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-! ### Measures on sequences and on countable spaces -/

/-- A finite measure on sequences is determined by the laws of its first `n` entries. -/
lemma measure_eq_of_map_restrictFin [MeasurableSpace β] {μ ν : Measure (ℕ → β)}
    [IsFiniteMeasure μ] (h : ∀ n, μ.map (restrictFin n) = ν.map (restrictFin n)) : μ = ν := by
  refine IsProjectiveLimit.unique (P := fun I ↦ μ.map I.restrict) (fun _ ↦ rfl) (fun I ↦ ?_)
  have hI : ∀ i ∈ I, i < I.sup id + 1 := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let g : (Fin (I.sup id + 1) → β) → (I → β) := fun x i ↦ x ⟨i, hI i i.2⟩
  have hg : Measurable g := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hr : (I.restrict : (ℕ → β) → (I → β)) = g ∘ restrictFin (I.sup id + 1) := rfl
  simp only [hr]
  rw [← Measure.map_map hg (measurable_restrictFin _), ← Measure.map_map hg
    (measurable_restrictFin _), h]

/-- Almost every point of a countable space has positive mass. -/
lemma ae_measure_singleton_ne_zero {α : Type} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) : ∀ᵐ x ∂μ, μ {x} ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have : {x | μ {x} = 0} = ⋃ x ∈ {x | μ {x} = 0}, {x} := (Set.biUnion_of_singleton _).symm
  rw [this, measure_biUnion_null_iff (Set.to_countable _)]
  exact fun x hx ↦ hx
