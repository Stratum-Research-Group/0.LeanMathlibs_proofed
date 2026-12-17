import Foliation.AllRanks.Local.Splitting.SplittingSubmodules

universe u

namespace Foliation.AllRanks.Local.Splitting

open Matrix

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

def EntriesNormLe {m n : Type} (A : Matrix m n Ω) (r : ℝ) : Prop := ∀ i j, ‖A i j‖ ≤ r

theorem entriesNormLe_mul {l m n : Type} [Fintype m] {A : Matrix l m Ω} {B : Matrix m n Ω} {r t : ℝ} (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hA : EntriesNormLe A r) (hB : EntriesNormLe B t) : EntriesNormLe (A * B) (r * t) := fun i j => by
  rw [Matrix.mul_apply]
  classical
  induction (Finset.univ : Finset m) using Finset.induction_on with
  | empty => simp; positivity
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ih)
    rw [norm_mul]; exact mul_le_mul (hA i x) (hB x j) (norm_nonneg _) hr

theorem entriesNormLe_add {m n : Type} {A B : Matrix m n Ω} {r : ℝ} (hA : EntriesNormLe A r) (hB : EntriesNormLe B r) : EntriesNormLe (A + B) r :=
  fun i j => le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (hA i j) (hB i j))

theorem entriesNormLe_neg {m n : Type} {A : Matrix m n Ω} {r : ℝ} (hA : EntriesNormLe A r) : EntriesNormLe (-A) r :=
  fun i j => by rw [Matrix.neg_apply, norm_neg]; exact hA i j

theorem entriesNormLe_sub {m n : Type} {A B : Matrix m n Ω} {r : ℝ} (hA : EntriesNormLe A r) (hB : EntriesNormLe B r) : EntriesNormLe (A - B) r := by
  rw [sub_eq_add_neg]; exact entriesNormLe_add hA (entriesNormLe_neg hB)

theorem entriesNormLe_mono {m n : Type} {A : Matrix m n Ω} {r t : ℝ} (hA : EntriesNormLe A r) (h : r ≤ t) : EntriesNormLe A t :=
  fun i j => le_trans (hA i j) h

theorem norm_natCast_le_one_ultra (n : ℕ) : ‖(n : Ω)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ih (by simp))

theorem entriesNormLe_natCast_smul_one {n : Type} [Fintype n] [DecidableEq n] (c : ℕ) : EntriesNormLe ((c : Ω) • (1 : Matrix n n Ω)) 1 :=
  fun i j => by
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [_root_.mul_one]; exact norm_natCast_le_one_ultra c
    · simp

section Newton
variable {n : Type} [Fintype n] [DecidableEq n]

theorem entriesNormLe_nsmul {m p : Type} {A : Matrix m p Ω} {r : ℝ} (hr : 0 ≤ r) (hA : EntriesNormLe A r) (c : ℕ) : EntriesNormLe (c • A) r :=
  fun i j => by
    rw [Matrix.smul_apply, nsmul_eq_mul, norm_mul]
    calc ‖(c : Ω)‖ * ‖A i j‖ ≤ 1 * r := mul_le_mul (norm_natCast_le_one_ultra c) (hA i j) (norm_nonneg _) zero_le_one
      _ = r := _root_.one_mul r

theorem entriesNormLe_one : EntriesNormLe (1 : Matrix n n Ω) 1 := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

def idempotentNewton (E : Matrix n n Ω) : ℕ → Matrix n n Ω
  | 0 => E
  | k + 1 => 3 • (idempotentNewton E k * idempotentNewton E k) - 2 • (idempotentNewton E k * idempotentNewton E k * idempotentNewton E k)

theorem idempotentNewton_succ (E : Matrix n n Ω) (k : ℕ) :
    idempotentNewton E (k + 1) = 3 • (idempotentNewton E k * idempotentNewton E k) - 2 • (idempotentNewton E k * idempotentNewton E k * idempotentNewton E k) := rfl

theorem newtonSeq_step_sq_sub_eq (x : Matrix n n Ω) :
    (3 • (x * x) - 2 • (x * x * x)) * (3 • (x * x) - 2 • (x * x * x)) - (3 • (x * x) - 2 • (x * x * x)) =
      (x * x - x) * (x * x - x) * (4 • (x * x - x) - 3 • (1 : Matrix n n Ω)) := by
  noncomm_ring

theorem newtonSeq_step_sub_eq (x : Matrix n n Ω) :
    (3 • (x * x) - 2 • (x * x * x)) - x = -((2 • x - 1) * (x * x - x)) := by
  noncomm_ring

theorem idempotentNewton_entriesNormLe_one (E : Matrix n n Ω) (hE : EntriesNormLe E 1) : ∀ k, EntriesNormLe (idempotentNewton E k) 1 := by
  intro k
  induction k with
  | zero => exact hE
  | succ k ih =>
    rw [idempotentNewton_succ]
    have h2 := entriesNormLe_mul zero_le_one zero_le_one ih ih
    rw [_root_.one_mul] at h2
    have h3 := entriesNormLe_mul zero_le_one zero_le_one h2 ih
    rw [_root_.one_mul] at h3
    exact entriesNormLe_sub (entriesNormLe_nsmul zero_le_one h2 3) (entriesNormLe_nsmul zero_le_one h3 2)

theorem idempotentNewton_defect_le (E : Matrix n n Ω) (hE : EntriesNormLe E 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hN : EntriesNormLe (E * E - E) r) : ∀ k, EntriesNormLe (idempotentNewton E k * idempotentNewton E k - idempotentNewton E k) (r ^ (2 ^ k)) := by
  intro k
  induction k with
  | zero => show EntriesNormLe (E * E - E) (r ^ 1); rw [pow_one]; exact hN
  | succ k ih =>
    rw [idempotentNewton_succ, newtonSeq_step_sq_sub_eq]
    have hρ0 : 0 ≤ r ^ (2 ^ k) := pow_nonneg hr0 _
    have hρ1 : r ^ (2 ^ k) ≤ 1 := pow_le_one₀ hr0 hr1
    have hI := idempotentNewton_entriesNormLe_one E hE k
    have h4 : EntriesNormLe (4 • (idempotentNewton E k * idempotentNewton E k - idempotentNewton E k) - 3 • (1 : Matrix n n Ω)) 1 :=
      entriesNormLe_sub (entriesNormLe_nsmul zero_le_one (entriesNormLe_mono ih hρ1) 4) (entriesNormLe_nsmul zero_le_one entriesNormLe_one 3)
    have h := entriesNormLe_mul (mul_nonneg hρ0 hρ0) zero_le_one (entriesNormLe_mul hρ0 hρ0 ih ih) h4
    have e : r ^ 2 ^ k * r ^ 2 ^ k * 1 = r ^ 2 ^ (k + 1) := by
      rw [_root_.mul_one, ← pow_add, pow_succ, mul_two]
    rw [e] at h
    exact h

theorem idempotentNewton_succ_sub_le (E : Matrix n n Ω) (hE : EntriesNormLe E 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hN : EntriesNormLe (E * E - E) r) : ∀ k, EntriesNormLe (idempotentNewton E (k + 1) - idempotentNewton E k) (r ^ (2 ^ k)) := by
  intro k
  rw [idempotentNewton_succ, newtonSeq_step_sub_eq]
  have hI := idempotentNewton_entriesNormLe_one E hE k
  have h2 : EntriesNormLe (2 • idempotentNewton E k - 1) 1 := entriesNormLe_sub (entriesNormLe_nsmul zero_le_one hI 2) entriesNormLe_one
  have h := entriesNormLe_mul zero_le_one (pow_nonneg hr0 _) h2 (idempotentNewton_defect_le E hE hr0 hr1 hN k)
  rw [_root_.one_mul] at h
  exact entriesNormLe_neg h

theorem idempotentNewton_commute (E A : Matrix n n Ω) (h : A * E = E * A) : ∀ k, A * idempotentNewton E k = idempotentNewton E k * A := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    have hc : Commute A (idempotentNewton E k) := ih
    rw [idempotentNewton_succ]
    have c2 : Commute A (idempotentNewton E k * idempotentNewton E k) := Commute.mul_right hc hc
    have c3 : Commute A (idempotentNewton E k * idempotentNewton E k * idempotentNewton E k) := Commute.mul_right c2 hc
    exact (Commute.sub_right (Commute.smul_right c2 (3 : ℕ)) (Commute.smul_right c3 (2 : ℕ))).eq

end Newton

section Limit
variable {n : Type} [Fintype n] [DecidableEq n]

open Filter Topology

theorem tendsto_matrix_mul_apply {X Y : ℕ → Matrix n n Ω} {L M : Matrix n n Ω}
    (hX : ∀ i j, Tendsto (fun k => X k i j) atTop (𝓝 (L i j)))
    (hY : ∀ i j, Tendsto (fun k => Y k i j) atTop (𝓝 (M i j))) (i j : n) :
    Tendsto (fun k => (X k * Y k) i j) atTop (𝓝 ((L * M) i j)) := by
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun l _ => (hX i l).mul (hY l j)

theorem exists_idempotent_lift [CompleteSpace Ω] (E : Matrix n n Ω) (hE : Statement.IsIntegralMatrix E) (hN : Statement.IsSmallMatrix (E * E - E)) :
    ∃ Pi : Matrix n n Ω, Statement.IsIntegralMatrix Pi ∧ Pi * Pi = Pi ∧ Statement.IsSmallMatrix (Pi - E) ∧
      ∀ A : Matrix n n Ω, A * E = E * A → A * Pi = Pi * A := by
  classical
  obtain ⟨r, hr0, hr1, hrN⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ EntriesNormLe (E * E - E) r := by
    by_cases hn : IsEmpty n
    · exact ⟨0, le_refl _, zero_lt_one, fun i => (hn.false i).elim⟩
    · rw [not_isEmpty_iff] at hn
      obtain ⟨⟨i₀, j₀⟩, hmax⟩ := Finite.exists_max (fun p : n × n => ‖(E * E - E) p.1 p.2‖)
      exact ⟨_, norm_nonneg _, hN i₀ j₀, fun i j => hmax (i, j)⟩
  have hE1 : EntriesNormLe E 1 := hE
  have hdiff := idempotentNewton_succ_sub_le E hE1 hr0 hr1.le hrN
  have hpow : ∀ k : ℕ, r ^ (2 ^ k) ≤ r ^ k := fun k =>
    pow_le_pow_of_le_one hr0 hr1.le (Nat.lt_two_pow_self).le
  have hcs : ∀ i j, CauchySeq (fun k => idempotentNewton E k i j) := fun i j => by
    refine cauchySeq_of_le_geometric r 1 hr1 fun k => ?_
    rw [dist_comm, dist_eq_norm, _root_.one_mul]
    have := hdiff k i j
    rw [Matrix.sub_apply] at this
    exact le_trans this (hpow k)
  choose Pi hPi using fun i j => cauchySeq_tendsto_of_complete (hcs i j)
  have hlim : ∀ i j, Tendsto (fun k => idempotentNewton E k i j) atTop (𝓝 ((Matrix.of Pi) i j)) := hPi
  refine ⟨Matrix.of Pi, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact le_of_tendsto' ((continuous_norm.tendsto _).comp (hlim i j)) fun k => idempotentNewton_entriesNormLe_one E hE1 k i j
  · ext i j
    have h1 : Tendsto (fun k => (idempotentNewton E k * idempotentNewton E k - idempotentNewton E k) i j) atTop
        (𝓝 ((Matrix.of Pi * Matrix.of Pi - Matrix.of Pi) i j)) := by
      simp only [Matrix.sub_apply]
      exact (tendsto_matrix_mul_apply hlim hlim i j).sub (hlim i j)
    have h2 : Tendsto (fun k => (idempotentNewton E k * idempotentNewton E k - idempotentNewton E k) i j) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => le_trans (idempotentNewton_defect_le E hE1 hr0 hr1.le hrN k i j) (hpow k)) ?_
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have := tendsto_nhds_unique h1 h2
    rw [Matrix.sub_apply, sub_eq_zero] at this
    exact this
  · have hb : ∀ k i j, ‖idempotentNewton E k i j - E i j‖ ≤ r := by
      intro k
      induction k with
      | zero => intro i j; simp [idempotentNewton]; exact hr0
      | succ k ih =>
        intro i j
        have e : idempotentNewton E (k + 1) i j - E i j = (idempotentNewton E (k + 1) - idempotentNewton E k) i j + (idempotentNewton E k i j - E i j) := by
          rw [Matrix.sub_apply]; ring
        rw [e]
        refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ (ih i j))
        exact le_trans (hdiff k i j) (pow_le_of_le_one hr0 hr1.le (pow_ne_zero _ two_ne_zero))
    intro i j
    have := le_of_tendsto' ((continuous_norm.tendsto _).comp ((hlim i j).sub tendsto_const_nhds))
      fun k => hb k i j
    exact lt_of_le_of_lt (by simpa using this) hr1
  · intro A hA
    ext i j
    have h1 := tendsto_matrix_mul_apply (fun i j => (tendsto_const_nhds : Tendsto (fun _ : ℕ => A i j) atTop _)) hlim i j
    have h2 := tendsto_matrix_mul_apply hlim (fun i j => (tendsto_const_nhds : Tendsto (fun _ : ℕ => A i j) atTop _)) i j
    simp only [idempotentNewton_commute E A hA] at h1
    exact tendsto_nhds_unique h1 h2

end Limit

end Foliation.AllRanks.Local.Splitting
