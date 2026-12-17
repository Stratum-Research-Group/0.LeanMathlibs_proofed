import Foliation.AllRanks.Local.LieAndTame.SylvesterOperatorAndDeterminant
import Foliation.AllRanks.Local.SplittingOperator.MaxNormRiccati

universe u

namespace Foliation.AllRanks.Local.SplittingOperator

open Polynomial Foliation.AllRanks.Local.Statement Foliation.AllRanks.Local.SplittingOperator

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def unitBallSubring (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] : Subring Ω where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem charpoly_coeff_norm_le_one_of_isIntegralMatrix {A : Matrix m m Ω} (hA : IsIntegralMatrix A) (i : ℕ) : ‖A.charpoly.coeff i‖ ≤ 1 := by
  let A' : Matrix m m (Foliation.AllRanks.Local.SplittingOperator.unitBallSubring Ω) := fun a b => ⟨A a b, hA a b⟩
  have hAA : A = A'.map (Foliation.AllRanks.Local.SplittingOperator.unitBallSubring Ω).subtype := by ext a b; rfl
  rw [hAA, Matrix.charpoly_map, Polynomial.coeff_map]
  exact (A'.charpoly.coeff i).2

theorem entrywiseNormLE_one_one : EntrywiseNormLE (1 : Matrix m m Ω) 1 := fun i j => by
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

theorem entrywiseNormLE_pow_one {A : Matrix m m Ω} (h : EntrywiseNormLE A 1) (k : ℕ) : EntrywiseNormLE (A ^ k) 1 := by
  induction k with
  | zero => simpa using (Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_one_one (Ω := Ω) (m := m))
  | succ k ih => rw [pow_succ]; simpa using ih.mul h zero_le_one zero_le_one

theorem entrywiseNormLE_finset_sum {ι : Type*} {p q : Type} (s : Finset ι) (f : ι → Matrix p q Ω) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, EntrywiseNormLE (f i) r) : EntrywiseNormLE (∑ i ∈ s, f i) r := fun a b => by
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun i hi => h i hi a b

theorem entrywiseNormLE_aeval {A : Matrix m m Ω} (hA : EntrywiseNormLE A 1) {p : Polynomial Ω} {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ i, ‖p.coeff i‖ ≤ r) : EntrywiseNormLE (aeval A p) r := by
  rw [aeval_eq_sum_range]
  refine Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_finset_sum _ _ hr fun i _ => ?_
  have := (Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_pow_one hA i).smul (p.coeff i)
  simpa using this.mono (by simpa using hp i)

theorem exists_coeff_norm_le_lt_one (p : Polynomial Ω) (h : ∀ i, ‖p.coeff i‖ < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i, ‖p.coeff i‖ ≤ r := by
  refine ⟨(((Finset.range (p.natDegree + 1)).sup fun i => ‖p.coeff i‖₊ : NNReal) : ℝ), NNReal.coe_nonneg _, ?_, ?_⟩
  · have : ((Finset.range (p.natDegree + 1)).sup fun i => ‖p.coeff i‖₊) < 1 := by
      rw [Finset.sup_lt_iff (by simp)]
      intro i _
      have := h i
      exact_mod_cast this
    exact_mod_cast this
  · intro i
    by_cases hi : i ≤ p.natDegree
    · have : ‖p.coeff i‖₊ ≤ (Finset.range (p.natDegree + 1)).sup fun i => ‖p.coeff i‖₊ :=
        Finset.le_sup (f := fun i => ‖p.coeff i‖₊) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      exact_mod_cast this
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), norm_zero]; exact NNReal.coe_nonneg _

theorem exists_entrywiseNormLE_lt_one_of_isSmallMatrix {p q : Type} [Fintype p] [Fintype q] {C : Matrix p q Ω} (h : IsSmallMatrix C) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ EntrywiseNormLE C r := ⟨maxNorm C, maxNorm_nonneg C, maxNorm_lt_one_of_isSmallMatrix h, entrywiseNormLE_maxNorm C⟩

theorem entrywiseNormLE_mul_pow_sub_pow_mul {A₁ : Matrix m m Ω} {A₂ : Matrix n n Ω} {C : Matrix n m Ω} (h1 : EntrywiseNormLE A₁ 1)
    (h2 : EntrywiseNormLE A₂ 1) (_hC : EntrywiseNormLE C 1) {r : ℝ} (hr : 0 ≤ r) (hE : EntrywiseNormLE (C * A₁ - A₂ * C) r) (k : ℕ) :
    EntrywiseNormLE (C * A₁ ^ k - A₂ ^ k * C) r := by
  induction k with
  | zero => simpa using EntrywiseNormLE.zero (m := n) (n := m) r hr
  | succ k ih =>
    have hid : C * A₁ ^ (k + 1) - A₂ ^ (k + 1) * C =
        (C * A₁ ^ k - A₂ ^ k * C) * A₁ + A₂ ^ k * (C * A₁ - A₂ * C) := by
      simp only [pow_succ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [hid]
    have := (ih.mul h1 hr zero_le_one).add ((Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_pow_one h2 k).mul hE zero_le_one hr)
    simpa using this

theorem entrywiseNormLE_mul_aeval_sub_aeval_mul {A₁ : Matrix m m Ω} {A₂ : Matrix n n Ω} {C : Matrix n m Ω} (h1 : EntrywiseNormLE A₁ 1)
    (h2 : EntrywiseNormLE A₂ 1) (hC : EntrywiseNormLE C 1) {r : ℝ} (hr : 0 ≤ r) (hE : EntrywiseNormLE (C * A₁ - A₂ * C) r) (p : Polynomial Ω)
    (hp : ∀ i, ‖p.coeff i‖ ≤ 1) : EntrywiseNormLE (C * aeval A₁ p - aeval A₂ p * C) r := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
  refine Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_finset_sum _ _ hr fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  have := (Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_mul_pow_sub_pow_mul h1 h2 hC hr hE i).smul (p.coeff i)
  exact this.mono (mul_le_of_le_one_left hr (hp i))

theorem residualSylvesterInjective_of_bezout {A₁ : Matrix m m Ω} {A₂ : Matrix n n Ω} (h1 : IsIntegralMatrix A₁) (h2 : IsIntegralMatrix A₂)
    (p q U V : Polynomial Ω) (hq : ∀ i, ‖q.coeff i‖ ≤ 1) (hU : ∀ i, ‖U.coeff i‖ ≤ 1) (hV : ∀ i, ‖V.coeff i‖ ≤ 1)
    (hpA : IsSmallMatrix (aeval A₁ p)) (hqA : IsSmallMatrix (aeval A₂ q))
    (hR : ∀ i, ‖(U * p + V * q - 1).coeff i‖ < 1) : ResidualSylvesterInjective A₁ A₂ := by
  intro C hC hE
  obtain ⟨rE, hrE0, hrE1, hrE⟩ := Foliation.AllRanks.Local.SplittingOperator.exists_entrywiseNormLE_lt_one_of_isSmallMatrix hE
  obtain ⟨rp, hrp0, hrp1, hrp⟩ := Foliation.AllRanks.Local.SplittingOperator.exists_entrywiseNormLE_lt_one_of_isSmallMatrix hpA
  obtain ⟨rq, hrq0, hrq1, hrq⟩ := Foliation.AllRanks.Local.SplittingOperator.exists_entrywiseNormLE_lt_one_of_isSmallMatrix hqA
  obtain ⟨rR, hrR0, hrR1, hrR⟩ := Foliation.AllRanks.Local.SplittingOperator.exists_coeff_norm_le_lt_one _ hR
  have hA1 : EntrywiseNormLE A₁ 1 := h1
  have hA2 : EntrywiseNormLE A₂ 1 := h2
  have hC1 : EntrywiseNormLE C 1 := hC

  have hX := Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_mul_aeval_sub_aeval_mul hA1 hA2 hC1 hrE0 hrE q hq
  have hCq : EntrywiseNormLE (C * aeval A₁ q) (max rE (1 * rq)) := by
    have := hX.add ((hrq.mul hC1 hrq0 zero_le_one))
    simpa using this

  have hid : C = C * aeval A₁ U * aeval A₁ p + C * aeval A₁ q * aeval A₁ V - C * aeval A₁ (U * p + V * q - 1) := by
    have hc : aeval A₁ V * aeval A₁ q = aeval A₁ q * aeval A₁ V := by
      rw [← _root_.map_mul, ← _root_.map_mul, mul_comm]
    rw [_root_.map_sub, _root_.map_add, _root_.map_mul, _root_.map_mul, _root_.map_one, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, hc]
    simp only [Matrix.mul_assoc]
    abel
  have hUA := Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_aeval hA1 zero_le_one hU
  have hVA := Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_aeval hA1 zero_le_one hV
  have hRA := Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_aeval hA1 hrR0 hrR
  have t1 := ((hC1.mul hUA zero_le_one zero_le_one).mul hrp (by norm_num) hrp0)
  have t2 := hCq.mul hVA (le_max_of_le_left hrE0) zero_le_one
  have t3 := hC1.mul hRA zero_le_one hrR0
  have hall := (t1.add t2).sub t3
  rw [← hid] at hall
  refine isSmallMatrix_of_entrywiseNormLE hall ?_
  simp only [one_mul, mul_one]
  exact max_lt (max_lt hrp1 (max_lt hrE1 hrq1)) hrR1

theorem residualSylvesterInjective_of_charpoly_bezout {A₁ : Matrix m m Ω} {A₂ : Matrix n n Ω} (h1 : IsIntegralMatrix A₁) (h2 : IsIntegralMatrix A₂)
    (U V : Polynomial Ω) (hU : ∀ i, ‖U.coeff i‖ ≤ 1) (hV : ∀ i, ‖V.coeff i‖ ≤ 1)
    (hR : ∀ i, ‖(U * A₁.charpoly + V * A₂.charpoly - 1).coeff i‖ < 1) : ResidualSylvesterInjective A₁ A₂ :=
  Foliation.AllRanks.Local.SplittingOperator.residualSylvesterInjective_of_bezout h1 h2 A₁.charpoly A₂.charpoly U V (Foliation.AllRanks.Local.SplittingOperator.charpoly_coeff_norm_le_one_of_isIntegralMatrix h2) hU hV
    (by rw [Matrix.aeval_self_charpoly]; intro i j; simp)
    (by rw [Matrix.aeval_self_charpoly]; intro i j; simp) hR

theorem entrywiseNormLE_sub_smul_one {A : Matrix m m Ω} (hA : EntrywiseNormLE A 1) {l : Ω} (hl : ‖l‖ ≤ 1) : EntrywiseNormLE (A - l • 1) 1 := by
  have := hA.sub ((Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_one_one (Ω := Ω) (m := m)).smul l)
  simpa using this.mono (by simp [hl])

theorem matrix_pow_mul_pow_eq_one {p : Type} [Fintype p] [DecidableEq p] {T N : Matrix p p Ω} (h : T * N = 1) (k : ℕ) :
    T ^ k * N ^ k = 1 := by
  have hc : Commute T N := by
    show T * N = N * T
    rw [h, mul_eq_one_comm.1 h]
  rw [← hc.mul_pow, h, one_pow]

theorem residualSylvesterInjective_of_isSmallMatrix_pow_sub_smul_left {A₁ : Matrix m m Ω} {A₂ : Matrix n n Ω} (h1 : IsIntegralMatrix A₁) (h2 : IsIntegralMatrix A₂) (l : Ω)
    (hl : ‖l‖ ≤ 1) (k : ℕ) (hN : IsSmallMatrix ((A₁ - l • 1) ^ k)) (T : Matrix n n Ω) (hT : IsIntegralMatrix T)
    (hTN : T * (A₂ - l • 1) = 1) : ResidualSylvesterInjective A₁ A₂ := by
  intro C hC hE
  obtain ⟨rE, hrE0, hrE1, hrE⟩ := Foliation.AllRanks.Local.SplittingOperator.exists_entrywiseNormLE_lt_one_of_isSmallMatrix hE
  obtain ⟨rN, hrN0, hrN1, hrN⟩ := Foliation.AllRanks.Local.SplittingOperator.exists_entrywiseNormLE_lt_one_of_isSmallMatrix hN
  have hC1 : EntrywiseNormLE C 1 := hC
  have hN1 := Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_sub_smul_one (h1 : EntrywiseNormLE A₁ 1) hl
  have hN2 := Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_sub_smul_one (h2 : EntrywiseNormLE A₂ 1) hl
  have hEq : C * (A₁ - l • 1) - (A₂ - l • 1) * C = C * A₁ - A₂ * C := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hX := Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_mul_pow_sub_pow_mul hN1 hN2 hC1 hrE0 (hEq ▸ hrE) k
  have hid : C = T ^ k * (C * (A₁ - l • 1) ^ k - (C * (A₁ - l • 1) ^ k - (A₂ - l • 1) ^ k * C)) := by
    rw [sub_sub_cancel, ← Matrix.mul_assoc, Foliation.AllRanks.Local.SplittingOperator.matrix_pow_mul_pow_eq_one hTN, Matrix.one_mul]
  have hall := (Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_pow_one (hT : EntrywiseNormLE T 1) k).mul ((hC1.mul hrN zero_le_one hrN0).sub hX) zero_le_one
    (le_max_of_le_right hrE0)
  rw [← hid] at hall
  refine isSmallMatrix_of_entrywiseNormLE hall ?_
  simp only [one_mul]
  exact max_lt hrN1 hrE1

theorem residualSylvesterInjective_of_isSmallMatrix_pow_sub_smul_right {A₁ : Matrix m m Ω} {A₂ : Matrix n n Ω} (h1 : IsIntegralMatrix A₁) (h2 : IsIntegralMatrix A₂) (l : Ω)
    (hl : ‖l‖ ≤ 1) (k : ℕ) (hN : IsSmallMatrix ((A₂ - l • 1) ^ k)) (T : Matrix m m Ω) (hT : IsIntegralMatrix T)
    (hTN : (A₁ - l • 1) * T = 1) : ResidualSylvesterInjective A₁ A₂ := by
  intro C hC hE
  obtain ⟨rE, hrE0, hrE1, hrE⟩ := Foliation.AllRanks.Local.SplittingOperator.exists_entrywiseNormLE_lt_one_of_isSmallMatrix hE
  obtain ⟨rN, hrN0, hrN1, hrN⟩ := Foliation.AllRanks.Local.SplittingOperator.exists_entrywiseNormLE_lt_one_of_isSmallMatrix hN
  have hC1 : EntrywiseNormLE C 1 := hC
  have hN1 := Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_sub_smul_one (h1 : EntrywiseNormLE A₁ 1) hl
  have hN2 := Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_sub_smul_one (h2 : EntrywiseNormLE A₂ 1) hl
  have hEq : C * (A₁ - l • 1) - (A₂ - l • 1) * C = C * A₁ - A₂ * C := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hX := Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_mul_pow_sub_pow_mul hN1 hN2 hC1 hrE0 (hEq ▸ hrE) k
  have hid : C = ((C * (A₁ - l • 1) ^ k - (A₂ - l • 1) ^ k * C) + (A₂ - l • 1) ^ k * C) * T ^ k := by
    rw [sub_add_cancel, Matrix.mul_assoc, Foliation.AllRanks.Local.SplittingOperator.matrix_pow_mul_pow_eq_one hTN, Matrix.mul_one]
  have hall := (hX.add (hrN.mul hC1 hrN0 zero_le_one)).mul (Foliation.AllRanks.Local.SplittingOperator.entrywiseNormLE_pow_one (hT : EntrywiseNormLE T 1) k)
    (le_max_of_le_left hrE0) zero_le_one
  rw [← hid] at hall
  refine isSmallMatrix_of_entrywiseNormLE hall ?_
  simp only [mul_one]
  exact max_lt hrE1 hrN1

theorem eq_zero_of_residualSylvesterInjective {A₁ : Matrix m m Ω} {A₂ : Matrix n n Ω} (hS : ResidualSylvesterInjective A₁ A₂) (C : Matrix n m Ω)
    (h : C * A₁ - A₂ * C = 0) : C = 0 := by
  by_contra hC
  have : ∃ i j, C i j ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hC (Matrix.ext hne)
  obtain ⟨i, j, hij⟩ := this
  obtain ⟨p0, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (n × m)) (fun p => ‖C p.1 p.2‖)
    ⟨(i, j), Finset.mem_univ _⟩
  have hpos : 0 < ‖C p0.1 p0.2‖ := lt_of_lt_of_le (norm_pos_iff.2 hij) (hmax (i, j) (Finset.mem_univ _))
  have hc0 : C p0.1 p0.2 ≠ 0 := norm_pos_iff.1 hpos
  have hI : IsIntegralMatrix ((C p0.1 p0.2)⁻¹ • C) := fun a b => by
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact hmax (a, b) (Finset.mem_univ _)
  have hZ : IsSmallMatrix ((C p0.1 p0.2)⁻¹ • C * A₁ - A₂ * ((C p0.1 p0.2)⁻¹ • C)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, h, smul_zero]
    intro a b; simp
  have := hS _ hI hZ p0.1 p0.2
  simp [hc0] at this

theorem bijective_mul_sub_mul_of_residualSylvesterInjective {A₁ : Matrix m m Ω} {A₂ : Matrix n n Ω} (hS : ResidualSylvesterInjective A₁ A₂) :
    Function.Bijective (fun C : Matrix n m Ω => C * A₁ - A₂ * C) := by
  have hi : Function.Injective (Foliation.AllRanks.Local.LieAndTame.sylvesterMap A₁ A₂) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact Foliation.AllRanks.Local.SplittingOperator.eq_zero_of_residualSylvesterInjective hS
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

end Foliation.AllRanks.Local.SplittingOperator
