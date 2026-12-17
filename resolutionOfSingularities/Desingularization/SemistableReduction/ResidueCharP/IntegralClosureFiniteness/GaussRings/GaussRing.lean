import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
open MvPolynomial

section
variable {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {n : ℕ}

noncomputable def mapIntegerToResidueField (vC : Valuation C ℝ≥0) (n : ℕ) :
    MvPolynomial (Fin n) vC.integer →+* MvPolynomial (Fin n) (IsLocalRing.ResidueField vC.integer) :=
  MvPolynomial.map (IsLocalRing.residue vC.integer)

noncomputable def mapIntegerToField (vC : Valuation C ℝ≥0) (n : ℕ) :
    MvPolynomial (Fin n) vC.integer →+* MvPolynomial (Fin n) C :=
  MvPolynomial.map (algebraMap vC.integer C)

theorem residue_ne_zero_iff_valuation_eq_one (a : vC.integer) : IsLocalRing.residue vC.integer a ≠ 0 ↔ vC (a : C) = 1 := by
  rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not,
    (Valuation.integer.integers vC).isUnit_iff_valuation_eq_one]
  rfl

theorem mapIntegerToResidueField_ne_zero_iff (Q : MvPolynomial (Fin n) vC.integer) :
    mapIntegerToResidueField vC n Q ≠ 0 ↔ ∃ d, vC ((Q.coeff d : vC.integer) : C) = 1 := by
  rw [MvPolynomial.ne_zero_iff]
  simp only [mapIntegerToResidueField, MvPolynomial.coeff_map, residue_ne_zero_iff_valuation_eq_one]

theorem coeff_mapIntegerToField (Q : MvPolynomial (Fin n) vC.integer) (d) : (mapIntegerToField vC n Q).coeff d = ((Q.coeff d : vC.integer) : C) := by
  simp only [mapIntegerToField, MvPolynomial.coeff_map]
  rfl

theorem forall_valuation_coeff_le_one_iff_exists_mapIntegerToField_eq (Q : MvPolynomial (Fin n) C) :
    (∀ d, vC (Q.coeff d) ≤ 1) ↔ ∃ Q' : MvPolynomial (Fin n) vC.integer, mapIntegerToField vC n Q' = Q := by
  constructor
  · intro h
    have : Q ∈ Set.range (MvPolynomial.map (algebraMap vC.integer C)) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 (by exact_mod_cast hc)
      exact ⟨⟨_, h d⟩, rfl⟩
    exact this
  · rintro ⟨Q', rfl⟩ d
    rw [coeff_mapIntegerToField]
    exact (Q'.coeff d).2

theorem hasGaussNormOne_iff_exists_mapIntegerToField_eq (Q : MvPolynomial (Fin n) C) :
    HasGaussNormOne vC Q ↔ ∃ Q' : MvPolynomial (Fin n) vC.integer, mapIntegerToField vC n Q' = Q ∧ mapIntegerToResidueField vC n Q' ≠ 0 := by
  constructor
  · rintro ⟨h1, d, hd⟩
    obtain ⟨Q', rfl⟩ := (forall_valuation_coeff_le_one_iff_exists_mapIntegerToField_eq Q).1 h1
    exact ⟨Q', rfl, (mapIntegerToResidueField_ne_zero_iff Q').2 ⟨d, by rwa [coeff_mapIntegerToField] at hd⟩⟩
  · rintro ⟨Q', rfl, h⟩
    refine ⟨(forall_valuation_coeff_le_one_iff_exists_mapIntegerToField_eq _).2 ⟨Q', rfl⟩, ?_⟩
    obtain ⟨d, hd⟩ := (mapIntegerToResidueField_ne_zero_iff Q').1 h
    exact ⟨d, by rwa [coeff_mapIntegerToField]⟩

theorem exists_eq_C_mul_mapIntegerToField (Q : MvPolynomial (Fin n) C) (hQ : Q ≠ 0) :
    ∃ (β : C) (Q' : MvPolynomial (Fin n) vC.integer), β ≠ 0 ∧ mapIntegerToResidueField vC n Q' ≠ 0 ∧ Q = MvPolynomial.C β * mapIntegerToField vC n Q' := by
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image Q.support (fun d => vC (Q.coeff d)) (MvPolynomial.support_nonempty.2 hQ)
  have hβ : Q.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  have hvβ : 0 < vC (Q.coeff d) := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff vC).2 hβ
  have hP : HasGaussNormOne vC (MvPolynomial.C (Q.coeff d)⁻¹ * Q) := by
    constructor
    · intro e
      rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ hvβ, mul_one]
      by_cases he : e ∈ Q.support
      · exact hmax e he
      · rw [MvPolynomial.notMem_support_iff.1 he, map_zero]; exact zero_le
    · refine ⟨d, ?_⟩
      rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hβ, map_one]
  obtain ⟨Q', hQ', hr⟩ := (hasGaussNormOne_iff_exists_mapIntegerToField_eq _).1 hP
  refine ⟨Q.coeff d, Q', hβ, hr, ?_⟩
  rw [hQ', ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hβ, MvPolynomial.C_1, one_mul]

variable {K : Type u} [Field K] [Algebra C K] (t : Fin n → K)

theorem aeval_mapIntegerToField (Q : MvPolynomial (Fin n) vC.integer) : aeval t (mapIntegerToField vC n Q) = aeval t Q := by
  simp only [mapIntegerToField]
  exact MvPolynomial.aeval_map_algebraMap C t Q

theorem mem_polynomialRing_iff_exists_aeval (x : K) : x ∈ polynomialRing vC t ↔ ∃ Q : MvPolynomial (Fin n) vC.integer, aeval t Q = x := by
  unfold polynomialRing
  rw [Algebra.adjoin_range_eq_range_aeval]
  rfl

theorem polynomialRing_le_gaussRing : polynomialRing vC t ≤ gaussRing vC t :=
  Algebra.adjoin_mono Set.subset_union_left

theorem inv_aeval_mem_gaussRing (Q : MvPolynomial (Fin n) vC.integer) (hQ : mapIntegerToResidueField vC n Q ≠ 0) :
    (aeval t Q)⁻¹ ∈ gaussRing vC t :=
  Algebra.subset_adjoin (Or.inr ⟨mapIntegerToField vC n Q, (hasGaussNormOne_iff_exists_mapIntegerToField_eq _).2 ⟨Q, rfl, hQ⟩, by rw [aeval_mapIntegerToField]⟩)

theorem algebraMap_mem_of_valuation_le_one (A : Subalgebra vC.integer K) (a : C) (ha : vC a ≤ 1) : algebraMap C K a ∈ A :=
  A.algebraMap_mem (⟨a, ha⟩ : vC.integer)

theorem exists_mul_aeval_eq_aeval_of_mem_gaussRing {x : K} (hx : x ∈ gaussRing vC t) :
    ∃ P' Q' : MvPolynomial (Fin n) vC.integer, mapIntegerToResidueField vC n Q' ≠ 0 ∧ x * aeval t Q' = aeval t P' := by
  unfold gaussRing at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨Q, hQ, rfl⟩
    · exact ⟨X i, 1, by simp, by simp⟩
    · obtain ⟨Q', rfl, hQ'⟩ := (hasGaussNormOne_iff_exists_mapIntegerToField_eq Q).1 hQ
      rw [aeval_mapIntegerToField]
      by_cases h : aeval t Q' = 0
      · exact ⟨0, Q', hQ', by simp [h]⟩
      · exact ⟨1, Q', hQ', by simp [h]⟩
  | algebraMap a => exact ⟨MvPolynomial.C a, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p₁, q₁, h₁, e₁⟩ := hx
    obtain ⟨p₂, q₂, h₂, e₂⟩ := hy
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    simp only [map_mul, map_add, ← e₁, ← e₂]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p₁, q₁, h₁, e₁⟩ := hx
    obtain ⟨p₂, q₂, h₂, e₂⟩ := hy
    refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    simp only [map_mul, ← e₁, ← e₂]
    ring

theorem mem_polynomialRing_of_mem_gaussRing_of_aeval_eq (ht : AlgebraicIndependent C t) {x : K} (hx : x ∈ gaussRing vC t) (Y : MvPolynomial (Fin n) C)
    (hY : aeval t Y = x) : x ∈ polynomialRing vC t := by
  by_cases hY0 : Y = 0
  · rw [← hY, hY0, map_zero]; exact zero_mem _
  obtain ⟨P', Q', hQ', e⟩ := exists_mul_aeval_eq_aeval_of_mem_gaussRing t hx
  obtain ⟨β, Y', hβ, hY', rfl⟩ := exists_eq_C_mul_mapIntegerToField (vC := vC) Y hY0
  have e2 : MvPolynomial.C β * mapIntegerToField vC n (Y' * Q') = mapIntegerToField vC n P' := by
    apply ht
    rw [map_mul (mapIntegerToField vC n), ← mul_assoc, map_mul, hY, aeval_mapIntegerToField, aeval_mapIntegerToField, e]
  obtain ⟨d, hd⟩ := (mapIntegerToResidueField_ne_zero_iff (Y' * Q')).1 (by rw [map_mul]; exact mul_ne_zero hY' hQ')
  have e3 := congrArg (fun p => vC (MvPolynomial.coeff d p)) e2
  simp only [MvPolynomial.coeff_C_mul, coeff_mapIntegerToField] at e3
  rw [map_mul, hd, mul_one] at e3
  have hβ1 : vC β ≤ 1 := by rw [e3]; exact (P'.coeff d).2
  rw [← hY, map_mul, aeval_mapIntegerToField, MvPolynomial.aeval_C]
  exact mul_mem (algebraMap_mem_of_valuation_le_one _ β hβ1) ((mem_polynomialRing_iff_exists_aeval t _).2 ⟨Y', rfl⟩)

theorem mem_gaussRing_or_inv_mem_of_mem_fieldAdjoin {x : K} (hx : x ∈ IntermediateField.adjoin C (Set.range t)) :
    x ∈ gaussRing vC t ∨ x⁻¹ ∈ gaussRing vC t := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff C t x).1 hx
  by_cases hr : r = 0
  · left; simp [hr, zero_mem]
  by_cases hs : s = 0
  · left; simp [hs, zero_mem]
  obtain ⟨β₁, r', hβ₁, hr', rfl⟩ := exists_eq_C_mul_mapIntegerToField (vC := vC) r hr
  obtain ⟨β₂, s', hβ₂, hs', rfl⟩ := exists_eq_C_mul_mapIntegerToField (vC := vC) s hs
  simp only [map_mul, aeval_mapIntegerToField, MvPolynomial.aeval_C]
  have m1 : aeval t r' ∈ gaussRing vC t := polynomialRing_le_gaussRing t ((mem_polynomialRing_iff_exists_aeval t _).2 ⟨r', rfl⟩)
  have m2 : aeval t s' ∈ gaussRing vC t := polynomialRing_le_gaussRing t ((mem_polynomialRing_iff_exists_aeval t _).2 ⟨s', rfl⟩)
  have m3 := inv_aeval_mem_gaussRing t r' hr'
  have m4 := inv_aeval_mem_gaussRing t s' hs'
  rcases le_total (vC β₁) (vC β₂) with h | h
  · left
    have h5 : vC (β₁ / β₂) ≤ 1 := by
      rw [map_div₀]; exact div_le_one_of_le₀ h (zero_le)
    have : algebraMap C K β₁ * aeval t r' / (algebraMap C K β₂ * aeval t s') =
        algebraMap C K (β₁ / β₂) * (aeval t r' * (aeval t s')⁻¹) := by
      rw [map_div₀]; field_simp
    rw [this]
    exact mul_mem (algebraMap_mem_of_valuation_le_one _ _ h5) (mul_mem m1 m4)
  · right
    have h5 : vC (β₂ / β₁) ≤ 1 := by
      rw [map_div₀]; exact div_le_one_of_le₀ h (zero_le)
    have : (algebraMap C K β₁ * aeval t r' / (algebraMap C K β₂ * aeval t s'))⁻¹ =
        algebraMap C K (β₂ / β₁) * (aeval t s' * (aeval t r')⁻¹) := by
      rw [map_div₀, inv_div]; field_simp
    rw [this]
    exact mul_mem (algebraMap_mem_of_valuation_le_one _ _ h5) (mul_mem m2 m3)

theorem mem_fieldAdjoin_of_mem_gaussRing {x : K} (hx : x ∈ gaussRing vC t) : x ∈ IntermediateField.adjoin C (Set.range t) := by
  unfold gaussRing at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨Q, hQ, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    · refine inv_mem ?_
      exact (IntermediateField.mem_adjoin_range_iff C t _).2 ⟨Q, 1, by simp⟩
  | algebraMap a => exact (IntermediateField.adjoin C (Set.range t)).algebraMap_mem (a : C)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
