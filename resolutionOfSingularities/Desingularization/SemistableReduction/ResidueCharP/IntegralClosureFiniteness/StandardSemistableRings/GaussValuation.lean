import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

theorem aeval_mem_of_valuation_coeff_le_one {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K] {n : ℕ}
    (W : Fin n → K) (S : Subalgebra vC.integer K) (hW : ∀ l, W l ∈ S) (Q : MvPolynomial (Fin n) C)
    (hQ : ∀ d, vC (Q.coeff d) ≤ 1) : MvPolynomial.aeval W Q ∈ S := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Subalgebra.sum_mem _ fun d _ => Subalgebra.mul_mem _ ?_ (Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _ (hW l) _)
  exact S.algebraMap_mem (⟨Q.coeff d, hQ d⟩ : vC.integer)

theorem exists_coeff_eq_max_valuation {C : Type u} [Field C] (vC : Valuation C ℝ≥0) {n : ℕ} (Q : MvPolynomial (Fin n) C) (hQ : Q ≠ 0) :
    ∃ γ : C, γ ≠ 0 ∧ (∀ d, vC (Q.coeff d) ≤ vC γ) ∧ ∃ d, Q.coeff d = γ := by
  obtain ⟨d0, hd0, hmax⟩ := Finset.exists_max_image Q.support (fun d => vC (Q.coeff d))
    (MvPolynomial.support_nonempty.mpr hQ)
  refine ⟨Q.coeff d0, MvPolynomial.mem_support_iff.mp hd0, fun d => ?_, d0, rfl⟩
  by_cases hd : d ∈ Q.support
  · exact hmax d hd
  · rw [MvPolynomial.notMem_support_iff.mp hd]; simp

theorem valuation_aeval_eq_max_coeff_of_isResidueAlgIndependent {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K] {n : ℕ}
    {w : Valuation K ℝ≥0} (hw : ∀ a : C, w (algebraMap C K a) = vC a) {W : Fin n → K} (hres : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC w W)
    (Q : MvPolynomial (Fin n) C) (γ : C) (hγ : γ ≠ 0) (h1 : ∀ d, vC (Q.coeff d) ≤ vC γ) (h2 : ∃ d, Q.coeff d = γ) :
    w (MvPolynomial.aeval W Q) = vC γ := by
  have hv : vC γ ≠ 0 := (Valuation.ne_zero_iff _).mpr hγ
  have := hres (MvPolynomial.C γ⁻¹ * Q) (fun d => by
      rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
      calc (vC γ)⁻¹ * vC (Q.coeff d) ≤ (vC γ)⁻¹ * vC γ := mul_le_mul' le_rfl (h1 d)
        _ = 1 := inv_mul_cancel₀ hv)
    (by
      obtain ⟨d, hd⟩ := h2
      exact ⟨d, by rw [MvPolynomial.coeff_C_mul, hd, inv_mul_cancel₀ hγ, map_one]⟩)
  rw [map_mul, MvPolynomial.aeval_C, map_mul, hw, map_inv₀] at this
  calc w (MvPolynomial.aeval W Q) = vC γ * ((vC γ)⁻¹ * w (MvPolynomial.aeval W Q)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hv, one_mul]
    _ = vC γ := by rw [this, mul_one]

theorem valuation_coeff_le_one_of_valuation_aeval_le_one {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K] {n : ℕ}
    {w : Valuation K ℝ≥0} (hw : ∀ a : C, w (algebraMap C K a) = vC a) {W : Fin n → K} (hres : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC w W)
    (Q : MvPolynomial (Fin n) C) (h : w (MvPolynomial.aeval W Q) ≤ 1) (d) : vC (Q.coeff d) ≤ 1 := by
  by_cases hQ : Q = 0
  · simp [hQ]
  obtain ⟨γ, hγ, h1, h2⟩ := exists_coeff_eq_max_valuation vC Q hQ
  rw [valuation_aeval_eq_max_coeff_of_isResidueAlgIndependent hw hres Q γ hγ h1 h2] at h
  exact (h1 d).trans h

theorem algebraicIndependent_of_isResidueAlgIndependent {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K] {n : ℕ}
    {w : Valuation K ℝ≥0} (hw : ∀ a : C, w (algebraMap C K a) = vC a) {W : Fin n → K} (hres : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC w W) :
    AlgebraicIndependent C W := by
  rw [algebraicIndependent_iff]
  intro Q h0
  by_contra hQ
  obtain ⟨γ, hγ, h1, h2⟩ := exists_coeff_eq_max_valuation vC Q hQ
  have := valuation_aeval_eq_max_coeff_of_isResidueAlgIndependent hw hres Q γ hγ h1 h2
  rw [h0, map_zero] at this
  exact (Valuation.ne_zero_iff _).mpr hγ this.symm

theorem exists_eval₂_eq_zero_valuation_coeff_eq_one {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K] {n : ℕ}
    {w : Valuation K ℝ≥0} (hw : ∀ a : C, w (algebraMap C K a) = vC a) {W : Fin n → K} (hres : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC w W)
    (hb : IsTranscendenceBasis C W) {A : Type*} [CommRing A] (φ : A →+* K)
    (hφ : ∀ Q : MvPolynomial (Fin n) C, (∀ d, vC (Q.coeff d) ≤ 1) → ∃ a : A, φ a = MvPolynomial.aeval W Q) (g : K) :
    ∃ p : A[X], eval₂ φ g p = 0 ∧ ∃ i, w (φ (p.coeff i)) = 1 := by
  have halg := hb.isAlgebraic
  obtain ⟨p0, hp0, h0⟩ := halg.isAlgebraic g
  set pK : K[X] := p0.map (algebraMap _ K) with hpK
  have hpK0 : pK ≠ 0 := (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective _ K)).mpr hp0
  have hev : eval g pK = 0 := by rw [hpK, eval_map_algebraMap]; exact h0
  have hco : ∀ i, ∃ Q : MvPolynomial (Fin n) C, pK.coeff i = MvPolynomial.aeval W Q := by
    intro i
    have hm : ∀ z ∈ Algebra.adjoin C (Set.range W), ∃ Q : MvPolynomial (Fin n) C, z = MvPolynomial.aeval W Q := by
      intro z hz
      rw [Algebra.adjoin_range_eq_range_aeval] at hz
      obtain ⟨Q, hQ⟩ := hz
      exact ⟨Q, hQ.symm⟩
    obtain ⟨Q, hQ⟩ := hm _ (p0.coeff i).2
    exact ⟨Q, by rw [hpK, coeff_map]; exact hQ⟩
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image pK.support (fun i => w (pK.coeff i))
    (Polynomial.support_nonempty.mpr hpK0)
  obtain ⟨Q0, hQ0⟩ := hco i0
  have hc0 : pK.coeff i0 ≠ 0 := Polynomial.mem_support_iff.mp hi0
  have hQ0ne : Q0 ≠ 0 := by rintro rfl; exact hc0 (by rw [hQ0, map_zero])
  obtain ⟨γ, hγ, h1, h2⟩ := exists_coeff_eq_max_valuation vC Q0 hQ0ne
  have hval := valuation_aeval_eq_max_coeff_of_isResidueAlgIndependent hw hres Q0 γ hγ h1 h2
  have hv : vC γ ≠ 0 := (Valuation.ne_zero_iff _).mpr hγ
  have hle : ∀ i, w (pK.coeff i) ≤ vC γ := by
    intro i
    by_cases hi : i ∈ pK.support
    · have := hmax i hi
      rwa [hQ0, hval] at this
    · rw [Polynomial.notMem_support_iff.mp hi]; simp
  set p1 : K[X] := Polynomial.C (algebraMap C K γ⁻¹) * pK with hp1
  have hlift : p1 ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    obtain ⟨Q, hQ⟩ := hco i
    have e1 : p1.coeff i = MvPolynomial.aeval W (MvPolynomial.C γ⁻¹ * Q) := by
      rw [hp1, coeff_C_mul, hQ, map_mul, MvPolynomial.aeval_C]
    have e2 : w (p1.coeff i) ≤ 1 := by
      rw [hp1, coeff_C_mul, map_mul, hw, map_inv₀]
      calc (vC γ)⁻¹ * w (pK.coeff i) ≤ (vC γ)⁻¹ * vC γ := mul_le_mul' le_rfl (hle i)
        _ = 1 := inv_mul_cancel₀ hv
    obtain ⟨a, ha⟩ := hφ _ (valuation_coeff_le_one_of_valuation_aeval_le_one hw hres _ (e1 ▸ e2))
    exact ⟨a, by rw [ha, e1]⟩
  obtain ⟨p, hp⟩ := hlift
  refine ⟨p, ?_, i0, ?_⟩
  · rw [eval₂_eq_eval_map]
    have : p.map φ = p1 := hp
    rw [this, hp1, eval_mul, hev, mul_zero]
  · have : φ (p.coeff i0) = p1.coeff i0 := by
      have h : p.map φ = p1 := hp
      rw [← h, coeff_map]
    rw [this, hp1, coeff_C_mul, map_mul, hw, map_inv₀, hQ0, hval, inv_mul_cancel₀ hv]

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
