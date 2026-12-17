import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TriangularPBasisFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

variable {m : ℕ}

theorem linearSubst_X {R : Type u} [CommRing R] (g : Matrix (Fin m) (Fin m) R) (a : Fin m) :
    linearSubst g (X a) = ∑ l, C (g a l) * X l := by
  simp [linearSubst]

theorem linearSubst_C {R : Type u} [CommRing R] (g : Matrix (Fin m) (Fin m) R) (r : R) :
    linearSubst g (C r) = C r := by
  simp [linearSubst]

theorem linearSubst_linearSubst {R : Type u} [CommRing R] (g h : Matrix (Fin m) (Fin m) R)
    (F : MvPolynomial (Fin m) R) : linearSubst g (linearSubst h F) = linearSubst (h * g) F := by
  have key : (linearSubst g).comp (linearSubst h) = linearSubst (h * g) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, linearSubst_X, map_sum, map_mul, linearSubst_C, Matrix.mul_apply]
    simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc, ← C_mul]
    exact Finset.sum_comm
  exact DFunLike.congr_fun key F

theorem linearSubst_one_apply {R : Type u} [CommRing R] (F : MvPolynomial (Fin m) R) :
    linearSubst (1 : Matrix (Fin m) (Fin m) R) F = F := by
  have key : linearSubst (1 : Matrix (Fin m) (Fin m) R) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [linearSubst_X, Matrix.one_apply, apply_ite C]
  rw [key]
  rfl

theorem linearSubst_injective_of_isUnitriangular {R : Type u} [Field R] {τ : Matrix (Fin m) (Fin m) R} (hτ : IsUnitriangular τ) :
    Function.Injective (linearSubst τ) := by
  have hbt : τ.BlockTriangular OrderDual.toDual := by
    intro i j h
    exact hτ.2 i j (OrderDual.toDual_lt_toDual.mp h)
  have hdet : τ.det = 1 := by
    rw [Matrix.det_of_lowerTriangular τ hbt]
    simp [hτ.1]
  have hinv : τ * τ⁻¹ = 1 := Matrix.mul_nonsing_inv τ (by rw [hdet]; exact isUnit_one)
  intro F F' h
  have h2 := congrArg (linearSubst τ⁻¹) h
  rwa [linearSubst_linearSubst, linearSubst_linearSubst, hinv, linearSubst_one_apply, linearSubst_one_apply] at h2

theorem map_linearSubst {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S)
    (g : Matrix (Fin m) (Fin m) R) (F : MvPolynomial (Fin m) R) :
    map ψ (linearSubst g F) = linearSubst (g.map ψ) (map ψ F) := by
  have key : (map ψ).comp (linearSubst g).toRingHom = (linearSubst (g.map ψ)).toRingHom.comp (map ψ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [linearSubst_C]
    · intro a
      simp [linearSubst_X, map_sum]
  exact RingHom.congr_fun key F

theorem map_smul {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S) (a : R)
    (p : MvPolynomial (Fin m) R) : map ψ (a • p) = ψ a • map ψ p := by
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]

noncomputable def coeffSubProjection {K R : Type u} [Field K] [CommRing R] (c : K →+* R)
    (W : MvPolynomial (Fin m) R) (pr : (Fin m →₀ ℕ) → MvPolynomial (Fin m) K)
    (β : Fin m →₀ ℕ) : R :=
  W.coeff β - ∑ γ ∈ W.support, W.coeff γ * c ((pr γ).coeff β)

theorem map_coeffSubProjection {K R E : Type u} [Field K] [CommRing R] [CommRing E] (c : K →+* R)
    (W : MvPolynomial (Fin m) R) (pr : (Fin m →₀ ℕ) → MvPolynomial (Fin m) K)
    (β : Fin m →₀ ℕ) (ψ : R →+* E) :
    ψ (coeffSubProjection c W pr β) = (map ψ W).coeff β -
      ∑ γ ∈ W.support, (map ψ W).coeff γ * (ψ.comp c) ((pr γ).coeff β) := by
  simp [coeffSubProjection, coeff_map]

theorem map_eq_sum_of_coeffSubProjection_eq_zero {K R E : Type u} [Field K] [CommRing R] [CommRing E] (c : K →+* R)
    (W : MvPolynomial (Fin m) R) (pr : (Fin m →₀ ℕ) → MvPolynomial (Fin m) K) (ψ : R →+* E)
    (h : ∀ β ∈ W.support ∪ W.support.biUnion (fun γ => (pr γ).support),
      ψ (coeffSubProjection c W pr β) = 0) :
    map ψ W = ∑ γ ∈ W.support, (map ψ W).coeff γ • map (ψ.comp c) (pr γ) := by
  ext β
  rw [coeff_sum]
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  by_cases hβ : β ∈ W.support ∪ W.support.biUnion (fun γ => (pr γ).support)
  · have h0 := h β hβ
    rw [map_coeffSubProjection, sub_eq_zero] at h0
    rw [h0]
    simp [coeff_map]
  · simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hβ
    have h1 : W.coeff β = 0 := by simpa using hβ.1
    rw [coeff_map, h1, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro γ hγ
    have h2 : (pr γ).coeff β = 0 := by simpa using hβ.2 γ hγ
    simp [coeff_map, h2]

theorem coeffSubProjection_eq_zero_of_map_eq_sum {K R E : Type u} [Field K] [CommRing R] [CommRing E] (c : K →+* R)
    (W : MvPolynomial (Fin m) R) (pr : (Fin m →₀ ℕ) → MvPolynomial (Fin m) K) (ψ : R →+* E)
    (h : map ψ W = ∑ γ ∈ W.support, (map ψ W).coeff γ • map (ψ.comp c) (pr γ))
    (β : Fin m →₀ ℕ) : ψ (coeffSubProjection c W pr β) = 0 := by
  rw [map_coeffSubProjection, sub_eq_zero]
  conv_lhs => rw [h]
  rw [coeff_sum]
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_map]

theorem map_eq_sum_monomial_coeff {R E : Type u} [CommRing R] [CommRing E] (W : MvPolynomial (Fin m) R)
    (ψ : R →+* E) :
    map ψ W = ∑ γ ∈ W.support, monomial γ ((map ψ W).coeff γ) := by
  ext β
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hβ
  · rfl
  · have h0 : W.coeff β = 0 := by simpa using hβ
    simp [coeff_map, h0]

end Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
