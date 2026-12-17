import Desingularization.SemistableReduction.AdditivePolynomials.UnitriangularLinearSubstitution
open Finset MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.AnisotropicSystemDescent

lemma map_coeff_zero_eq_constantCoeff {F : Type u} [Field F] {m : ℕ} (γ : Matrix (Fin m) (Fin m) (Polynomial F)) :
    γ.map (fun f => f.coeff 0) = γ.map Polynomial.constantCoeff := by
  ext a l; simp [Polynomial.constantCoeff_apply]

lemma spanMap_image_linearSubst {R : Type u} [CommRing R] {κ : Type u} [CommRing κ] (ψ : κ →+* R) {m : ℕ}
    (g : Matrix (Fin m) (Fin m) κ) (J : Set (MvPolynomial (Fin m) κ)) :
    UnipotentFrames.spanMap ψ (linearSubst g '' J) = (UnipotentFrames.spanMap ψ J).map (linearSubst (g.map ψ)).toLinearMap := by
  unfold UnipotentFrames.spanMap
  rw [Submodule.map_span, Set.image_image, Set.image_image]
  congr 1
  ext G
  simp only [Set.mem_image]
  constructor <;> rintro ⟨H, hH, rfl⟩ <;> exact ⟨H, hH, by rw [map_linearSubst]; rfl⟩

lemma isWound_image_linearSubst {κ : Type u} [Field κ] {m : ℕ} (J : Set (MvPolynomial (Fin m) κ))
    (g : Matrix (Fin m) (Fin m) κ) (hg : IsUnitriangular g) (hW : IsWound J) : IsWound (linearSubst g '' J) := by
  intro γ hγ h0
  let ψ : κ →+* Polynomial (SeparableClosure κ) := Polynomial.C.comp (algebraMap κ _)
  obtain ⟨hgi, hggi, hgig⟩ := isUnitriangular_inv g hg
  set gR := g.map ψ
  set giR := g⁻¹.map ψ
  have h1 : gR * giR = 1 := by
    rw [← Matrix.map_mul, hggi, Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  have h2 : giR * gR = 1 := by
    rw [← Matrix.map_mul, hgig, Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  have hV := spanMap_image_linearSubst ψ g J
  let γ' := gR * γ * giR
  have hst : StabilizesSpan ψ J γ' := by
    refine ⟨isUnitriangular_mul _ _ (isUnitriangular_mul _ _ (isUnitriangular_map ψ g hg) hγ.1) (isUnitriangular_map ψ _ hgi), fun H hH => ?_⟩
    have e1 : linearSubst γ' = (linearSubst giR).comp ((linearSubst γ).comp (linearSubst gR)) := by
      simp only [γ', linearSubst_mul]
    have hH' : linearSubst gR H ∈ UnipotentFrames.spanMap ψ (linearSubst g '' J) := by
      rw [hV]; exact Submodule.mem_map_of_mem hH
    have hH'' := hγ.2 _ hH'
    rw [hV] at hH''
    obtain ⟨K, hK, hKe⟩ := hH''
    rw [e1, AlgHom.comp_apply, AlgHom.comp_apply, ← hKe]
    change linearSubst giR (linearSubst gR K) ∈ _
    rw [← AlgHom.comp_apply, ← linearSubst_mul, h1, linearSubst_one]
    exact hK
  have h0' : γ'.map (fun f => f.coeff 0) = 1 := by
    rw [map_coeff_zero_eq_constantCoeff] at h0 ⊢
    simp only [γ', Matrix.map_mul, h0, mul_one]
    rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have h3 := hW γ' hst h0'
  calc γ = (giR * gR) * γ * (giR * gR) := by rw [h2, one_mul, mul_one]
    _ = giR * γ' * gR := by simp only [γ', Matrix.mul_assoc]
    _ = 1 := by rw [h3, mul_one, h2]

lemma isWound_iff_image_linearSubst {κ : Type u} [Field κ] {m : ℕ} (J : Set (MvPolynomial (Fin m) κ))
    (g : Matrix (Fin m) (Fin m) κ) (hg : IsUnitriangular g) : IsWound J ↔ IsWound (linearSubst g '' J) := by
  refine ⟨isWound_image_linearSubst J g hg, fun h => ?_⟩
  obtain ⟨hgi, hggi, -⟩ := isUnitriangular_inv g hg
  have := isWound_image_linearSubst _ g⁻¹ hgi h
  have e : linearSubst g⁻¹ '' (linearSubst g '' J) = J := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id J]
    congr 1
    funext G
    rw [← AlgHom.comp_apply, ← linearSubst_mul, hggi, linearSubst_one]
    rfl
  rwa [e] at this

end Desingularization.SemistableReduction.AdditivePolynomials.AnisotropicSystemDescent
