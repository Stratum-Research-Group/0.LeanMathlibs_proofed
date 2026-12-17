import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.AnisotropicSubstitution
open Finset MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AnisotropicForm

lemma coeff_zero_eq {F : Type u} [Field F] {m : ℕ} (γ : Matrix (Fin m) (Fin m) (Polynomial F)) :
    γ.map (fun f => f.coeff 0) = γ.map Polynomial.constantCoeff := by
  ext a l
  simp [Polynomial.constantCoeff_apply]

lemma extension_image_substitution {R : Type u} [CommRing R] {κ : Type u} [CommRing κ] (ψ : κ →+* R) {m : ℕ}
    (g : Matrix (Fin m) (Fin m) κ) (J : Set (MvPolynomial (Fin m) κ)) :
    DimensionThree.extension ψ (substitution g '' J) = (DimensionThree.extension ψ J).map (substitution (g.map ψ)).toLinearMap := by
  unfold DimensionThree.extension
  rw [Submodule.map_span, Set.image_image, Set.image_image]
  congr 1
  ext G
  simp only [Set.mem_image]
  constructor <;> rintro ⟨H, hH, rfl⟩ <;> exact ⟨H, hH, by rw [map_substitution]; rfl⟩

lemma isWound_conj {κ : Type u} [Field κ] {m : ℕ} (J : Set (MvPolynomial (Fin m) κ))
    (g : Matrix (Fin m) (Fin m) κ) (hg : IsUpperTriangular g) (hW : IsWound J) : IsWound (substitution g '' J) := by
  intro γ hγ h0
  let ψ : κ →+* Polynomial (SeparableClosure κ) := Polynomial.C.comp (algebraMap κ _)
  obtain ⟨hgi, hggi, hgig⟩ := upperTriangular_inv g hg
  set gR := g.map ψ
  set giR := g⁻¹.map ψ
  have h1 : gR * giR = 1 := by
    rw [← Matrix.map_mul, hggi, Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  have h2 : giR * gR = 1 := by
    rw [← Matrix.map_mul, hgig, Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  have hV := extension_image_substitution ψ g J
  let γ' := gR * γ * giR
  have hst : Stabilizer ψ J γ' := by
    refine ⟨upperTriangular_mul _ _ (upperTriangular_mul _ _ (upperTriangular_map ψ g hg) hγ.1) (upperTriangular_map ψ _ hgi), fun H hH => ?_⟩
    have e1 : substitution γ' = (substitution giR).comp ((substitution γ).comp (substitution gR)) := by
      simp only [γ', substitution_mul]
    have hH' : substitution gR H ∈ DimensionThree.extension ψ (substitution g '' J) := by
      rw [hV]; exact Submodule.mem_map_of_mem hH
    have hH'' := hγ.2 _ hH'
    rw [hV] at hH''
    obtain ⟨K, hK, hKe⟩ := hH''
    rw [e1, AlgHom.comp_apply, AlgHom.comp_apply, ← hKe]
    change substitution giR (substitution gR K) ∈ _
    rw [← AlgHom.comp_apply, ← substitution_mul, h1, substitution_one]
    exact hK
  have h0' : γ'.map (fun f => f.coeff 0) = 1 := by
    rw [coeff_zero_eq] at h0 ⊢
    simp only [γ', Matrix.map_mul, h0, mul_one]
    rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have h3 := hW γ' hst h0'
  calc γ = (giR * gR) * γ * (giR * gR) := by rw [h2, one_mul, mul_one]
    _ = giR * γ' * gR := by simp only [γ', Matrix.mul_assoc]
    _ = 1 := by rw [h3, mul_one, h2]

lemma isWound_conj_iff {κ : Type u} [Field κ] {m : ℕ} (J : Set (MvPolynomial (Fin m) κ))
    (g : Matrix (Fin m) (Fin m) κ) (hg : IsUpperTriangular g) : IsWound J ↔ IsWound (substitution g '' J) := by
  refine ⟨isWound_conj J g hg, fun h => ?_⟩
  obtain ⟨hgi, hggi, -⟩ := upperTriangular_inv g hg
  have := isWound_conj _ g⁻¹ hgi h
  have e : substitution g⁻¹ '' (substitution g '' J) = J := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id J]
    congr 1
    funext G
    rw [← AlgHom.comp_apply, ← substitution_mul, hggi, substitution_one]
    rfl
  rwa [e] at this

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AnisotropicForm
