import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.DegreeEquality
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditivePolynomialSpecialization
open Set Polynomial Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u v w

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]

lemma mem_closure_of_pow_mem {S : Set κ} {x : κ} {n : ℕ} (hn : 0 < n)
    (h : x ^ n ∈ (AlgebraicIndependent.matroid L κ).closure S) :
    x ∈ (AlgebraicIndependent.matroid L κ).closure S := by
  rw [mem_closure_iff_isAlgebraic_adjoin] at h ⊢
  exact h.of_pow hn

lemma map_ne_zero_of_inv_mem_range {R : Type*} [CommRing R] {ψ ψ' : R →+* κ} (hψ : Function.Injective ψ) {a r : R}
    (ha : ψ a ≠ 0) (hr : ψ r = (ψ a)⁻¹) : ψ' a ≠ 0 := by
  have har : a * r = 1 := hψ (by rw [map_mul, hr, mul_inv_cancel₀ ha, map_one])
  have h1 : ψ' a * ψ' r = 1 := by rw [← map_mul, har, map_one]
  exact left_ne_zero_of_mul_eq_one h1

lemma exists_polynomial_map_eq_of_coeff_mem_range {R : Type*} [CommRing R] (ψ : R →+* κ) (F : κ[X])
    (h : ∀ k, ∃ r, ψ r = F.coeff k) : ∃ F' : R[X], F'.map ψ = F := by
  have hF : F ∈ lifts ψ := (lifts_iff_coeff_lifts F).2 fun k => by
    obtain ⟨r, hr⟩ := h k
    exact ⟨r, hr⟩
  exact (mem_lifts F).1 hF

lemma eval₂RingHom_injective_of_not_mem_closure {R : Type*} [CommRing R] {ψ : R →+* κ} (hψ : Function.Injective ψ)
    {T : Set κ} (hT : ∀ r, ψ r ∈ (AlgebraicIndependent.matroid L κ).closure T) {t : κ}
    (ht : t ∉ (AlgebraicIndependent.matroid L κ).closure T) :
    Function.Injective (Polynomial.eval₂RingHom ψ t) := by
  refine (injective_iff_map_eq_zero _).2 fun F hF => ?_
  rw [Polynomial.coe_eval₂RingHom, eval₂_eq_eval_map] at hF
  have h0 := eq_zero_of_eval_eq_zero_of_not_mem_closure (F := F.map ψ) (fun k => by rw [coeff_map]; exact hT _) ht hF
  exact Polynomial.map_injective ψ hψ (by rw [h0, Polynomial.map_zero])

lemma aeval_mem_stabilizerInvariantField {N : ℕ} {T : Set κ} {x : Fin N → κ} (hx : range x ⊆ T)
    (f : MvPolynomial (Fin N) L) : MvPolynomial.aeval x f ∈ stabilizerInvariantField L T := by
  refine mem_stabilizerInvariantField_iff.2 fun σ hσ => ?_
  have hc := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := L) x (σ : κ →ₐ[L] κ)) f
  simp only [AlgHom.comp_apply] at hc
  change (σ : κ →ₐ[L] κ) _ = _
  rw [hc]
  have e : (fun i => (σ : κ →ₐ[L] κ) (x i)) = x := by
    funext i
    exact mem_fixingSubgroup_iff.1 hσ _ (hx ⟨i, rfl⟩)
  rw [e]

lemma det_mem_stabilizerInvariantField {e : ℕ} {T : Set κ} (A : Matrix (Fin e) (Fin e) κ)
    (hA : ∀ i l, A i l ∈ stabilizerInvariantField L T) : A.det ∈ stabilizerInvariantField L T := by
  refine mem_stabilizerInvariantField_iff.2 fun σ hσ => ?_
  have hd := RingHom.map_det (σ : κ →+* κ) A
  simp only [RingHom.coe_coe] at hd
  rw [hd]
  congr 1
  ext i l
  exact mem_stabilizerInvariantField_iff.1 (hA i l) σ hσ

lemma mem_closure_of_mem_adjoin {S T : Set κ} (hST : S ⊆ T) {ι : Type*} {y : ι → κ} (hy : range y ⊆ T)
    {z : κ} (hz : z ∈ IntermediateField.adjoin (matroidClosureField L S) (range y)) :
    z ∈ (AlgebraicIndependent.matroid L κ).closure T := by
  have hClosureFieldMono : matroidClosureField L S ≤ matroidClosureField L T := fun z hz =>
    mem_matroidClosureField_iff.2 ((AlgebraicIndependent.matroid L κ).closure_subset_closure hST
      (mem_matroidClosureField_iff.1 hz))
  have hle : IntermediateField.adjoin (matroidClosureField L S) (range y) ≤
      IntermediateField.extendScalars hClosureFieldMono := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨q, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_extendScalars]
    exact mem_matroidClosureField_iff.2 (subset_closure_of_subset rfl subset_rfl (hy ⟨q, rfl⟩))
  have h1 : z ∈ IntermediateField.extendScalars hClosureFieldMono := hle hz
  rw [IntermediateField.mem_extendScalars] at h1
  exact mem_matroidClosureField_iff.1 h1

end

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
