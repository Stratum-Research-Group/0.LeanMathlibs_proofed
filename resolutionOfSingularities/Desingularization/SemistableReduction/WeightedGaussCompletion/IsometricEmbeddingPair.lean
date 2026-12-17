import Desingularization.SemistableReduction.WeightedGaussCompletion.InitialReductionTransition
import Desingularization.SemistableReduction.AdditivePolynomials.RescaledUltralimit
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis

structure IsometricEmbeddingPair (M : Type u) [NormedField M] (K1 : Subfield M) : Type (u + 1) where
  Ω : Type u
  [instNormedField : NormedField Ω]
  [um : IsUltrametricDist Ω]
  ι₁ : M →+* Ω
  ι₂ : M →+* Ω
  iso₁ : ∀ x, ‖ι₁ x‖ = ‖x‖
  iso₂ : ∀ x, ‖ι₂ x‖ = ‖x‖
  ag : ∀ x ∈ K1, ι₁ x = ι₂ x

attribute [instance] IsometricEmbeddingPair.instNormedField IsometricEmbeddingPair.um

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}

def IsometricEmbeddingPair.id : IsometricEmbeddingPair M K1 where
  Ω := M
  ι₁ := RingHom.id M
  ι₂ := RingHom.id M
  iso₁ _ := rfl
  iso₂ _ := rfl
  ag _ _ := rfl

noncomputable def transitionMatrix (Mx : Matrix (Fin m) (Fin m) M) (Q : IsometricEmbeddingPair M K1) :
    Matrix (Fin m) (Fin m) Q.Ω :=
  Mx.map Q.ι₁ * (Mx.map Q.ι₂)⁻¹

lemma norm_map_apply {Ω : Type u} [NormedField Ω] (ι : M →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖)
    (X : Matrix (Fin m) (Fin m) M) (a l : Fin m) : ‖(X.map ι) a l‖ = ‖X a l‖ := hι _

lemma le_one_of_forall_le_mul_self {x : ℝ} (h : ∀ ρ : ℝ, 1 < ρ → x ≤ ρ * ρ) : x ≤ 1 := by
  by_contra hx
  rw [not_le] at hx
  have h1 : 1 < (1 + x) / 2 := by linarith
  have h2 := h (Real.sqrt ((1 + x) / 2)) (by
    have := Real.sqrt_lt_sqrt zero_le_one h1
    rwa [Real.sqrt_one] at this)
  rw [Real.mul_self_sqrt (by linarith)] at h2
  linarith

theorem norm_transitionMatrix_apply_le_one (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (Q : IsometricEmbeddingPair M K1) (a l : Fin m) : ‖transitionMatrix K1 Mx Q a l‖ ≤ 1 := by
  refine le_one_of_forall_le_mul_self fun ρ hρ => ?_
  obtain ⟨M', hK, hd', hW⟩ := happ ρ hρ
  have hdM : Mx.det ≠ 0 := det_ne_zero_of_isLowerTriangular hMt hMd
  have hM' : M'.map Q.ι₁ = M'.map Q.ι₂ := by ext a l; exact Q.ag _ (hK a l)
  have hd2 : (M'.map Q.ι₂).det ≠ 0 := by
    have : (M'.map Q.ι₂).det = Q.ι₂ M'.det := (RingHom.map_det _ _).symm
    rw [this]; exact (map_ne_zero _).2 hd'
  have heq : transitionMatrix K1 Mx Q = (Mx * M'⁻¹).map Q.ι₁ * (M' * Mx⁻¹).map Q.ι₂ := by
    rw [transitionMatrix, Matrix.map_mul, Matrix.map_mul, map_inv_of_det_ne_zero _ _ hd', map_inv_of_det_ne_zero _ _ hdM, hM',
      Matrix.mul_assoc, ← Matrix.mul_assoc (M'.map Q.ι₂)⁻¹,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd2), Matrix.one_mul]
  have hρ0 : (0 : ℝ) ≤ ρ := by linarith
  rw [heq]
  exact norm_mul_apply_le_mul hρ0 hρ0 (fun a l => by rw [norm_map_apply _ Q.iso₁]; exact (hW a l).2)
    (fun a l => by rw [norm_map_apply _ Q.iso₂]; exact (hW a l).1) a l

end
end Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
