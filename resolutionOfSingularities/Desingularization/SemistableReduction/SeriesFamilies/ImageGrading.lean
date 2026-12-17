import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.ExistsRestrictedFrame
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def imageGradingPiece {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (l : Fin j → ℤ) : Submodule k K' :=
  Submodule.map ρ.toLinearMap (Submodule.comap ξ.val.toLinearMap (G.pc l))

theorem mem_imageGradingPiece_iff {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {l : Fin j → ℤ} {x : K'} :
    x ∈ imageGradingPiece G ξ ρ l ↔ ∃ f : ξ, (f : K) ∈ G.pc l ∧ ρ f = x := by
  simp [imageGradingPiece]

theorem isUnitIn_of_residue_ne_zero {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {f : ξ} (h : ρ f ≠ 0) :
    Desingularization.LogRegularModels.IsUnitIn ξ (f : K) := by
  by_contra hc
  exact h ((hρ.2 f).2 hc)

theorem residue_ne_zero_of_isUnitIn {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {f : ξ} (h : Desingularization.LogRegularModels.IsUnitIn ξ (f : K)) :
    ρ f ≠ 0 := fun h0 => (hρ.2 f).1 h0 h

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem inv_mem_imageGradingPiece_neg {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ)
    (l : Fin j → ℤ) (x : K') (hx : x ∈ imageGradingPiece G ξ ρ l) : x⁻¹ ∈ imageGradingPiece G ξ ρ (-l) := by
  rcases mem_imageGradingPiece_iff.1 hx with ⟨f, hf, rfl⟩
  by_cases h0 : ρ f = 0
  · rw [h0, inv_zero]; exact Submodule.zero_mem _
  have hu := isUnitIn_of_residue_ne_zero hρ h0
  refine mem_imageGradingPiece_iff.2 ⟨⟨(f : K)⁻¹, hu.2.2⟩, G.inv l _ hf, ?_⟩
  have h1 : (⟨(f : K)⁻¹, hu.2.2⟩ : ξ) * f = 1 := by
    apply Subtype.ext; simp [inv_mul_cancel₀ hu.2.1]
  have h2 : ρ ⟨(f : K)⁻¹, hu.2.2⟩ * ρ f = 1 := by rw [← map_mul, h1, map_one]
  exact eq_inv_of_mul_eq_one_left h2

theorem mul_mem_imageGradingPiece_add {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (l l' : Fin j → ℤ) (x y : K')
    (hx : x ∈ imageGradingPiece G ξ ρ l) (hy : y ∈ imageGradingPiece G ξ ρ l') : x * y ∈ imageGradingPiece G ξ ρ (l + l') := by
  rcases mem_imageGradingPiece_iff.1 hx with ⟨f, hf, rfl⟩
  rcases mem_imageGradingPiece_iff.1 hy with ⟨g, hg, rfl⟩
  exact mem_imageGradingPiece_iff.2 ⟨f * g, by simpa using G.mul l l' _ _ hf hg, by simp⟩

def imageGrading {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (hρ : IsResidueMap ξ ρ)
    (hind : iSupIndep (imageGradingPiece G ξ ρ))
    (hfr : ∀ x : K', ∃ a ∈ ⨆ l, imageGradingPiece G ξ ρ l, ∃ b ∈ ⨆ l, imageGradingPiece G ξ ρ l, b ≠ 0 ∧ x = a / b) : Desingularization.LogRegularModels.TorusGrading k K' j where
  pc := imageGradingPiece G ξ ρ
  one := mem_imageGradingPiece_iff.2 ⟨1, G.one, by simp⟩
  mul := mul_mem_imageGradingPiece_add
  inv := inv_mem_imageGradingPiece_neg hρ
  indep := hind
  frac := hfr

end Desingularization.SemistableReduction.BallFamilies.ExistsRestrictedFrame
