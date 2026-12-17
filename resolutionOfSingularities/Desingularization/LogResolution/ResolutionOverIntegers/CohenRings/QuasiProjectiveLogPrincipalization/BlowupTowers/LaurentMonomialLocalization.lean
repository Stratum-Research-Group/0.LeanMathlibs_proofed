import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogLattice
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.ToricChartBaseChange end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.ToricChartBaseChange

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace LogLattice
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions 
universe u

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.isLocalizationOf_of_laurentMonomials {A z : Subalgebra Λ K} {R' B : Subalgebra Λ K₂} {G G' : Set K₂}
    (hzL : IsLocalizationOf A z) (hzR : z.map (IsScalarTower.toAlgHom Λ K K₂) ≤ R')
    (hAB : ∀ a ∈ A, algebraMap K K₂ a ∈ B) (hBR : B ≤ R')
    (hFracOfLaurentMonomials : ∀ f ∈ R', ∃ s ∈ adjoinLaurentMonomials (z.map (IsScalarTower.toAlgHom Λ K K₂)) G R',
      ∃ t ∈ adjoinLaurentMonomials (z.map (IsScalarTower.toAlgHom Λ K K₂)) G R', IsUnitIn R' t ∧ f = s / t)
    (hG : ∀ g ∈ G, ∃ u χ, IsUnitIn (z.map (IsScalarTower.toAlgHom Λ K K₂)) u ∧ χ ∈ laurentMonomials G' ∧ g = u * χ)
    (hmon : ∀ χ ∈ laurentMonomials G', χ ∈ R' → χ ∈ B) : IsLocalizationOf B R' := by
  have hzfr : ∀ y ∈ z.map (IsScalarTower.toAlgHom Λ K K₂), y ∈ unitDenominatorFractions B R' := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hzL.2 y hy
    refine ⟨algebraMap K K₂ a, hAB a ha, algebraMap K K₂ b, hAB b hb, ?_, by simp [map_div₀]⟩
    refine ⟨hzR ⟨b, hbU.1, rfl⟩, (map_ne_zero _).2 hbU.2.1, ?_⟩
    rw [← map_inv₀]; exact hzR ⟨b⁻¹, hbU.2.2, rfl⟩
  have hgen : ∀ y ∈ adjoinLaurentMonomials (z.map (IsScalarTower.toAlgHom Λ K K₂)) G R', y ∈ unitDenominatorFractions B R' := by
    intro y hy
    refine mem_unitDenominatorFractions_of_mem_adjoin (fun v hv => ?_) hy
    rcases hv with hv | ⟨hvL, hvR⟩
    · exact hzfr v hv
    · obtain ⟨u, χ, hu, hχ, rfl⟩ := exists_isUnitIn_mul_laurentMonomial_of_mem hG hvL
      have hχR : χ ∈ R' := by
        have : χ = u⁻¹ * (u * χ) := by have := hu.2.1; field_simp
        rw [this]; exact R'.mul_mem (hzR hu.2.2) hvR
      exact mul_mem_unitDenominatorFractions (hzfr u hu.1) (mem_unitDenominatorFractions_of_mem (hmon χ hχ hχR))
  refine ⟨hBR, fun f hf => ?_⟩
  obtain ⟨s, hs, t, ht, htU, rfl⟩ := hFracOfLaurentMonomials f hf
  obtain ⟨S₁, hS₁, T₁, hT₁, hU₁, rfl⟩ := hgen s hs
  obtain ⟨S₂, hS₂, T₂, hT₂, hU₂, hst⟩ := hgen t ht
  have hT₂0 := hU₂.2.1
  have hS₂U : IsUnitIn R' S₂ := by
    have : S₂ = t * T₂ := by rw [hst]; field_simp
    rw [this]; exact isUnitIn_mul htU hU₂
  refine ⟨S₁ * T₂, B.mul_mem hS₁ hT₂, T₁ * S₂, B.mul_mem hT₁ hS₂, isUnitIn_mul hU₁ hS₂U, ?_⟩
  have := hU₁.2.1; have := hS₂U.2.1
  rw [hst]; field_simp

end
end LogLattice
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
