import Desingularization.SemistableReduction.AdditivePolynomials.WoundImageMap
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.AnisotropicSystemDescent

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem woundInvariance_of_polyMapToAnisotropicKernelConstant {p : ℕ} [Fact p.Prime] (hUnitriangularTowers : UnitriangularTowersAndMonicTriangularBases.{u}) (hCharVanishingOnStab : ExistsCharacterVanishingOnStabilizer.{u})
    (hCharSplitting : ExistsCharacterSplitting.{u} p) (hPA : PolyMapToAnisotropicKernelConstant.{u} p) : UnipotentFrames.WoundInvariance.{u} p := by
  intro κ κ' _ _ _ φ j e m u b J hu hu' hJ
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact isWound_image_map hUnitriangularTowers hCharVanishingOnStab hCharSplitting hPA φ b J hu hu' hJ
  · exact isWound_of_isWound_image_map φ J
  · intro g hg
    exact isWound_iff_image_linearSubst J g hg

end Desingularization.SemistableReduction.AdditivePolynomials
