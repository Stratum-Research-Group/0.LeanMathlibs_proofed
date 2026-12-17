import Desingularization.LogResolution.OrthonormalPBasis.WoundnessPreservation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

theorem woundnessInvariance_of_characterSplitsAnisotropically {p : ℕ} [Fact p.Prime] (hUnitriangularTowers : UnipotentTowerIntegralBasisProperties.{u}) (hCharVanishingOnStab : ExistsIntegralCharacterVanishingOnStabilizer.{u})
    (hCharSplitting : CharacterSplitsAnisotropically.{u} p) (hPA : PolyMapToAnisotropicKernelEqZero.{u} p) : WoundFrames.WoundnessInvariance.{u} p := by
  intro κ κ' _ _ _ φ j e m u b J hu hu' hJ
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact isWound_image_map hUnitriangularTowers hCharVanishingOnStab hCharSplitting hPA φ b J hu hu' hJ
  · exact isWound_of_isWound_image_map φ J
  · intro g hg
    exact isWound_iff_isWound_image_linearSubst J g hg

end Desingularization.LogResolution.AdditivePolynomials
