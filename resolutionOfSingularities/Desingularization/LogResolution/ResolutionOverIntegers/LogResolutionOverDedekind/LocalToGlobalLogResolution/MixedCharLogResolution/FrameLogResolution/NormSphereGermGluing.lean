import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrobeniusFiniteResolutionHypotheses.PowerSeriesBaseBoundary
import Desingularization.CubePatching.SeeingModelExistence
universe u
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalLogResolutionSaturation

def GermOfNormSphereGlueAndJoin (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  F.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F p.parameters → IsQuasiProjective F.X → (∀ R ∈ F.X, IsPrincipalAt F.π R) →
  ∀ (h : NormSphereGermAxioms F) (hP : ValuativePointProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) (hM : ModelProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)),
    (germOfNormSphere F h hP hM).CanGlue ∧ (germOfNormSphere F h hP hM).CanJoin 0 0

theorem germOfNormSphereGlueAndJoin (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) : GermOfNormSphereGlueAndJoin.{u} p := by
  intro K _ _ _ F hp hsc hQ hπ h hP hM
  exact Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FrobeniusFiniteReduction.normSphereGerm_canGlue_and_canJoin_of_boundaryContainsParameters p F hp hsc hQ hπ h hP hM

open Desingularization.LogResolution.Patching Desingularization.Patching Desingularization.Patching.UniformizationData in
theorem existsGluedGermStructure : ExistsGluedGermStructure.{u} := by
  intro G hG hJ K hK hW J ψ a' a s₀ t ha hs ht
  obtain ⟨x', r, h1, h2, h3, h4, h5, h6⟩ :=
    Desingularization.Patching.UniformizationData.SeeingModels.exists_model_superlevel_of_canJoin_zero hJ hK hW ψ J s₀ t ha hs (fun w hw => ht hw.1)
  have hs' : Desingularization.Patching.UniformizationData.sublevel K ψ x' ⊆ G.See s₀ J :=
    fun w hw => (Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.1 (hs ⟨hw.1, hw.2.trans h2.le⟩)).1
  obtain ⟨r', g1, g2⟩ := hG 0 K ψ _ _ s₀ r hK.1 h1 h4 h5 h6
  exact ⟨r', Desingularization.Patching.UniformizationData.SeeingModels.subset_seenLocus_of_sublevel_superlevel h1 hs' h3 g1 g2, fun w hw => g1 ⟨hw.1, hw.2.trans h1.le⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalLogResolutionSaturation
