import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormalizedStrictTransformOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizedClosureAlgEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientQuasiProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormalClosureOpenInBlowupModel
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.IdealPushforward end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.IdealPushforward
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.OpenSubspaceTransport end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.OpenSubspaceTransport
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosureEquiv end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosureEquiv

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport  Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.OpenSubspaceTransport Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosureEquiv
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normClosureOpenInBoundaryBlowupModel_of_strictTransform (Λ : Type u) [CommRing Λ] (hB : ChartAxioms Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) (hN : NormalizedBlowupProperties Λ)
    (hN2 : NormalizedBlowupCalculus Λ) (hS : NormalizedStrictTransformIsOpen Λ) : NormClosureOpenInBoundaryBlowupModel Λ := by
  intro K KY K0 _ _ _ _ _ _ _ _ _ F FY e σ F0 base hX0 hπ0 hη
  obtain ⟨J, hJ, hW⟩ := σ.model
  have hV : IsOpenSubspace σ.V (normalizedBlowup FY.X J) := hW ▸ σ.op
  obtain ⟨JX, hJX, hop, hpt⟩ := hS K KY F FY e J σ.V hJ hV hη
  have hm1 : F.IsBlowupModel (normalizedBlowup F.X F.π) := hM.isModel_blowup (hM.self F).1 (hM.self F).2
  have hv1 := hM.var hm1
  have hJ1 : F.IsAdmissibleIdeal (normalizedBlowup F.X F.π) (pullback F.X JX) :=
    hM.pullbackIdealQuasiCoherent K 0 F (normalizedBlowup F.X F.π) (normalizedBlowup F.X F.π) JX hm1 (isOpenIn_self hv1.1) hJX
  have hvar := hN.var F.var hJX.1
  have hidlπ : IsCoherentIdeal (normalizedBlowup F.X JX) (pullback F.X F.π) :=
    (hI.pull_idl F.var (isOpenIn_self hvar.1) hvar.2.1.1 F.idl).1
  have hsub : normalizedClosure σ.V e.η e.ρ ⊆ normalizedBlowup (normalizedBlowup F.X F.π) (pullback F.X JX) := by
    intro S hS
    obtain ⟨R, hRV, hRη, hRS, hpull⟩ := hpt S hS
    obtain ⟨-, g, hg⟩ := σ.snc R hRV
    have hgR : g ∈ R := by
      apply OpenSubspaceTransport.pullback_subset hI FY.var FY.idl R
      rw [hg]; exact Submodule.subset_span rfl
    obtain ⟨g', hg'⟩ := exists_spanIn_image_eq_singleton e.ρ hRη hRS hgR
    have hpr : IsPrincipalAt (pullback F.X F.π) S := ⟨g', by rw [hpull, hg]; exact hg'⟩
    have h1 : S ∈ normalizedBlowup (normalizedBlowup F.X JX) (pullback F.X F.π) := (hN.of_princ hvar.1 hidlπ (hop.1 hS)).2 hpr
    have hmul := hN2.mul F.var hJX.1 F.idl
    have hmul' := hN2.mul F.var F.idl hJX.1
    rw [← hmul.1, hmul.2, hmul'.1] at h1
    exact h1
  have hsp : mapPointSpace base (normalizedBlowup F.X F.π) = F0.X := by
    ext R; show mapSubalgebra base.symm R ∈ normalizedBlowup F.X F.π ↔ R ∈ F0.X
    rw [hX0, comap_eq_mapSubalgebra_symm]
  refine ⟨normalizedBlowup F0.X (mapIdealSheaf base (pullback F.X JX)),
    ⟨mapIdealSheaf base (pullback F.X JX), isAdmissibleIdeal_mapIdealSheaf hB hI base F0 hX0 hπ0 hJ1.1 hJ1.2.2, rfl⟩, ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosureEquiv.normalizedClosure_comp_algEquiv hB]
  refine ⟨fun S0 hS0 => ?_, fun S0 hS0 => ?_⟩
  · have := mapSubalgebra_mem_normalizedBlowup base hB (hsub hS0)
    rwa [mapSubalgebra_mapSubalgebra_symm, hsp] at this
  · obtain ⟨A, hA, hRA, hAN⟩ := hop.2 _ hS0
    refine ⟨mapSubalgebra base A, isNormalAffineChart_mapSubalgebra base hB hA, (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.OpenSubspaceTransport.mem_spec_mapSubalgebra_iff hB base).2 hRA, fun R' hR' => ?_⟩
    exact hAN ((Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.OpenSubspaceTransport.mem_spec_mapSubalgebra_iff hB base).1 hR')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
