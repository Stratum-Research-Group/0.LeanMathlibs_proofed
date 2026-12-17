import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocusAffine
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCoverComap
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.PrincipalChartCover
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_principal_chart_cover {X W : Scheme.{u}} [IsNoetherian X] (π : W ⟶ X) (I : X.IdealSheafData)
    (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I) (U : X.affineOpens) :
    ∃ (G : Finset Γ(X, U.1)) (O : Γ(X, U.1) → W.Opens),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.IsPrincipalChartCover (π ⁻¹ᵁ U.1) (π.app U.1).hom (I.ideal U) G O := by
  have hEC := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup hN
  obtain ⟨B, b, ν, hb, rfl, hfin, -, -⟩ := hN
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨G, hG⟩ : (I.ideal U).FG := IsNoetherian.noetherian (I.ideal U)
  exact ⟨G, _, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.isPrincipalChartCover_generatorLocus hEC (fun V h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.comap_ideal_eq_map_restrict_app _ I U V h) hG
    (fun a ha => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.isAffineOpen_generatorLocus U ν b I hb hEC (hG ▸ Ideal.subset_span ha))⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.PrincipalChartCover
