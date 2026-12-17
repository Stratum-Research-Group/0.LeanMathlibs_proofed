import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.RealizableDivisorNormalizationOfClosureModel
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

namespace IntegrallyClosedPointOfNormal

theorem isIntegrallyClosed_point_of_isNormalScheme {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)
    (h : Desingularization.LogResolution.ExistenceOfResolution.IsNormalScheme S) (x : S) : IsIntegrallyClosed (M.point x) :=
  (stalkRegularityIffImage k K S M x).2.mp (h x).2

end IntegrallyClosedPointOfNormal

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.NormalSchemeOfIntegrallyClosed Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.IntegrallyClosedPointOfNormal in
theorem realizableDivisorNormalization_of_integrallyClosed (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))] (hM : ExistsNormalSchemeOfBlowupModel p)
    (hC : ExistsClosureModelOfIntegrallyClosed (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) (hN : ExistsNormalizationModel (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))
    (hNr : NormalizationClosureEqNormalizedClosure (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) (hPV : PullbackPullbackAlongEq (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))
    (hP : IdealOfSheafComapEqPullback (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) : RealizableDivisorNormalization p := by
  intro K _ _ F hF W hW O hO _ KH _ _ ρ hρ FH hFH
  obtain ⟨hX, hπ, -⟩ := hFH
  have hfn := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.finiteNormalization p
  have hWvar : IsNormalVariety W := by
    obtain ⟨J, hJ, rfl⟩ := hW
    exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms.normalizedBlowupIsNormalVariety _ hfn K 0 F F.X J F.var F.inv hJ.1 hJ.2.1).1
  have hπW : IsCoherentIdeal W (pullback F.X F.π) :=
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms.pullbackToOpenIsAdmissibleIdeal _ hfn K 0 F W W F.π hW (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.BlowupModelProperties.isOpenSubspace_self_of_isNormalVariety hWvar)
      ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms.blowupModelProperties _ hfn).self F).2).1
  obtain ⟨S, _, M, Iπ, hnorm, rfl, hI⟩ := hM K F hF W hW
  obtain ⟨x, rfl⟩ := hO
  have hI' : ∀ R ∈ M.pointSpace, M.idealOfSheaf Iπ R = pullback F.X F.π R := by
    rintro R ⟨z, rfl⟩; exact hI z
  obtain ⟨Y, _, ι, MY, -, -, hYs, -, hYi⟩ := hC K S M (isIntegrallyClosed_point_of_isNormalScheme M hnorm) x KH ρ hρ
  obtain ⟨Y', _, M', n, -, hcomp, hs', hdom, hic, -, -⟩ := hN KH Y MY
  have hsp : M'.pointSpace = FH.X := by
    rw [hs', hYs, hNr K M.pointSpace hWvar (M.point x) ⟨x, rfl⟩ KH ρ hρ, hX]
  refine ⟨Y', inferInstance, M', (Iπ.comap ι).comap n, isNormalScheme_of_isIntegrallyClosed_point M' hic, hsp, fun w => ?_⟩
  have hw : M'.point w ∈ FH.X := hsp ▸ ⟨w, rfl⟩
  rw [hP KH Y Y' MY M' n (Iπ.comap ι) hcomp hdom w, hπ _ hw]
  have h1 : ∀ R ∈ MY.pointSpace, MY.idealOfSheaf (Iπ.comap ι) R = pullbackAlong M.pointSpace (M.point x) ρ (pullback F.X F.π) R := by
    rintro R ⟨y, rfl⟩
    rw [hYi Iπ y]
    exact pullbackAlong_congr hI' _
  rw [pullback_congr h1, hYs]
  exact hPV K M.pointSpace hWvar (M.point x) ⟨x, rfl⟩ KH ρ hρ _ hπW _ (hX ▸ hw)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
