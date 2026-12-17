import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LocalToricFormAtBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LocallyToricChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ToricExtensionLocalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LogCoordinatesUnit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentIntegrallyClosed
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AdjoinInverseIntegral
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ConvexDualityForFaces
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.StarBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceIdealPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerFacets
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SubalgebraEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SpanInUnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDualityOfFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LogBlowupLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm
universe u

section
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_comapBase_of_mem_cube [FaithfulSMul k K] {K' : Type u} [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K']
    [FaithfulSMul k K'] (hB : ChartAxioms k) {U W : PointSpace k K} (hUW : U ⊆ W) (hW : IsNormalVariety W) {π : IdealSheaf k K}
    {c₀ : ℕ} {μ : K'} {R₁ : Subalgebra k K'} (hR₁ : R₁ ∈ cube U π c₀ μ) {W' : Subalgebra k K'}
    (hW' : ∀ x : K', x ∈ W' ∨ x⁻¹ ∈ W') (hd' : Dominates W' R₁) {z : Subalgebra k K} (hz : z ∈ U)
    (hdz : Dominates (comapBase (K := K) W') z) : Dominates (comapBase (K := K) R₁) z := by
  obtain ⟨⟨R₂, ⟨A₂, hA₂, hA₂U, hR₂⟩, -, -, -, -, -, -, hdom⟩, -⟩ := hR₁
  have hloc₂ : IsLocalSubalgebra R₂ := (hB.spec_iff.1 hR₂).1
  have hA₂R : A₂ ≤ comapBase (K := K) R₂ := fun a ha =>
    RadiusTorsor.le_of_mem_spec hR₂ (CubeVariety.mapToExtensionField_le_adjoinElement A₂ μ (CubeVariety.algebraMap_mem_mapToExtensionField ha))
  obtain ⟨z₀, ⟨hz₀, hdz₀⟩, -⟩ := hB.centre (LaurentAdjoin.isLocalSubalgebra_comapBase hloc₂) hA₂R
  have hO₁ : Dominates (comapBase (K := K) W') (comapBase R₁) := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.dominates_comapBase hd'
  have h12 : Dominates (comapBase (K := K) R₁) (comapBase R₂) := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.dominates_comapBase hdom
  have h1z₀ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.dominates_trans h12 hdz₀
  have : z = z₀ := hW.2 z (hUW hz) z₀ (hUW (hA₂U hz₀)) _ (mem_or_inv_mem_comapBase hW') hdz (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.dominates_trans hO₁ h1z₀)
  rw [this]; exact h1z₀
end

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mm : ℕ} {s : Fin e → k}
  {tt : Fin mm → k} {φ : k →+* k}
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ}

theorem cubeChartPointIsLocallyToric_of_isAdmissibleBase [FaithfulSMul k K] (hB : FrobeniusLiftBase k p κ red s tt φ) (hTor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties k tt)
    (hCB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.CubeChartIsLocalToricFormAtBoundary k tt) (hOK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase k p tt B) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocallyToricChartPoints.CubeChartPointIsLocallyToric V tt T i := by
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isDomain_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isNoetherianRing_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.charZero_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.fact_normalizationFinite_of_frobeniusLiftBase hB
  intro U hU z hz R₁ hR₁ W' hval hd' hdz
  have : FaithfulSMul k (T.Kf (i+1)) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have : FaithfulSMul k (T.Kf (i+2)) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have hB0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms k
  have hGr := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.gradingProperties k
  have hV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.varietyProperties k
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties k
  have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.normalizedBlowupProperties k
  have hsc1 : BoundaryContainsParameters (T.X' (i+1)).F tt :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.boundaryContainsParameters_frameOverBase hB0 B.F hOK.2.1 (T.X' (i+1))
  obtain ⟨htr, hadj, hXc, hπc, -⟩ := T.isCubeOf (i+1)
  obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hUW⟩, -, hsnc, -, -⟩ := hU
  obtain ⟨hWvar, hWover, -⟩ := hN.var (T.X' (i+1)).F.var hJ.1
  have hR₁W := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.mem_cube_of_subset_of_dominates hB0 hUW.1 hWvar hR₁ hval hd'
  have hCN := toricExtensionBlowupComm_of_toricExtensionIsVariety k hB0 hV hI hN (toricExtensionIsVariety_of_properties k hB0 hGr hV hI hN) (T.Kf (i+1)) (i+1) (T.X' (i+1)).F 1
    one_pos (T.Kf (i+2)) (T.μ (i+1)) htr hadj J hJ
  have hR₁N : R₁ ∈ normalizedBlowup (cube (T.X' (i+1)).F.X (T.X' (i+1)).F.π 1 (T.μ (i+1))) (pullToExtension (T.X' (i+1)).F.X J) := by
    rw [hCN]; exact hR₁W
  obtain ⟨R₃, hR₃, -, -, -, -, -, -, hd₃⟩ := id hR₁N
  have hR₃X : R₃ ∈ (T.X' (i+2)).F.X := by rw [hXc]; exact hR₃
  have hdomz := dominates_comapBase_of_mem_cube hB0 hUW.1 hWvar hR₁ hval hd' hz hdz
  obtain ⟨⟨C, -⟩, g, hg⟩ := hsnc z hz
  have hzW := hUW.1 hz
  obtain ⟨hpt, hspec, hπR₁⟩ := toricExtensionBlowupPointMemChart k hB0 hGr hV hI hN (T.Kf (i+1)) (i+1) (T.X' (i+1)).F 1 one_pos
    (T.Kf (i+2)) (T.μ (i+1)) htr hadj J hJ z hzW g hg R₁ hR₁N hdomz
  have hGood := hTor.isLogRegular_cube (T.Kf (i+1)) (i+1) (T.X' (i+1)).F hsc1 1 one_pos (T.Kf (i+2)) (T.μ (i+1)) htr hadj J hJ z
    hzW ⟨C⟩ ⟨g, hg⟩ R₁ hR₁N hdomz
  have hpiXc : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F R₁ =
      pullback (cube (T.X' (i+1)).F.X (T.X' (i+1)).F.π 1 (T.μ (i+1))) (pullToExtension (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R₁ := by
    show pullback (T.X' (i+2)).F.X (T.X' (i+2)).F.π R₁ = _
    unfold pullback
    congr 2
    ext f
    constructor
    · rintro ⟨R, hR, hd, hf⟩
      refine ⟨R, hXc ▸ hR, hd, ?_⟩
      rw [← hπc R hR]; exact hf
    · rintro ⟨R, hR, hd, hf⟩
      have hR' : R ∈ (T.X' (i+2)).F.X := by rw [hXc]; exact hR
      exact ⟨R, hR', hd, by rw [hπc R hR']; exact hf⟩
  have hπ' := hpiXc.trans hπR₁
  have hGood' : IsLogRegular (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) R₁ := by unfold IsLogRegular; rw [hpiXc]; exact hGood
  have hXX : IsOpenSubspace (T.X' (i+1)).F.X (T.X' (i+1)).F.X := ⟨subset_rfl, fun _ hR => hV.pt (T.X' (i+1)).F.var hR⟩
  have hπR : ∀ R ∈ (T.X' (i+1)).F.X, (T.X' (i+1)).F.π R ⊆ R := fun R hR =>
    (hI.at_pt hXX (T.X' (i+1)).F.idl hR).1
  have hgz : g ∈ z := by
    have : g ∈ pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π z := by
      show g ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1)) z
      rw [hg]; exact Submodule.subset_span rfl
    exact RadiusTorsor.pullback_subset_of_forall hπR z this
  by_cases hgU : IsUnitIn z g
  · obtain ⟨h1, h2⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.isLocalToricForm_toricExtensionLocalChart_of_isUnitIn k hB0 hpt hgz hgU htr hadj hspec hdomz
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) hπ'
    exact ⟨h1, hGood', ⟨R₃, hR₃X, hd₃⟩, h2⟩
  · have hpg : ((T.X' (i+1)).F.p : T.Kf (i+1)) ∈ spanIn z {g} := by
      rw [← hg]
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd₀⟩ := hzW
      exact Submodule.subset_span ⟨R₀, hR₀, hd₀, (T.X' (i+1)).F.pπ R₀ hR₀⟩
    have htg : ∀ l, algebraMap k (T.Kf (i+1)) (tt l) ∈ spanIn z {g} := by
      intro l
      rw [← hg]
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd₀⟩ := hzW
      exact Submodule.subset_span ⟨R₀, hR₀, hd₀, hsc1 R₀ hR₀ l⟩
    have C' : LogCoordinates z (spanIn z {g}) := hg ▸ C
    obtain ⟨h1, h2⟩ := hCB (T.Kf (i+1)) z g 1 (T.X' (i+1)).F.p (T.X' (i+1)).F.p_prime
      (T.X' (i+1)).F.p_nonunit hpt hgz hpg htg one_pos ⟨C'⟩ hgU (T.Kf (i+2)) (T.μ (i+1)) htr hadj R₁ hspec hdomz
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) hg (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) hπ'
    exact ⟨h1, hGood', ⟨R₃, hR₃X, hd₃⟩, h2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocalToricForm
