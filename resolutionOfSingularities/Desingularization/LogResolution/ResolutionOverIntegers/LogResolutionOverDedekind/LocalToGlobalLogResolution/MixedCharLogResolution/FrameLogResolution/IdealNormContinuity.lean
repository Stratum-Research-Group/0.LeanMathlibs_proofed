import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TiltChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentRestrictionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ResiduePreimage Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field KH] [Algebra k KH]
  {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem exists_dominates_residueSubalgebra_of_mem_normalizedClosure (hρ : IsResidueMap O ρ) {W : PointSpace k K} {S0 : Subalgebra k KH} (hS0 : S0 ∈ normalizedClosure W O ρ) :
    ∃ R1 ∈ W, R1 ≤ O ∧ Dominates S0 (residueSubalgebra O ρ R1) := by
  obtain ⟨chart, -, hA0W, hA0O, Q0, hQ0, rfl⟩ := hS0
  have hAB : residueSubalgebra O ρ chart ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ chart) := fun x hx =>
    Algebra.subset_adjoin (isIntegral_algebraMap (R := ↥(residueSubalgebra O ρ chart)) (A := KH) (x := ⟨x, hx⟩))
  obtain ⟨P1, hP1, hR1O, -, hdom1, -⟩ := exists_isPrime_dominates_residueSubalgebra_localizationAt hρ hA0O (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.isUnit_or_isUnit_one_sub_of_mem_localization hQ0)
    (hAB.trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization _ Q0))
  exact ⟨_, hA0W ⟨P1, hP1, rfl⟩, hR1O, hdom1⟩

end

theorem continuous_idealNorm {k L : Type u} [CommRing k] [Field L] [Algebra k L] {j : ℕ} (F : EquivariantBoundaryVariety k L j) {J : IdealSheaf k L}
    (hJ : IsCoherentIdeal F.X J) (hc : IsCosupportedIn F.X J F.π) : @Continuous _ _ F.topology _ (idealNorm F.X J) := by
  unfold EquivariantBoundaryVariety.topology
  exact continuous_iInf_dom (i := ⟨J, hJ, hc⟩) continuous_induced_dom

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem isTubeNeighborhood_componentPart (hN : ResidueImageIntegrallyClosedOffBoundary.{u} p) (hQ : PullbackAlongIsCoherentCosupported.{u} p) {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) (hF : IsAdmissibleFrame p true F) {m : ℕ}
    (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (hD : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D) (hDS : IsFiberSaturated F D)
    {W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hW : F.IsBlowupModel W) {O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hOD : O ∈ D 0)
    {KH : Type u} [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] {ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH}
    (hρ : IsResidueMap O ρ) {FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0} (hFH : IsComponentFrame F W O ρ FH) {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hVW : IsOpenSubspace V W) (hNV : ∀ R ∈ V, R ≤ O → IsNormal (residueSubalgebra O ρ R)) (C : Set (LocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K))
    (hC : IsTubeNeighborhood F V C) : IsTubeNeighborhood FH (componentPart O ρ V) {w' | w' ∈ FH.normSphere ∧ ∃ w ∈ C, PointOverResidue O ρ w w'} := by
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p
  have hPt := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.valuativePointProperties p
  obtain ⟨hWv, -, -, -, -, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var hW
  have hOv : IsValuationSubalgebra O := ((hD.1 0).2 O hOD).2.1.1
  have hmap := existsPointOverResidue_of_residueImageIntegrallyClosedOffBoundary p hN K F hF D hD hDS W hW O hOD KH ρ hρ FH hFH
  choose Φ hΦL hΦo hΦn hΦc using hmap
  obtain ⟨hCL, U, hU, hCU, hUt⟩ := hC
  let g : {w' // w' ∈ FH.normSphere} → LocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K := fun w' => Φ w'.1 w'.2
  let tH : TopologicalSpace (LocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH) := FH.topology
  have hg : @Continuous _ _ _ F.topology g := by
    show @Continuous _ _ _ (⨅ J : {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K // IsCoherentIdeal F.X J ∧ IsCosupportedIn F.X J F.π},
      TopologicalSpace.induced (idealNorm F.X J.1) inferInstance) g
    refine continuous_iInf_rng.2 fun J => continuous_induced_rng.2 ?_
    obtain ⟨J, hJi, hJc⟩ := J
    have hJQ : F.IsAdmissibleIdeal F.X J := ⟨hJi, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizationAtCenters.isHomogeneousIdeal_zero F.G hJi, fun R hR => by
      rw [hI.pull_self F.var F.idl hR]; exact hJc R hR⟩
    obtain ⟨hJ'i, hJ'c⟩ := hQ K F hF D hD W hW O hOD KH ρ hρ FH hFH J hJi hJc
    have e : (idealNorm F.X J) ∘ g = (idealNorm FH.X (pullbackAlong W O ρ (pullback F.X J))) ∘ Subtype.val :=
      funext fun w' => hΦn w'.1 w'.2 J hJQ
    rw [e]
    exact (continuous_idealNorm FH hJ'i hJ'c).comp continuous_subtype_val
  have hpre := @Continuous.isOpen_preimage _ _ _ F.topology g hg U hU
  obtain ⟨U'', hU'', hpe⟩ := isOpen_induced_iff.1 hpre
  refine ⟨fun w' hw' => hw'.1, U'', hU'', ?_, ?_⟩
  · rintro w' ⟨hL, w, hwC, hov⟩
    have hΦw : Φ w' hL = w :=
      eq_of_pointOverResidue hρ hOv F.var (hPt.loc w') (hΦL w' hL).1.1 (hCL hwC).1.1 (hΦo w' hL) hov
    have h2 : (⟨w', hL⟩ : {w' // w' ∈ FH.normSphere}) ∈ g ⁻¹' U := by
      show Φ w' hL ∈ U; rw [hΦw]; exact hCU hwC
    rw [← hpe] at h2; exact h2
  · rintro w' ⟨hwU, hL⟩
    have h1 : (⟨w', hL⟩ : {w' // w' ∈ FH.normSphere}) ∈ Subtype.val ⁻¹' U'' := hwU
    rw [hpe] at h1
    obtain ⟨-, -, R, hRV, hcR⟩ := hUt ⟨h1, hΦL w' hL⟩
    have hL' := hL
    obtain ⟨⟨hwX, hw1, S0, hS0, hc0⟩, -⟩ := hL'
    have hS0' : S0 ∈ normalizedClosure W O ρ := by rw [← hFH.1]; exact hS0
    obtain ⟨R1, hR1W, hR1O, hdom1⟩ := exists_dominates_residueSubalgebra_of_mem_normalizedClosure hρ hS0'
    have hc1 := hΦc w' hL R1 hR1W hR1O S0 hS0 hdom1 hc0
    have hRR : R = R1 := hPt.cen_uniq hWv (hVW.1 hRV) hR1W hcR hc1
    subst hRR
    have hSX : residueSubalgebra O ρ R ∈ FH.X := by
      rw [hFH.1]; exact residueSubalgebra_mem_normalizedClosure hρ hWv (hVW.1 hRV) hR1O (hNV R hRV hR1O)
    have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isLocalRing_of_isLocalSubalgebra (hPt.cen_loc hc0)
    obtain ⟨V', hV', hV'd⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuationDomination.exists_valuation_subalgebra_dominates S0
    have hSeq : S0 = residueSubalgebra O ρ R := FH.var.2 S0 hS0 _ hSX V' hV' hV'd (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuationDomination.dominates_trans hV'd hdom1)
    exact ⟨hwX, hw1, S0, ⟨R, hRV, hR1O, hSeq⟩, hc0⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
