import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.RadiusTorsorFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SeminormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MixedCharacteristicBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BallSeminormValues
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialOnTorsorResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.PerfectValuationWithBigResidue
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.WideWindowMonomiality
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses)
universe u

theorem existsNextFrameWithOrder_of_wideWindow (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hOrd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.IdealMonomialOnTorsorResolutionOfWideWindow Λ p κ red s t φ) (hWin : TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ) (hI : IdealSheafProperties Λ)
    (hM : ModelProperties Λ) (hV : VarietyProperties Λ) (hBa : ChartAxioms Λ) (hNF : NormalizationFinite Λ) (hTT : RadiusTorsorRestrictMemSpecOfMemChart Λ)
    (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame Λ t) (hOf : SeminormPointLiftsToUntiltPoint Λ t κ p) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ExistsNextFrameWithOrder Λ p κ red s t φ := by
  intro hW j H N r₀ M' htr hr hqp hsnc fI hfI hfinv hfgen CW hCW
  have := hW.isDomain
  have := hW.charZero
  have hop := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower.isOpenSubspace_self hV H.F.var
  have hP : ∀ R ∈ H.F.X, IsPrincipalAt H.F.π R := fun R hR => by
    obtain ⟨g, hg⟩ := (hsnc R hR).2
    exact ⟨g, by rw [← hI.pull_self H.F.var H.F.idl hR]; exact hg⟩
  have hr0 : 0 < r₀ := by omega
  obtain ⟨F', htor, hhyp, htube, hpts⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BallSeminorm.exists_isRadiusTorsorFrame hI hM hV hR hBa hNF hTT H.F H.boundaryContainsParameters hP hr0
  have hfa : FaithfulSMul Λ (RatFunc H.K) := CubeExtension.faithfulSMul_extensionField (K := H.K)
  have hpH : H.F.p = p := H.pe
  have hpp : F'.p = p := htor.2.2.2.2.1.trans hpH
  have hsc' : BoundaryContainsParameters F' t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_of_isRadiusTorsorFrame H.boundaryContainsParameters htor
  let Hp : BundledBoundaryVariety Λ p t (j + 1) := { K := RatFunc H.K, F := F', pe := hpp, boundaryContainsParameters := hsc' }
  obtain ⟨O, _, _, _, Vp, hAC, hF1, hbig⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.existsPerfectValuationWithBigResidue Λ p κ
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hsubp : ∀ R ∈ F'.X, F'.π R ⊆ R := fun R hR => (hI.at_pt (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower.isOpenSubspace_self hV F'.var) F'.idl hR).1
  have hBig : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints Vp t Hp.F := fun w hw => by
    obtain ⟨⟨-, -, R, hR, hc⟩, hlt⟩ := id hw
    refine hOf Hp.K O Vp hAC hF1 (j + 1) Hp.F hpp w hw.1 ?_ (fun i => ?_)
    · have := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.WittVectorExtension.toFun_prime_lt_one F' hsubp hw; rwa [hpp] at this
    · exact lt_of_le_of_lt (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.WittVectorExtension.toFun_le_idealNorm_of_mem F' hsubp hR hc (hsc' R hR i)) hlt
  have htrd : 4 * (Algebra.trdeg Λ Hp.K + m + e + 1) + 1 ≤ (r₀ : Cardinal) := by
    change 4 * (Algebra.trdeg Λ (RatFunc H.K) + m + e + 1) + 1 ≤ (r₀ : Cardinal)
    rw [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.WittVectorExtension.trdeg_ratFunc, htr]
    exact_mod_cast (by omega : 4 * (N + 1 + m + e + 1) + 1 ≤ r₀)
  have hfgen' : ∀ R ∈ H.F.X, ∃ f ∈ R, f ≠ 0 ∧ fI R = spanIn R {f} := fun R hR => by
    obtain ⟨g, hg0, hg⟩ := hfgen R hR
    exact ⟨g, (hI.at_pt hop hfI hR).1 (by rw [hg]; exact Submodule.subset_span rfl), hg0, hg⟩
  obtain ⟨JJ, hJJ, hsncJ, hord⟩ := hOrd hW j H Hp RatFunc.X r₀ O Vp fI hpH hsnc hP hqp htor hhyp htrd
    hAC hF1 hCy hbig hBig hWin hfI hfinv hfgen' M'
  refine ⟨Hp, inferInstance, inferInstance, RatFunc.X, htor, hhyp, JJ, hJJ, hsncJ, ?_⟩
  intro wH hwH wHp hRp hres hrad x hx hcx
  obtain ⟨⟨hR1, hone, hcen, hvan, hell⟩, hlt⟩ := hCW wH hwH
  have hwHt : wH ∈ H.F.tube H.F.X := ⟨hR1, hone, hcen⟩
  have hwHpt : wHp ∈ Hp.F.tube Hp.F.X :=
    (htube wHp).2 ⟨hRp, wH, hres, hwHt, by rw [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.WittVectorExtension.idealNorm_unitIdeal hcen, mul_one]; exact hrad⟩
  have hinp : idealNorm Hp.F.X Hp.F.π wHp = idealNorm H.F.X H.F.π wH :=
    Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.WittVectorExtension.idealNorm_eq_of_boundaryIdeal_eq_pullToExtension hI H.F F' htor.2.2.2.1 hpts hwHpt.2.2 hres
  obtain ⟨P', hP'⟩ := hBig wHp ⟨hwHpt, by rw [hinp]; exact hlt⟩
  set P := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BallSeminorm.restrict (IsScalarTower.toAlgHom Λ H.K Hp.K) P' with hPdef
  have hPo : P.LiesOver wH := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BallSeminorm.restrict_liesOver hP' hres
  have hPz : P ∈ boundaryPoints H.F H.F.X := by
    obtain ⟨R, hR, hc⟩ := hcen
    have hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm H.F.X H.F.π P < 1 := by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.untiltIdealNorm_eq_idealNorm hPo]; exact hlt
    exact ⟨⟨hPo.1 ▸ hR1, hPo.1 ▸ hone, ⟨R, hR, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hPo).2 hc⟩, hu⟩, hu⟩
  have hP'z : P' ∈ boundaryPoints Hp.F Hp.F.X := by
    obtain ⟨hR1', hone', R, hR, hc⟩ := hwHpt
    have hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Hp.F.X Hp.F.π P' < 1 := by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.untiltIdealNorm_eq_idealNorm hP', hinp]; exact hlt
    exact ⟨⟨hP'.1 ▸ hR1', hP'.1 ▸ hone', ⟨R, hR, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hP').2 hc⟩, hu⟩, hu⟩
  have h0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm H.F.X fI P = 0 := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.untiltIdealNorm_eq_idealNorm hPo]
    refine le_antisymm (Real.sSup_le ?_ le_rfl) (Real.sSup_nonneg ?_)
    · rintro x ⟨R, hR, hc, f, hf, rfl⟩
      have hfw : f ∈ fI wH.R := by
        rw [hI.gen H.F.var hfI hR hR1 hc.1]; exact Submodule.subset_span hf
      exact le_of_eq (hvan f hfw)
    · rintro x ⟨R, hR, hc, f, hf, rfl⟩
      exact wH.nonneg f
  have hgrow : IdealNormGrowsLinearlyOnBalls (pullback H.F.X H.F.π) H.F.X fI P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm H.F.X H.F.π P ^ M') := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.untiltIdealNorm_eq_idealNorm hPo H.F.X H.F.π]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BallSeminorm.idealNormGrowsLinearlyOnBalls_of_ballGrowthGe (fun R hR => (hI.pull_self H.F.var H.F.idl hR).symm)
      (fun R hR => (hI.at_pt hop hfI hR).1) h0 (hell O Vp ⟨hAC, hF1, hCy, hbig⟩ P hPo)
  have hrad' : P'.seminorm RatFunc.X ^ r₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm H.F.X H.F.π P := by
    rw [← hP'.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.untiltIdealNorm_eq_idealNorm hPo]; exact hrad
  obtain ⟨mm, f', hm, hf', heq, hL, hv⟩ :=
    hord P hPz hgrow P' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BallSeminorm.untiltRestrictsTo_restrict _ P') hP'z hrad' x hx
      ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hP' (R := x)).2 hcx)
  exact ⟨mm, f', hm, hf', heq, hL, by rw [hP'.2]; exact hv⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
