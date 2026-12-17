import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterTransferToTiltOfTubes
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.PullbackProperIdeal
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.NormalizationLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.NormalizedBlowupPullback
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.BlowupLocalRing
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartSection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.CompatibleLocalHom
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DistinctCoordinateContractions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.EmbeddingOfDominatingRing
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.FiniteClosureOfRange
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.FiniteSeparableChart
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.GeneratedSubringValuationBound
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.LocalTiltCorrespondence
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.NonvanishingCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.UniqueEmbedding
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.UniquePrimeOver
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.UntiltNormLink
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CosupportedIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltValuationSubring
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltValuationSubringSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubringDescent
set_option synthInstance.maxHeartbeats 400000
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltValuationSubringDescent_of_chartAxioms (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ]
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ) (hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ)
    (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hIk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties kb)
    (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb) (hPk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties kb) (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart V Λ kb := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb hset hsnc S' _ C' L Lb A' σ' z δ f₀ Del μ h1 h2 h3
  classical
  have hCD : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimes V Λ kb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.centerTransferToTilt_of_tubesChart_conditional V Λ kb hTC hPk hkb hF1
  have hpack := h1.1
  obtain ⟨hpk, hxα⟩ := id hpack
  obtain ⟨-, -, -, -, -, -, -, ⟨algΛ', hftΛ', hΦΛ⟩, hzp, hpz, hFz, -, -, -, hδ, -, -, -, -,
    ⟨hAR, hRbloc, hRbreg, hRbrsp⟩, ⟨hz, hreg, hrsp⟩⟩ := id hpk
  letI := hz
  haveI : IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))) := hreg
  haveI : IsIntegrallyClosed (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))) :=
    _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  set Bz := Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))
  set ψ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z
  have hBz := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isLocalizedQuotientHom_localizedQuotient (C'.equation p) z hFz
  obtain ⟨hz2, hinj2, hsep⟩ := h2.2
  obtain ⟨hιbij, hιbbij, hfin, hCR, hRX, hCRb, hRbX, hred, hRC, hπ, hπb, hMP, hCU, hRW, hRbW⟩ := id hset
  obtain ⟨ιK, hιK⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_fractionFieldHom (LL := FractionRing Bz) hB D hιbij hCR C' L ψ hinj2
  have h0 : ∀ r : Λ, ∃ b : Bz, ιK (algebraMap Λ K r) = algebraMap Bz (FractionRing Bz) b := fun r =>
    ⟨ψ (L.Φ (D.algΛ r)), hιK (algebraMap Λ D.R r) (D.algΛ r) (D.ιΛ r)⟩
  obtain ⟨fo, hTB, hfoR, so, vv, hfo, hfo0, hso, hvso, hT, hR0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.eq_blowupLocalRing V hAC hF1 M hB hV hN hCD F Fb red D T Tb P τP R Rb hset C' L Lb
    A' σ' z δ f₀ hpack h2 h3 hrsp ιK h0 hιK
  have hι : Function.Surjective D.ι := hιbij.2
  set φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localRingHom D C' L ψ ιK h0 hι hιK T fo hTB R hR0 with hφdef
  have hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsCompatibleLocalHom R ιK φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isCompatibleLocalHom_localRingHom D C' L ψ ιK h0 hι hιK T fo hTB R hR0
  have hT0 : ∃ f ∈ T, f ≠ 0 := ⟨fo, hfo, hfo0⟩
  have hWv := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.normalized_blowup_is_variety hB hV hN hCR hT hT0
  obtain ⟨AR, hARc, hARs, -⟩ := hV.pt hWv hRW.1
  obtain ⟨hRl, hRn, hRf, hRnoeth, hRfr, hRic, -⟩ := hB.pt ⟨AR, hARc, hARs⟩
  haveI : IsLocalRing R := hB.loc_iff.1 hRl
  obtain ⟨R₀, hR₀, hdR₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRW.1
  have hDR : D.R ≤ R := fun x hx => hdR₀.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ hx)
  have hone := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.one_not_mem_pullback V hI hP F Fb red D T Tb P τP R Rb hset
  have hrsp' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => ψ (C'.coord (C'.xs.orderEmbOfFin rfl i))) := hrsp
  have hDi : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.HasDistinctCoordinateContractions C' φ ψ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.hasDistinctCoordinateContractions_of_setup V hAC hF1 M hCD hNF hVT hV hset hWv hpk ψ hBz hrsp' ιK hιK φ hφ
  have hblcC := (hN.blc_chart (S := (T : Set K)) (s := fo) hCR T.finite_toSet).1
  have hDG : D.R ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) fo := fun x hx =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.le_normalization _ (Algebra.subset_adjoin (Or.inl hx))
  have hGR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) fo ≤ R := by
    rw [hR0]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.le_localizationAt _ _
  have hRloc : ∀ x ∈ R, ∃ g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) fo, ∃ d ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) fo, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R d ∧ x * d = g := by
    intro x hx
    rw [hR0] at hx ⊢
    obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff _ _ x).1 hx
    exact ⟨a, a.2, b, b.2, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isUnitIn_localizationAt_iff _ _ b).2 hb,
      div_mul_cancel₀ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hb)⟩
  have hπm : ∀ h : ((D.πR : D.R) : K) ∈ R, (⟨_, h⟩ : R) ∈ maximalIdeal R := by
    intro h
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hone
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.pullback_eq_on_normalized_blowup hB hI F.var F.idl hRX hπ hRW.1]
    obtain ⟨u, hu'⟩ := hu.exists_left_inv
    refine Submodule.mem_span_singleton.2 ⟨u, ?_⟩
    have := congrArg (fun r : R => (r : K)) hu'
    simpa [Subalgebra.smul_def] using this
  have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsUniquePrimeOver φ ψ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isUniquePrimeOver_of_setup V hAC hF1 M hCD hNF hVT hset hpk ψ hBz hrsp' ιK hιK φ hφ
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) fo) hblcC.1 hGR hDG hRloc hπm
  have hfs := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.finite_separable_of_chart D hιbij C' L ψ ιK hιK ⟨algΛ', hftΛ', hΦΛ⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_mul_eq_of_isLocalizedQuotientHom hBz) hsep
  have hfg := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_finset_closure_range D C' L ψ ιK hιK R hDR φ hφ.1 algΛ' hftΛ' hΦΛ
  obtain ⟨ξ, hξ, e, he1, he2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_embedding_of_dominates V M hAC hF1 hB hV hI hP hVT F D hCR hRX hπ hWv hRW.1 hR₀ hdR₀ hone
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.isDomain_untiltRing V hξ
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.isAlgClosed_untiltField V hξ hAC
  letI : Algebra K (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) := e.toAlgebra
  have hCy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hξ
  have hVR : ∀ x : R, algebraMap K (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.untiltValuationSubring V hξ := fun x => by
    obtain ⟨y, hy⟩ := (hCy.2.2.2.2.2.2 _).1 (he1 x x.2)
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.mem_untiltValuationSubring_iff V hξ _).2 ⟨y, hy.symm⟩
  have hVm : ∀ x ∈ maximalIdeal R, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.untiltValuationSubring V hξ).valuation (algebraMap K (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) x) < 1 := fun x hx => by
    have hnu : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x : K) := fun h => (mem_maximalIdeal _).1 hx ((hB.isU_iff x).1 h)
    have h2' := he2 x x.2 hnu
    obtain ⟨y, hy⟩ := (hCy.2.2.2.2.2.2 _).1 (he1 x x.2)
    change (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.untiltValuationSubring V hξ).valuation (e x) < 1
    rw [← hy, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.untiltValuationSubring_valuation_lt_one_iff V hξ]
    rw [← hy, hCy.2.2.2.2.2.1] at h2'
    exact h2'
  have hx0 : ∀ i ∈ C'.xs, ψ (C'.coord i) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotient_coord_ne_zero C' z hrsp
  have hxαB : ψ (∏ l, C'.coord l ^ C'.α l) ∈ maximalIdeal Bz := (hBz.2.2.2.1 _).2 hxα
  have hOne := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_unique_embedding V hAC D hιbij C' L z ψ hBz ιK hιK hx0 hxαB h2.1 hξ e
  have hπR : ((D.πR : D.R) : K) ∈ R := hDR (D.πR).2
  have hπ₀ : ∃ w : Bz, IsUnit w ∧ φ ⟨_, hπR⟩ = ψ (∏ l, C'.coord l ^ C'.α l) * w := by
    refine ⟨ψ L.wπ, L.wπ_unit.map ψ, ?_⟩
    apply IsFractionRing.injective Bz (FractionRing Bz)
    rw [hφ.1, ← map_mul, ← L.hπ]
    exact hιK D.πR _ D.hπ
  obtain ⟨hTLD, hRreg, x0, hx0rsp, hx0w, hx0π⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localTiltCorrespondence R C' z ψ hBz ιK φ hφ hU hDi hfs hfg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.untiltValuationSubring V hξ) hVR hVm hOne hrsp ⟨_, hπR⟩ hπ₀
  refine ⟨⟨hπR, hTLD⟩, ?_⟩
  set e' := C'.xs.orderEmbOfFin rfl
  let xb : Fin C'.xs.card → Rb := fun i => ⟨((σ' (C'.coord (e' i)) : A') : Kb), hAR (σ' (C'.coord (e' i))).2⟩
  have hαpos : ∀ l, 1 ≤ C'.α (e' l) := fun l => C'.α_pos _ (Finset.orderEmbOfFin_mem C'.xs rfl l)
  have hpullR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((∏ l, x0 l ^ C'.α (e' l) : R) : K)} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.pullback_eq_on_normalized_blowup hB hI F.var F.idl hRX hπ hRW.1]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.spanIn_eq_of_span_eq ⟨_, hπR⟩ _ hx0π
  obtain ⟨Rb₀, hRb₀, hdRb₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRbW.1
  have hDRb : D.Rb ≤ Rb := fun x hx => hdRb₀.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hRb₀ hx)
  have hπRb : ((D.πRb : D.Rb) : Kb) ∈ Rb := hDRb (D.πRb).2
  have hσπ : ((σ' (L.Φ (∏ i, D.C.coord i ^ D.C.α i)) : A') : Kb) = ((D.πRb : D.Rb) : Kb) :=
    hpk.2.2.2.2.2.2.1 _ _ D.hπb
  have hpullRb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Fb.X Fb.π Rb = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {((∏ l, xb l ^ C'.α (e' l) : Rb) : Kb)} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.pullback_eq_on_normalized_blowup hBk hIk Fb.var Fb.idl hRbX hπb hRbW.1]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.spanIn_eq_of_span_eq ⟨_, hπRb⟩ _ ?_
    have hwu : IsUnit (σ' L.wπ) := L.wπ_unit.map σ'
    obtain ⟨wi, hwi⟩ := hwu.exists_right_inv
    have hu : IsUnit (⟨((σ' L.wπ : A') : Kb), hAR (σ' L.wπ).2⟩ : Rb) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨((wi : A') : Kb), hAR wi.2⟩, Subtype.ext ?_⟩
      have := congrArg (fun a : A' => (a : Kb)) hwi
      simpa using this
    have heq : (⟨_, hπRb⟩ : Rb) = (∏ l, xb l ^ C'.α (e' l)) * ⟨((σ' L.wπ : A') : Kb), hAR (σ' L.wπ).2⟩ := by
      apply Subtype.ext
      rw [← hσπ, L.hπ, map_mul, map_prod]
      simp only [map_pow]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.prod_pow_eq_prod_orderEmbOfFin C'.xs (fun l => σ' (C'.coord l)) C'.α C'.α_zero]
      simp [xb, e']
    rw [heq]
    exact Ideal.span_singleton_mul_right_unit hu _
  refine ⟨inferInstance, hRbloc, C'.xs.card, x0, xb, fun l => C'.α (e' l), hRreg, hRbreg, hx0rsp, hRbrsp, hαpos,
    hpullR, hpullRb, ?_⟩
  intro P' τP' R' Rb' hCU' hU' hT' hRR l
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltNorm_link V hAC hTC hB F Fb red D T Tb P τP R Rb hset C' L Lb A' σ' z δ f₀ Del μ h1 ιK h0 hι hιK φ hφ hT
    fo hTB hfoR so hso vv hvso hR0 x0 hx0w P' τP' R' Rb' hCU' hU' hT' hRR l

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubringDescent
