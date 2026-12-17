import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.DistancePreservation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.UntiltNormMatchingUpward
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalQuotientDescent
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPointAtPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.BlowupCenter
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.BlowupLocalRingInLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartKernel
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartSection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.NonvanishingCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.QuotientToUntilt
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ValuationOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.BlowupLocalRing
set_option synthInstance.maxHeartbeats 400000
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isUnitIn_blowupLocalRing_iff {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S')
    (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') {B LL : Type u} [CommRing B] [IsDomain B] [IsLocalRing B] [IsIntegrallyClosed B] [Field LL]
    [Algebra B LL] [IsFractionRing B LL]
    (ψ : S' →+* B) (ιK : K →+* LL) (h0 : ∀ r : Λ, ∃ b : B, ιK (algebraMap Λ K r) = algebraMap B LL b)
    (hι : Function.Surjective D.ι)
    (hιK : ∀ (x : D.R) (s : D.S), D.ι x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
    (T : Finset K) (fo : K) (hTB : ∀ f ∈ T, f / fo ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0) {x : K}
    (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing D C' L ψ ιK h0 hι hιK T fo hTB) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing D C' L ψ ιK h0 hι hιK T fo hTB) x ↔
      IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing_le_integralSubalgebra D C' L ψ ιK h0 hι hιK T fo hTB hx⟩) := by
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing_le_integralSubalgebra D C' L ψ ιK h0 hι hιK T fo hTB
  constructor
  · rintro ⟨-, hx0, hinv⟩
    refine isUnit_iff_exists_inv.2 ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨x⁻¹, hle hinv⟩, ?_⟩
    rw [← map_mul, ← map_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0)]
    congr 1; apply Subtype.ext; simp [mul_inv_cancel₀ hx0]
  · intro hu
    obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff _ _ _).1 hx
    have hbS := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.normalizedBlowupChart_le_integralSubalgebra D C' L ψ ιK h0 hι hιK T fo hTB
    have hbu : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hbS b)) := by
      by_contra h; exact hb ((mem_maximalIdeal _).2 h)
    have hb0 : (b : K) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hb
    have hae : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hbS a) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨(a : K) / b, hle hx⟩ * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hbS b) := by
      rw [← map_mul]; congr 1; apply Subtype.ext; simp [div_mul_cancel₀ _ hb0]
    have ha : a ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupCentre D C' L ψ ιK h0 hι hιK T fo hTB := by
      intro h
      have h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hbS a) ∈ maximalIdeal B := h
      rw [hae] at h'
      exact (mem_maximalIdeal _).1 h' (hu.mul hbu)
    have ha0 : (a : K) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem ha
    refine ⟨hx, div_ne_zero ha0 hb0, ?_⟩
    rw [inv_div]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff _ _ _).2 ⟨b, a, ha, rfl⟩

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.eq_blowupLocalRing (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) {Λ K kb Kb : Type u} [CommRing Λ] [Field K]
    [Algebra Λ K] [FaithfulSMul Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ]
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hCD : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimes V Λ kb)
    {jj : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (R : Subalgebra Λ K) (Rb : Subalgebra kb Kb)
    (hset : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsMatchedCenterSetting V F Fb red D T Tb P τP R Rb)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : Kb) (hpack : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltChartPresentationAtBoundary D Tb Rb C' L Lb A' σ' z δ f₀)
    (hS2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartResidueSeparable V D C' L z) (hS3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltGeneratorIsMonomial D T C' L δ)
    [hz : (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))).IsPrime]
    [IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))))]
    [IsIntegrallyClosed (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))))]
    (hrsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => algebraMap _ (Localization.AtPrime
      (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))) (Ideal.Quotient.mk (Ideal.span {C'.equation p})
        (C'.coord (C'.xs.orderEmbOfFin rfl i)))))
    (ιK : K →+* FractionRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))))
    (h0 : ∀ r : Λ, ∃ b : Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))),
      ιK (algebraMap Λ K r) = algebraMap _ _ b)
    (hιK : ∀ (x : D.R) (s : D.S), D.ι x = Ideal.Quotient.mk _ s →
      ιK x = algebraMap _ (FractionRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))))
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z (L.Φ s))) :
    ∃ (fo : K) (hTB : ∀ f ∈ T, f / fo ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0) (hfoR : fo ∈ D.R) (so : D.S) (vv : S'), fo ∈ T ∧ fo ≠ 0 ∧
      D.ι ⟨fo, hfoR⟩ = Ideal.Quotient.mk _ so ∧ L.Φ so * vv - ∏ l, C'.coord l ^ δ l ∈ Ideal.span {C'.equation p} ∧
      (∀ f ∈ T, f ∈ D.R) ∧ R = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing D C' L (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z) ιK h0 hset.1.2 hιK T fo hTB := by
  classical
  set Bz := Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))
  set ψ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z
  haveI : IsDomain Bz := inferInstance
  obtain ⟨hpk, hxα⟩ := hpack
  obtain ⟨-, -, -, -, -, -, -, -, hzp, hpz, hFz, -, -, -, hδ, -, -, -, -, -, -⟩ := id hpk
  have hBz := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isLocalizedQuotientHom_localizedQuotient (C'.equation p) z hFz
  obtain ⟨hψF, -, hunit, hmax, hker⟩ := hBz
  have hxs := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotient_coord_ne_zero C' z hrsp
  obtain ⟨fo, hT, hfo, so, hso, ⟨vv, hvu, hvv⟩, hc⟩ := hS3
  have hι : Function.Surjective D.ι := hset.1.2
  have hspan0 : ∀ y, y ∈ Ideal.span {C'.equation p} → ψ y = 0 := fun y hy => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [map_mul, hψF, mul_zero]
  have hψx : ψ (∏ l, C'.coord l ^ δ l) ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
    by_cases hl : l ∈ C'.xs
    · rw [map_pow]; exact pow_ne_zero _ (hxs l hl)
    · rw [hδ l hl, pow_zero, map_one]; exact one_ne_zero
  have hso2 : ψ (L.Φ so) * ψ vv = ψ (∏ l, C'.coord l ^ δ l) := by
    have := hspan0 _ hvv
    rw [map_sub, map_mul, sub_eq_zero] at this
    exact this
  have hψso : ψ (L.Φ so) ≠ 0 := fun h => hψx (by rw [← hso2, h, zero_mul])
  have hfoR : fo ∈ D.R := hT fo hfo
  have hιfo : ιK fo = algebraMap Bz _ (ψ (L.Φ so)) := hιK ⟨fo, hfoR⟩ so hso
  have hιfo0 : ιK fo ≠ 0 := by
    rw [hιfo]; exact (map_ne_zero_iff _ (IsFractionRing.injective Bz _)).2 hψso
  have hfo0 : fo ≠ 0 := fun h => hιfo0 (by rw [h, map_zero])
  have hTB : ∀ f ∈ T, f / fo ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 := by
    intro f hf
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨f, hT f hf⟩)
    obtain ⟨c, hcc⟩ := hc f hf s hs.symm
    have e := hspan0 _ hcc
    rw [map_sub, map_mul, sub_eq_zero] at e
    refine ⟨ψ c, ?_⟩
    rw [map_div₀, div_eq_iff hιfo0, hιK ⟨f, hT f hf⟩ s hs.symm, hιfo, ← map_mul, e, mul_comm]
  refine ⟨fo, hTB, hfoR, so, vv, hfo, hfo0, hso, hvv, hT, ?_⟩
  obtain ⟨hΛd, -, hΛ0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isDomain_noetherian_charZero_of_localization Λ K M
  have hpK : (p : K) ≠ 0 := by
    have hinj : Function.Injective (algebraMap Λ K) := FaithfulSMul.algebraMap_injective Λ K
    intro h
    have : (p : Λ) = 0 := hinj (by rw [map_natCast, h, map_zero])
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) this
  have hpψ : ψ (p : S') ≠ 0 := by
    obtain ⟨hz', hinj2, -⟩ := hS2.2
    intro h
    have h1 : ψ (L.Φ (p : D.S)) = 0 := by rw [map_natCast]; exact h
    have h2 := (hinj2 (p : D.S)).1 h1
    have h3 : D.ι (p : D.R) = 0 := by
      rw [map_natCast, ← map_natCast (Ideal.Quotient.mk (Ideal.span {D.C.equation p})) p,
        Ideal.Quotient.eq_zero_iff_mem]
      exact h2
    have h4 : (p : D.R) = 0 := hset.1.1 (by rw [h3, map_zero])
    apply hpK
    have := congrArg (fun x : D.R => (x : K)) h4
    simpa using this
  have hq0 : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hle : RingHom.ker ψ ≤ z := fun y hy => (hmax y).1 (by rw [RingHom.mem_ker.1 hy]; exact zero_mem _)
  obtain ⟨j₂, τ₂, hl₂, hd₂, -, hn₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_untilt_point_at_prime V hF1 hAC D.n S' C' z (RingHom.ker ψ) hzp hq0 hle hψF hpz
    (fun h => hpψ h) hxα (fun i hi h => hxs i hi h)
  haveI : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j₂ (C'.equation p))) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V _ hd₂).2.1
  set θ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntilt V C' z hFz j₂ hd₂ hn₂ with hθdef
  have hθ : ∀ y, θ (ψ y) = Ideal.Quotient.mk _ (j₂ y) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntilt_apply V C' z hFz j₂ hd₂ hn₂
  obtain ⟨τ, hL⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.exists_isPointLift_comp V L hl₂
  have hD2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ((j₂.comp L.Φ) (D.C.equation p)) := by
    rw [RingHom.comp_apply, L.map_relation, map_mul]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.isDistinguished_isUnit_mul V (L.v_unit.map j₂) hd₂
  have hΛ : ∀ a : Λ, (j₂.comp L.Φ) (D.algΛ a) = algebraMap Λ (WittVector p O) a := fun a =>
    congrArg (fun f => f a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ringHom_ext_of_localization_int M ((j₂.comp L.Φ).comp D.algΛ) (algebraMap Λ (WittVector p O)))
  obtain ⟨P₂, hP₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsUntiltPointOfChartLift_of_untiltFieldIsValued V Λ K kb Kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) hAC D (j₂.comp L.Φ) τ hΛ hL hD2
  have hfoθ : θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSubalgebra_le_integralSubalgebra D C' L ψ ιK h0 hι hιK) ⟨fo, hfoR⟩)) ≠ 0 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom_chartSubalgebra D C' L ψ ιK h0 hι hιK ⟨fo, hfoR⟩ so hso]
    intro h
    have e := congrArg θ hso2
    rw [map_mul, h, zero_mul, hθ] at e
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltNorm_monomial_ne_zero V C' j₂ τ₂ hl₂ hd₂ δ hδ
    obtain ⟨-, -, -, -, hz0, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd₂
    exact (hz0 _).2 (Ideal.Quotient.eq_zero_iff_mem.1 e.symm)
  obtain ⟨hιbij, hιbbij, hfin, hCR, hRX, hCRb, hRbX, hred, hRC, hπ, hπb, hMP, hCU, hRW, hRbW⟩ := hset
  have hR0W : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing D C' L ψ ιK h0 hι hιK T fo hTB ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K)) := by
    have hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsGeneratedOn D.R (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K)) (T : Set K) := ⟨fun f hf => hT f hf, fun _ _ => rfl⟩
    exact ((hN.charts (hV.spec_var hCR) subset_rfl hG).2
      ⟨fo, hfo, hfo0, ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupCentre D C' L ψ ιK h0 hι hιK T fo hTB, inferInstance, rfl⟩⟩).1
  have hval : ∀ x (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing D C' L ψ ιK h0 hι hιK T fo hTB), x ∈ P₂.R ∧
      P₂.seminorm x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V (j₂ (C'.equation p)) (θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing_le_integralSubalgebra D C' L ψ ιK h0 hι hιK T fo hTB hx⟩)) := fun x hx =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.v_localization_eq_untiltRingNorm V D C' L ψ ιK h0 hι hιK j₂ hd₂ θ hθ P₂ hP₂
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing_le_localization V D C' L ψ ιK h0 hι hιK j₂ θ T fo hTB hB hCR hT hfoR hfoθ hx) _
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  have hcen : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC P₂).IsCentredAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing D C' L ψ ιK h0 hι hιK T fo hTB) := by
    refine ⟨fun x hx => (hval x hx).1, fun f hf => ?_⟩
    change P₂.seminorm f ≤ 1 ∧ (P₂.seminorm f < 1 ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn _ f)
    rw [(hval f hf).2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isUnitIn_blowupLocalRing_iff D C' L ψ ιK h0 hι hιK T fo hTB hf]
    obtain ⟨-, -, -, -, -, hle1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd₂
    refine ⟨?_, ?_⟩
    · have hn1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V (j₂ (C'.equation p)) (θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨f, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing_le_integralSubalgebra D C' L ψ ιK h0 hι hιK T fo hTB hf⟩)) ≤ 1 := by
        unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm; exact hle1 _
      exact_mod_cast hn1
    · have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltRingNorm_localizedQuotientToUntilt_lt_one_iff V C' z hFz j₂ hd₂ hn₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨f, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing_le_integralSubalgebra D C' L ψ ιK h0 hι hιK T fo hTB hf⟩)
      rw [mem_maximalIdeal, mem_nonunits_iff] at e
      exact_mod_cast e
  have hU2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K))) P₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing D C' L ψ ιK h0 hι hιK T fo hTB) :=
    ⟨hR0W, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC P₂, ⟨rfl, fun _ => rfl⟩, hcen⟩
  have key := (hCD hAC K Kb jj F Fb red D T Tb hιbij hιbbij hfin hCR hRX hCRb hRbX hred hRC hπ hπb hMP P τP R Rb
    hCU hRW hRbW S' C' L Lb A' σ' z δ f₀ hpk z j₂ τ₂ P₂ _ hzp hFz hxα hl₂ hd₂ hn₂ hP₂ hU2).1
  exact (key.2 rfl).symm

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.BlowupLocalRing
