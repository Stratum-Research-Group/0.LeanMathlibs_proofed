import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SeminormAsUntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CongruentWittLiftsNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallChartOfChartLiftPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricChartOnRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.NearnessOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointSurjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm (IsLaurentMonomial v_prod_pow_mul_pow_congr v_eq_of_mul_eq)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.CongruentWittLifts (HasCongruentWittLifts hasCongruentWittLifts_add hasCongruentWittLifts_mul hasCongruentWittLifts_inv)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift (untiltFieldNorm_eval_eq_one_of_isUnitIn untiltFieldNorm_eval_le_one_of_isCenter)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

set_option maxHeartbeats 1600000 in
theorem radiusTorsorChartWithLifts_of_radiusTorsorToricChart (h : RadiusTorsorToricChart Λ p κ red s t φ) : RadiusTorsorChartWithLifts Λ p κ red s t φ := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ O _ _ _ Vp hprem hAC V T r₀ mm P P' hV hpr hr0 htors hmI hmInv hmono
    hsnc hP hres hP' hT Q Q' c hres' hsup hcP hcQ cV jP jQ τP τQ hlP hlQ hsc hd
  obtain ⟨⟨-, -, ⟨R', hR', hcen⟩, -⟩, -⟩ := id hP'
  have hCy : UntiltFieldIsValued Vp := hprem.2.2.2.2.1
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  obtain ⟨c'', hR'c, hcoord, ⟨w₁, hw₁U, hw₁⟩, ⟨w₂, hw₂U, hw₂⟩, hloc⟩ := h K K₂ j F F₂ O Vp hprem hAC V T r₀ mm
    P P' hV hpr hr0 htors hmI hmInv hmono hsnc hP hres hP' hT cV jP τP hlP R' hR' hcen
  have hc''A : ∀ a ∈ c''.A, a ∈ R' := by
    obtain ⟨q, -, e⟩ := hR'c
    intro a ha; rw [e]; exact Algebra.subset_adjoin (Or.inl ha)
  obtain ⟨hξP, -, -⟩ := id hres
  obtain ⟨hξQ, -, -⟩ := id hres'
  have hwP : ∀ i, ∃ u : (WittVector p O)ˣ, i ∈ cV.C.xs → jP (cV.C.coord i) = WittVector.teichmuller p (τP i) * u := by
    intro i
    by_cases hi : i ∈ cV.C.xs
    · obtain ⟨w, hw, e⟩ := hlP.2.1.1 i hi
      exact ⟨hw.unit, fun _ => by rw [e, IsUnit.unit_spec]⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose wP hwP' using hwP
  have hwQ : ∀ i, ∃ u : (WittVector p O)ˣ, i ∈ cV.C.xs → jQ (cV.C.coord i) = WittVector.teichmuller p (τQ i) * u := by
    intro i
    by_cases hi : i ∈ cV.C.xs
    · obtain ⟨w, hw, e⟩ := hlQ.2.1.1 i hi
      exact ⟨hw.unit, fun _ => by rw [e, IsUnit.unit_spec]⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose wQ hwQ' using hwQ
  have hxa : untiltNorm Vp P'.ξ (jP (∏ i, cV.C.coord i ^ cV.C.α i)) = Vp.v (∏ i, τP i ^ cV.C.α i) := by
    rw [map_prod]
    simp only [map_pow]
    rw [prod_pow_eq_teichmuller_mul_prod_units cV.C.xs _ τP wP hwP' _ cV.C.α_zero]
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_teichmuller_mul_of_isUnit hN P'.dist _ (Units.isUnit _)
  have hxaQ : untiltNorm Vp Q'.ξ (jQ (∏ i, cV.C.coord i ^ cV.C.α i)) = Vp.v (∏ i, τQ i ^ cV.C.α i) := by
    rw [map_prod]
    simp only [map_pow]
    rw [prod_pow_eq_teichmuller_mul_prod_units cV.C.xs _ τQ wQ hwQ' _ cV.C.α_zero]
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_teichmuller_mul_of_isUnit hN Q'.dist _ (Units.isUnit _)
  have hxa0 : Vp.v (∏ i, τP i ^ cV.C.α i) ≠ 0 := fun h0 => hlP.2.1.2.1 (Vp.eq_zero _ h0)
  obtain ⟨hxR, hxe⟩ := exists_untiltMap_prod_coord_pow_eq_eval hres hlP cV.C.α
  obtain ⟨hxRQ, hxeQ⟩ := exists_untiltMap_prod_coord_pow_eq_eval hres' hlQ cV.C.α
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨hTR, hTe⟩ := hcP
    have hw₂R : w₂ ∈ P'.R := hcen.1 hw₂U.1
    have e1 : P'.η ⟨_, hxR⟩ = P'.η ⟨T, hTR⟩ ^ r₀ * P'.η ⟨w₂, hw₂R⟩ := by
      rw [← map_pow, ← map_mul]
      exact eval_congr P' _ _ hw₂.symm
    rw [hTe, WittVector.teichmuller_zero, map_zero, map_zero, zero_pow (Nat.pos_iff_ne_zero.1 hr0), zero_mul,
      ← hxe] at e1
    have e2 := congrArg (untiltFieldNorm Vp P'.ξ) e1
    rw [untiltFieldNorm_untiltMap P'.dist, hxa, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltFieldNorm_eq_zero_iff P'.dist 0).2 rfl] at e2
    exact hxa0 e2
  have hτ0 : ∀ i ∈ cV.C.xs, τP i ≠ 0 := fun i hi h0 =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.v_ne_zero_of_isLift Vp hlP.2.1 i hi (by rw [h0, map_zero])
  have hτ0Q : ∀ i ∈ cV.C.xs, τQ i ≠ 0 := fun i hi h0 =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.v_ne_zero_of_isLift Vp hlQ.2.1 i hi (by rw [h0, map_zero])
  have DP : MonomialDataAt P' cV.C.xs (chartCoord cV) T (fun i => jP (cV.C.coord i)) τP wP c :=
    { xR := fun i => (exists_untiltMap_chartLift_eq_eval hres hlP (cV.xA i) (cV.C.coord i) (cV.hx i).symm).1
      xe := fun i _ => (exists_untiltMap_chartLift_eq_eval hres hlP (cV.xA i) (cV.C.coord i) (cV.hx i).symm).2
      ew := fun i hi => hwP' i hi
      τ0 := hτ0
      T_mem := hcP.1
      Te := hcP.2.symm
      c0 := hc0 }
  have DQ : MonomialDataAt Q' cV.C.xs (chartCoord cV) T (fun i => jQ (cV.C.coord i)) τQ wQ c :=
    { xR := fun i => (exists_untiltMap_chartLift_eq_eval hres' hlQ (cV.xA i) (cV.C.coord i) (cV.hx i).symm).1
      xe := fun i _ => (exists_untiltMap_chartLift_eq_eval hres' hlQ (cV.xA i) (cV.C.coord i) (cV.hx i).symm).2
      ew := fun i hi => hwQ' i hi
      τ0 := hτ0Q
      T_mem := hcQ.1
      Te := hcQ.2.symm
      c0 := hc0 }
  have hunitQ : ∀ {f : K₂} (hf : f ∈ Q'.R), Q'.η ⟨f, hf⟩ ≠ 0 → f⁻¹ ∈ Q'.R := by
    intro f hf h0
    by_contra hn
    exact h0 ((Q'.ker ⟨f, hf⟩).2 (fun hu => hn hu.2.2))
  have hxinv : ∀ i ∈ cV.C.xs, (chartCoord cV i)⁻¹ ∈ Q'.R := fun i hi => hunitQ _ (eval_x_ne_zero DQ i hi)
  have hTinv : T⁻¹ ∈ Q'.R := hunitQ _ (eval_T_ne_zero DQ)
  have hτv : ∀ i ∈ cV.C.xs, Vp.v (τQ i) = Vp.v (τP i) := fun i hi => valuation_eq_of_chartDistance_lt_one hlP.2.1 hlQ hd i hi
  have hvτ : Vp.v (∏ i, τQ i ^ cV.C.α i) = Vp.v (∏ i, τP i ^ cV.C.α i) := by
    have := v_prod_pow_mul_pow_congr cV.C.xs τP τQ hτv cV.C.α cV.C.α_zero 1 0
    simpa using this
  have hmon : ∀ m ∈ R', ∀ (a : Fin cV.n → ℤ) (b : ℤ), (∀ i, i ∉ cV.C.xs → a i = 0) → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm.IsLaurentMonomial (chartCoord cV) T a b m →
      ∃ (hmP : m ∈ P'.R) (hmQ : m ∈ Q'.R) (zP zQ : O),
        zP * ((∏ i, τP i ^ (-a i).toNat) * c ^ (-b).toNat) = (∏ i, τP i ^ (a i).toNat) * c ^ b.toNat ∧
        zQ * ((∏ i, τQ i ^ (-a i).toNat) * c ^ (-b).toNat) = (∏ i, τQ i ^ (a i).toNat) * c ^ b.toNat ∧
        untiltMap Vp P'.ξ (WittVector.teichmuller p zP * ((∏ i, wP i ^ a i : (WittVector p O)ˣ) : WittVector p O)) =
          P'.η ⟨m, hmP⟩ ∧
        untiltMap Vp Q'.ξ (WittVector.teichmuller p zQ * ((∏ i, wQ i ^ a i : (WittVector p O)ˣ) : WittVector p O)) =
          Q'.η ⟨m, hmQ⟩ ∧
        untiltFieldNorm Vp P'.ξ (P'.η ⟨m, hmP⟩) ≤ 1 ∧ Vp.v zQ = Vp.v zP := by
    intro m hmR a b ha hm
    have hk1 : ∀ i, i ∉ cV.C.xs → (-a i).toNat = 0 := by intro i hi; rw [ha i hi]; rfl
    have hk2 : ∀ i, i ∉ cV.C.xs → (a i).toNat = 0 := by intro i hi; rw [ha i hi]; rfl
    have hmP : m ∈ P'.R := hcen.1 hmR
    have hmQ : m ∈ Q'.R := mem_support_of_isLaurentMonomial DQ hxinv hTinv a ha b hm
    have hn1 : untiltFieldNorm Vp P'.ξ (P'.η ⟨m, hmP⟩) ≤ 1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltFieldNorm_eval_le_one_of_seminorm_le_one hmP (hcen.2 m hmR).1
    have nP := untiltFieldNorm_eval_mul_of_isLaurentMonomial DP a ha b hmP hm
    have nQ := untiltFieldNorm_eval_mul_of_isLaurentMonomial DQ a ha b hmQ hm
    rw [v_prod_pow_mul_pow_congr cV.C.xs τP τQ hτv _ hk1, v_prod_pow_mul_pow_congr cV.C.xs τP τQ hτv _ hk2, ← nP] at nQ
    have hnQ : untiltFieldNorm Vp Q'.ξ (Q'.η ⟨m, hmQ⟩) = untiltFieldNorm Vp P'.ξ (P'.η ⟨m, hmP⟩) :=
      mul_right_cancel₀ (valuation_prod_pow_mul_pow_ne_zero DP _ hk1 _) nQ
    obtain ⟨zP, hzP⟩ := exists_mul_eq_of_untiltFieldNorm_le_one DP a ha b hmP hm hn1
    obtain ⟨zQ, hzQ⟩ := exists_mul_eq_of_untiltFieldNorm_le_one DQ a ha b hmQ hm (by rw [hnQ]; exact hn1)
    refine ⟨hmP, hmQ, zP, zQ, hzP, hzQ, untiltMap_teichmuller_mul_prod_units_eq_eval DP a ha b hmP hm zP hzP, untiltMap_teichmuller_mul_prod_units_eq_eval DQ a ha b hmQ hm zQ hzQ, hn1,
      v_eq_of_mul_eq hzP hzQ (v_prod_pow_mul_pow_congr cV.C.xs τP τQ hτv _ hk1 _ _) (v_prod_pow_mul_pow_congr cV.C.xs τP τQ hτv _ hk2 _ _)
        (valuation_prod_pow_mul_pow_ne_zero DP _ hk1 _)⟩
  obtain ⟨ϖ0, hϖ0, hnear⟩ := hsc
  have hdQ : IsDistinguished Vp (jQ (cV.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp cV.n cV.S cV.C jQ τQ hlQ.2.1
  have hsQ : Ideal.span {jQ (cV.C.definingEquation p)} = Ideal.span {Q'.ξ} := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift.span_definingEquation_eq_span_untiltGenerator hCy hlQ, hξQ]
  have hnearQ : ∀ sS, untiltNorm Vp Q'.ξ (jQ sS - jP sS) ≤ Vp.v ϖ0 := fun sS => by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_congr_of_span_eq Vp hsQ]; exact untiltNorm_sub_le_of_congr_teichmuller hdQ hnear sS
  have hr1 : max (max (Vp.v ϖ0) (untiltNorm Vp Q'.ξ (p : WittVector p O)))
      (max (untiltNorm Vp P'.ξ (p : WittVector p O)) (max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp cV.C jP jQ) (Vp.v (∏ i, τP i ^ cV.C.α i))))
      < 1 :=
    max_lt (max_lt hϖ0 (hN _ Q'.dist).2.2.2.2.2.2.2.2.2.2)
      (max_lt (hN _ P'.dist).2.2.2.2.2.2.2.2.2.2 (max_lt hd hlP.2.1.2.2))
  obtain ⟨ϖ, hϖ1, hrϖ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_lt_one_le_valuation Vp _ hr1
  have hϖ0le : Vp.v ϖ0 ≤ Vp.v ϖ := (le_max_left _ _).trans ((le_max_left _ _).trans hrϖ)
  have hpQ : untiltNorm Vp Q'.ξ (p : WittVector p O) ≤ Vp.v ϖ := (le_max_right _ _).trans ((le_max_left _ _).trans hrϖ)
  have hpP : untiltNorm Vp P'.ξ (p : WittVector p O) ≤ Vp.v ϖ := (le_max_left _ _).trans ((le_max_right _ _).trans hrϖ)
  have hdϖ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp cV.C jP jQ ≤ Vp.v ϖ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hrϖ))
  have hxaϖ : Vp.v (∏ i, τP i ^ cV.C.α i) ≤ Vp.v ϖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hrϖ))
  have hP0 : WittVector.constantCoeff P'.ξ ∈ Ideal.span {ϖ} :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitPartReading.constantCoeff_mem_span_of_mem_span_teichmuller Vp P'.dist ϖ hpP P'.ξ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hQ0 : WittVector.constantCoeff Q'.ξ ∈ Ideal.span {ϖ} :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitPartReading.constantCoeff_mem_span_of_mem_span_teichmuller Vp Q'.dist ϖ hpQ Q'.ξ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hNA : ∀ a : cV.A, HasCongruentWittLifts ϖ P' Q' (algebraMap K K₂ (a : K)) := by
    intro a
    obtain ⟨sS, hs⟩ := Ideal.Quotient.mk_surjective (cV.fch.ι a)
    obtain ⟨h1, e1⟩ := exists_untiltMap_chartLift_eq_eval hres hlP a sS hs
    obtain ⟨h2, e2⟩ := exists_untiltMap_chartLift_eq_eval hres' hlQ a sS hs
    exact hasCongruentWittLifts_of_untiltNorm_sub_le h1 h2 (jP sS) (jQ sS) e1 e2 hpQ ((hnearQ sS).trans hϖ0le)
  have hLaurentMonomial : ∀ m ∈ R', ∀ (a : Fin cV.n → ℤ) (b : ℤ), (∀ i, i ∉ cV.C.xs → a i = 0) → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm.IsLaurentMonomial (chartCoord cV) T a b m →
      HasCongruentWittLifts ϖ P' Q' m := by
    intro m hmR a b ha hm
    obtain ⟨hmP, hmQ, zP, zQ, hzP, hzQ, eP, eQ, -, -⟩ := hmon m hmR a b ha hm
    have hai : ∀ i, a i ≠ 0 → i ∈ cV.C.xs := fun i hai => by
      by_contra hn; exact hai (ha i hn)
    have hcl := RelativeCloseness.close_of_laurentMonomial_eq Q'.dist hd (fun i => jP (cV.C.coord i)) (fun i => jQ (cV.C.coord i))
      (WittVector.teichmuller p c) a b (fun i h0 => hξQ ▸ (isRelativelyClose_coord_and_untiltNorm_pos hlP.2.1 hlQ i (hai i h0)).1)
      (fun i h0 => hξQ ▸ (isRelativelyClose_coord_and_untiltNorm_pos hlP.2.1 hlQ i (hai i h0)).2)
      (isLaurentMonomialEq_teichmuller_mul_prod_units cV.C.xs _ τP wP hwP' a ha b c zP hzP) (isLaurentMonomialEq_teichmuller_mul_prod_units cV.C.xs _ τQ wQ hwQ' a ha b c zQ hzQ)
    unfold RelativeCloseness.IsRelativelyClose at hcl
    refine hasCongruentWittLifts_of_untiltNorm_sub_le hmP hmQ _ _ eP eQ hpQ (hcl.trans ?_)
    exact (mul_le_of_le_one_right zero_le ((hN Q'.ξ Q'.dist).2.2.2.2.2.1 _)).trans hdϖ
  have hNB : ∀ f ∈ localMonomialAlgebra cV T R', HasCongruentWittLifts ϖ P' Q' f := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨a, rfl⟩ | ⟨hmR, a, b, ha, hm⟩
      · exact hNA a
      · exact hLaurentMonomial x hmR a b ha hm
    | algebraMap r =>
      rw [IsScalarTower.algebraMap_apply Λ K K₂ r]
      exact hNA ⟨algebraMap Λ K r, cV.A.algebraMap_mem r⟩
    | add x y _ _ hx hy => exact hasCongruentWittLifts_add hx hy
    | mul x y _ _ hx hy => exact hasCongruentWittLifts_mul hx hy
  have hCongruentWittLifts : ∀ f ∈ c''.A, HasCongruentWittLifts ϖ P' Q' f := by
    intro f hf
    obtain ⟨b, hb, d, hd', hdU, hfd⟩ := hloc f hf
    have hNd := hNB d hd'
    have h1 : d ∈ P'.R := hcen.1 hdU.1
    have i1 : d⁻¹ ∈ P'.R := hcen.1 hdU.2.2
    obtain ⟨i2, n2⟩ := exists_inv_mem_support_of_hasCongruentWittLifts hϖ1 hNd h1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.untiltFieldNorm_eval_eq_one_of_isUnitIn hcen hdU h1)
    have hNi := hasCongruentWittLifts_inv hP0 hQ0 hNd hdU.2.1 i1 i2 (untiltFieldNorm_eval_le_one_of_isCenter hcen hdU.2.2 i1) n2
    have e : f = b * d⁻¹ := by rw [← hfd, mul_assoc, mul_inv_cancel₀ hdU.2.1, mul_one]
    rw [e]; exact hasCongruentWittLifts_mul (hNB b hb) hNi
  have hNR : ∀ f ∈ R', HasCongruentWittLifts ϖ P' Q' f := by
    obtain ⟨q, -, e⟩ := hR'c
    rw [e] at hcen ⊢
    exact hasCongruentWittLifts_of_mem_localizationAt hϖ1 hcen hP0 hQ0 hCongruentWittLifts
  have hcQ' : IsCenter Q' R' := isCenter_of_hasCongruentWittLifts hϖ1 hcen hNR
  have hw₁P : w₁ ∈ P'.R := hcen.1 hw₁U.1
  have hw₁Q : w₁ ∈ Q'.R := hcQ'.1 hw₁U.1
  have hxxR' : ((∏ l, c''.xA l ^ c''.C.α l : c''.A) : K₂) ∈ R' := hc''A _ (Subtype.prop _)
  have nxxP : untiltFieldNorm Vp P'.ξ (P'.η ⟨_, hcen.1 hxxR'⟩) = Vp.v (∏ i, τP i ^ cV.C.α i) := by
    have e3 : P'.η ⟨_, hcen.1 hxxR'⟩ * P'.η ⟨w₁, hw₁P⟩ = P'.η ⟨_, hxR⟩ := by
      rw [← eval_mul P' (hcen.1 hxxR') hw₁P]; exact eval_congr P' _ _ hw₁
    have e4 := congrArg (untiltFieldNorm Vp P'.ξ) e3
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltFieldNorm_mul P'.dist, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.untiltFieldNorm_eval_eq_one_of_isUnitIn hcen hw₁U hw₁P, mul_one, ← hxe, untiltFieldNorm_untiltMap P'.dist, hxa] at e4
    exact e4
  have nxxQ : untiltFieldNorm Vp Q'.ξ (Q'.η ⟨_, hcQ'.1 hxxR'⟩) = Vp.v (∏ i, τP i ^ cV.C.α i) := by
    have e3 : Q'.η ⟨_, hcQ'.1 hxxR'⟩ * Q'.η ⟨w₁, hw₁Q⟩ = Q'.η ⟨_, hxRQ⟩ := by
      rw [← eval_mul Q' (hcQ'.1 hxxR') hw₁Q]; exact eval_congr Q' _ _ hw₁
    have e4 := congrArg (untiltFieldNorm Vp Q'.ξ) e3
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltFieldNorm_mul Q'.dist, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.untiltFieldNorm_eval_eq_one_of_isUnitIn hcQ' hw₁U hw₁Q, mul_one, ← hxeQ, untiltFieldNorm_untiltMap Q'.dist, hxaQ, hvτ] at e4
    exact e4
  have hNAt : NearAt (frameBoundaryIdeal F₂) R' P' Q' := by
    refine nearAt_of_hasCongruentWittLifts hϖ1 hcen hcQ' hP0 hQ0 hNR (c''.pi R' hR'c) ?_ ?_
    · rintro x rfl; exact ⟨hcen.1 hxxR', by rw [nxxP]; exact hxaϖ⟩
    · rintro x rfl; exact ⟨hcQ'.1 hxxR', by rw [nxxQ]; exact hxaϖ⟩
  have hcv : ∀ l, ∃ (y y' : WittVector p O) (z z' : O) (u u' : (WittVector p O)ˣ),
      (∃ h, untiltMap Vp P'.ξ y = P'.η ⟨((c''.xA l : c''.A) : K₂), h⟩) ∧
      (∃ h, untiltMap Vp Q'.ξ y' = Q'.η ⟨((c''.xA l : c''.A) : K₂), h⟩) ∧
      ((∃ (a : Fin cV.n → ℤ) (b : ℤ), (∀ i, i ∉ cV.C.xs → a i = 0) ∧
          RelativeCloseness.IsLaurentMonomialEq (fun i => jP (cV.C.coord i)) (WittVector.teichmuller p c) a b y ∧
          RelativeCloseness.IsLaurentMonomialEq (fun i => jQ (cV.C.coord i)) (WittVector.teichmuller p c) a b y') ∨
        (l ∉ c''.C.xs ∧ ∃ m, m ∉ cV.C.xs ∧ y = jP (cV.C.coord m) ∧ y' = jQ (cV.C.coord m))) ∧
      (l ∈ c''.C.xs → y = WittVector.teichmuller p z * u ∧ y' = WittVector.teichmuller p z' * u' ∧
        Vp.v z' = Vp.v z) := by
    intro l
    have hfl : ((c''.xA l : c''.A) : K₂) ∈ c''.A := (c''.xA l).2
    obtain ⟨hfP, hfQ, -⟩ := hCongruentWittLifts _ hfl
    rcases hcoord l with ⟨a, b, ha, hm⟩ | ⟨hl, m, hm, heq⟩
    · obtain ⟨hmP, hmQ, zP, zQ, hzP, hzQ, eP, eQ, -, hvz⟩ := hmon _ (hc''A _ hfl) a b ha hm
      exact ⟨_, _, zP, zQ, ∏ i, wP i ^ a i, ∏ i, wQ i ^ a i, ⟨hmP, eP⟩, ⟨hmQ, eQ⟩,
        Or.inl ⟨a, b, ha, isLaurentMonomialEq_teichmuller_mul_prod_units cV.C.xs _ τP wP hwP' a ha b c zP hzP,
          isLaurentMonomialEq_teichmuller_mul_prod_units cV.C.xs _ τQ wQ hwQ' a ha b c zQ hzQ⟩, fun _ => ⟨rfl, rfl, hvz⟩⟩
    · obtain ⟨h1, e1⟩ := exists_untiltMap_chartLift_eq_eval hres hlP (cV.xA m) (cV.C.coord m) (cV.hx m).symm
      obtain ⟨h2, e2⟩ := exists_untiltMap_chartLift_eq_eval hres' hlQ (cV.xA m) (cV.C.coord m) (cV.hx m).symm
      exact ⟨jP (cV.C.coord m), jQ (cV.C.coord m), 1, 1, 1, 1, ⟨hfP, by rw [e1]; exact eval_congr P' _ _ heq.symm⟩,
        ⟨hfQ, by rw [e2]; exact eval_congr Q' _ _ heq.symm⟩, Or.inr ⟨hl, m, hm, rfl, rfl⟩, fun hl' => absurd hl' hl⟩
  choose yP yQ zP zQ uP uQ hyP hyQ hcr hxs using hcv
  have hPcen : ∀ a ∈ c''.A, a ∈ P'.R ∧ P'.seminorm a ≤ 1 := fun a ha => ⟨hcen.1 (hc''A a ha), (hcen.2 a (hc''A a ha)).1⟩
  have hQcen : ∀ a ∈ c''.A, a ∈ Q'.R ∧ Q'.seminorm a ≤ 1 := fun a ha => ⟨hcQ'.1 (hc''A a ha), (hcQ'.2 a (hc''A a ha)).1⟩
  have hlt : Vp.v (∏ i, τP i ^ cV.C.α i) < 1 := hlP.2.1.2.2
  have hltP : P'.seminorm ((∏ l, c''.xA l ^ c''.C.α l : c''.A) : K₂) < 1 := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.seminorm_eq_untiltFieldNorm_eval P' (hcen.1 hxxR'), nxxP]; exact_mod_cast hlt
  have hltQ : Q'.seminorm ((∏ l, c''.xA l ^ c''.C.α l : c''.A) : K₂) < 1 := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.seminorm_eq_untiltFieldNorm_eval Q' (hcQ'.1 hxxR'), nxxQ]; exact_mod_cast hlt
  obtain ⟨j'', hj''t, hj''η⟩ := exists_chartRing_lift_with_coord_values c'' P' hPcen hltP yP hyP
  obtain ⟨j''', hj'''t, hj'''η⟩ := exists_chartRing_lift_with_coord_values c'' Q' hQcen hltQ yQ hyQ
  have hprodP : untiltNorm Vp P'.ξ (j'' (∏ l, c''.C.coord l ^ c''.C.α l)) = Vp.v (∏ l, zP l ^ c''.C.α l) := by
    rw [map_prod]
    simp only [map_pow, hj''t]
    rw [prod_pow_eq_teichmuller_mul_prod_units c''.C.xs yP zP uP (fun l hl => (hxs l hl).1) _ c''.C.α_zero]
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_teichmuller_mul_of_isUnit hN P'.dist _ (Units.isUnit _)
  have hvz : Vp.v (∏ l, zP l ^ c''.C.α l) = Vp.v (∏ i, τP i ^ cV.C.α i) := by
    rw [← hprodP, ← nxxP]
    obtain ⟨h1, e1⟩ := hj''η (∏ l, c''.xA l ^ c''.C.α l) (∏ l, c''.C.coord l ^ c''.C.α l)
      (by simp only [map_prod, map_pow, c''.hx])
    rw [← untiltFieldNorm_untiltMap P'.dist, untiltMap_apply]
    exact congrArg (untiltFieldNorm Vp P'.ξ) e1
  have hvzQ : Vp.v (∏ l, zQ l ^ c''.C.α l) = Vp.v (∏ l, zP l ^ c''.C.α l) := by
    have := v_prod_pow_mul_pow_congr c''.C.xs zP zQ (fun l hl => (hxs l hl).2.2) c''.C.α c''.C.α_zero 1 0
    simpa using this
  have hne : ∀ z : Fin c''.n → O, Vp.v (∏ l, z l ^ c''.C.α l) = Vp.v (∏ i, τP i ^ cV.C.α i) →
      (∏ l, z l ^ c''.C.α l) ≠ 0 := fun z hz h0 => hxa0 (by rw [← hz, h0, map_zero])
  have hL'' : IsChartLift c'' (AlgHom.id Λ K₂) P' j'' zP :=
    ⟨fun a ha => hPcen a ha, ⟨fun l hl => ⟨uP l, Units.isUnit _, by rw [hj''t l, (hxs l hl).1]⟩, hne zP hvz,
      by rw [hvz]; exact hlt⟩, fun a sS hs => hj''η a sS hs⟩
  have hL''' : IsChartLift c'' (AlgHom.id Λ K₂) Q' j''' zQ :=
    ⟨fun a ha => hQcen a ha, ⟨fun l hl => ⟨uQ l, Units.isUnit _, by rw [hj'''t l, (hxs l hl).2.1]⟩,
      hne zQ (hvzQ.trans hvz), by rw [hvzQ, hvz]; exact hlt⟩, fun a sS hs => hj'''η a sS hs⟩
  refine ⟨c'', j'', j''', zP, zQ, hL'', hL''',
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.nearOnChartOfNearAtCenter p O Vp hAC hCy (frameBoundaryIdeal F₂) _ c'' R' hR'c P' Q' j'' j''' zP zQ hL'' hL''' hcen hcQ'
      hNAt, fun l => ?_⟩
  rcases hcr l with ⟨a, b, ha, m1, m2⟩ | ⟨hl, m, hm, e1, e2⟩
  · exact Or.inl ⟨a, b, ha, by rw [hj''t]; exact m1, by rw [hj'''t]; exact m2⟩
  · exact Or.inr ⟨hl, m, hm, by rw [hj''t, e1], by rw [hj'''t, e2]⟩

theorem radiusTorsorBallChart_of_toroidalChart (h : RadiusTorsorToricChart Λ p κ red s t φ) : LiftedPointInBallOnTorsorBlowup Λ p κ red s t φ :=
  radiusTorsorBallChart_of_chartLiftPair Λ p κ red s t φ (radiusTorsorChartWithLifts_of_radiusTorsorToricChart Λ p κ red s t φ h)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
