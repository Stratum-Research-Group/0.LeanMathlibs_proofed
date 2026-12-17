import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.EvaluationAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointsFromFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BallPointNearness
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

def IsApproxTilt (P : UntiltPoint Vp Λ K t) (x : K) (b : O) : Prop :=
  ∃ h : x ∈ P.R, untiltFieldNorm Vp P.ξ (P.η ⟨x, h⟩ -
    algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p b))) < Vp.v b

theorem isApproxTilt_mul_inv_of_mul_eq (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hL : IsChartLift c (AlgHom.id Λ K) P j τ) {x0 : K} (hm : x0 ∈ P.R) {a b' : c.A} {x y : c.S}
    (hx : Ideal.Quotient.mk _ x = c.fch.ι a) (hy : Ideal.Quotient.mk _ y = c.fch.ι b')
    (hmy : x0 * (b' : K) = (a : K)) (hy1 : untiltNorm Vp P.ξ (j y) = 1) {b c1 ci : O}
    (hci : c1 * ci = 1) (h1 : untiltNorm Vp P.ξ (j x - WittVector.teichmuller p b) < Vp.v b)
    (h2 : untiltNorm Vp P.ξ (j y - WittVector.teichmuller p c1) < 1) : IsApproxTilt P x0 (b * ci) := by
  have hN := ChartDistanceProperties.untiltNormIsValuation Vp P.ξ P.dist
  obtain ⟨hx', ex⟩ := hL.2.2 a x hx
  obtain ⟨hy', ey⟩ := hL.2.2 b' y hy
  have hvci : Vp.v ci = 1 := by
    have h := congrArg Vp.v hci
    rw [Valuation.map_mul, Valuation.map_one] at h
    exact le_antisymm (Vp.le_one _) (h ▸ mul_le_of_le_one_left (by positivity) (Vp.le_one _))
  have hvb : Vp.v (b * ci) = Vp.v b := by rw [Valuation.map_mul, hvci, mul_one]
  refine ⟨hm, ?_⟩
  rw [hvb]
  have key : (P.η ⟨x0, hm⟩ - algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)
      (Ideal.Quotient.mk _ (WittVector.teichmuller p (b * ci)))) * P.η ⟨_, hy'⟩ =
      algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)
        (Ideal.Quotient.mk _ (j x - WittVector.teichmuller p (b * ci) * j y)) := by
    rw [sub_mul, eval_mul_eval_of_mul_eq P hm hy' hx' hmy, ← ex, ← ey, ← map_mul, ← map_mul, ← map_sub, ← map_sub]
  have hn := congrArg (untiltFieldNorm Vp P.ξ) key
  rw [(hCy _ P.dist).2.2.1, ← ey, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltFieldNorm_algebraMap hCy P.dist,
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltFieldNorm_algebraMap hCy P.dist, hy1, mul_one] at hn
  rw [hn]
  have eT : WittVector.teichmuller p (b * ci) * WittVector.teichmuller p c1 = WittVector.teichmuller p b := by
    rw [← map_mul, mul_assoc, mul_comm ci c1, hci, mul_one]
  have e2 : j x - WittVector.teichmuller p (b * ci) * j y =
      (j x - WittVector.teichmuller p b) + -(WittVector.teichmuller p (b * ci) * (j y - WittVector.teichmuller p c1)) := by
    rw [← eT]; ring
  have hpos : 0 < Vp.v b := lt_of_le_of_lt zero_le h1
  have h3 : untiltNorm Vp P.ξ (-(WittVector.teichmuller p (b * ci) * (j y - WittVector.teichmuller p c1))) < Vp.v b := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_neg Vp P.dist, hN.2.1, hN.1, hvb]
    calc Vp.v b * untiltNorm Vp P.ξ (j y - WittVector.teichmuller p c1) < Vp.v b * 1 := mul_lt_mul_of_pos_left h2 hpos
      _ = Vp.v b := mul_one _
  rw [e2]
  exact_mod_cast lt_of_le_of_lt (hN.2.2.1 _ _) (max_lt h1 h3)

theorem exists_unit_formalExpansion_monomial_eq_teichmuller_mul {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ : Fin n → O}
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hL : IsLift Vp C j τ) (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) :
    ∃ W : (MvPowerSeries (Fin n) (WittVector p O))ˣ,
      J C.monomial = algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p (∏ i, τ i ^ C.α i)) * W := by
  have hi : ∀ i, ∃ W : (MvPowerSeries (Fin n) (WittVector p O))ˣ,
      J (C.coord i) ^ C.α i = algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p (τ i ^ C.α i)) * W := by
    intro i
    by_cases hx : i ∈ C.xs
    · obtain ⟨w, hw, hj⟩ := hL.1 i hx
      have hU : IsUnit (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) w *
          (1 + MvPowerSeries.X i)) := by
        refine (hw.map _).mul ?_
        rw [MvPowerSeries.isUnit_iff_constantCoeff]
        simp
      have hJt : J (C.coord i) = algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
          (WittVector.teichmuller p (τ i)) *
          (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) w * (1 + MvPowerSeries.X i)) := by
        rw [hGG.2 i, StrictLogChart.logFactor, if_pos hx, hj, map_mul]; ring
      refine ⟨hU.unit ^ C.α i, ?_⟩
      rw [hJt, mul_pow, Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow, map_pow]
    · refine ⟨1, ?_⟩
      rw [C.α_zero i hx]; simp
  choose W hW using hi
  refine ⟨∏ i, W i, ?_⟩
  rw [StrictLogChart.monomial, map_prod, Units.coe_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, hW i]

theorem isUnit_formalExpansion_of_untiltNorm_eq_one {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {j : S →+* WittVector p O}
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) {ξ : WittVector p O}
    (hξ : IsDistinguished Vp ξ) {y : S} (hy : untiltNorm Vp ξ (j y) = 1) : IsUnit ((j y).coeff 0) ∧ IsUnit (J y) := by
  have hv : Vp.v ((j y).coeff 0) = 1 :=
    le_antisymm (Vp.le_one _) (not_lt.1 fun h => by
      rw [← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltNorm_lt_one_iff hξ, hy] at h; exact lt_irrefl _ h)
  have hu : IsUnit ((j y).coeff 0) := isUnit_of_dvd_one (Vp.dvd_of_le _ _ (by rw [hv, Valuation.map_one]))
  refine ⟨hu, ?_⟩
  rw [MvPowerSeries.isUnit_iff_constantCoeff, hGG.1]
  exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OpenUnitBallEvaluation.isUnit_iff_isUnit_coeff_zero _).2 hu

theorem exists_isApproxTilt_of_mem_boundaryMonoid (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P₁ P₂ : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O}
    {J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)} {τ τ₂ ε : Fin c.n → O}
    {ψ : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hL₁ : IsChartLift c (AlgHom.id Λ K) P₁ j τ) (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C j J)
    (hb : IsOpenUnitBallPoint Vp ε ψ) (hL₂ : IsChartLift c (AlgHom.id Λ K) P₂ (ψ.toRingHom.comp J) τ₂)
    (hd : IsDistinguished Vp (j (c.C.definingEquation p)))
    (hR₂ : localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j)) ≤ P₂.R) :
    ∀ x0 ∈ boundaryMonoid π (localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j))),
      ∃ b : O, b ≠ 0 ∧ IsApproxTilt P₁ x0 b ∧ IsApproxTilt P₂ x0 b := by
  intro x0 hm
  set R := localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j)) with hRdef
  have hRA : R ∈ spec c.A := ⟨_, inferInstance, rfl⟩
  have hR₁ : R ≤ P₁.R := (isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hL₁ hd).1
  have hd₂ : IsDistinguished Vp ((ψ.toRingHom.comp J) (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C _ τ₂ hL₂.2.1
  have hSameCenter : HasSameCenter Vp j (ψ.toRingHom.comp J) :=
    hasSameCenter_of_near (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ballPointIsNear Vp c.n c.S c.C j J ε ψ hGG hb) hd₂
  have hpiR := c.pi R hRA
  have hιg := toQuotient_prod_pow_eq_mk c
  have hxπ : (((∏ i, c.xA i ^ c.C.α i : c.A) : c.A) : K) ∈ π R := by
    rw [hpiR]; exact Submodule.subset_span rfl
  obtain ⟨-, N, hN⟩ := hm.2.2 hxπ
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hN
  rw [Subalgebra.smul_def] at hr
  obtain ⟨a1, b1, hb1, e1⟩ := exists_mul_eq_of_mem_localizationAt c.A _ inferInstance x0 hm.1
  obtain ⟨a2, b2, hb2, e2⟩ := exists_mul_eq_of_mem_localizationAt c.A _ inferInstance (r : K) r.2
  obtain ⟨x1, hx1⟩ := exists_toQuotient_eq_mk c a1
  obtain ⟨y1, hy1'⟩ := exists_toQuotient_eq_mk c b1
  obtain ⟨x2, hx2⟩ := exists_toQuotient_eq_mk c a2
  obtain ⟨y2, hy2'⟩ := exists_toQuotient_eq_mk c b2
  have hK : ((a1 * a2 - (∏ i, c.xA i ^ c.C.α i) ^ N * b1 * b2 : c.A) : K) = 0 := by
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow]
    rw [← e1, ← e2, ← hr]; ring
  have hA : a1 * a2 - (∏ i, c.xA i ^ c.C.α i) ^ N * b1 * b2 = 0 := Subtype.ext hK
  have hι : c.fch.ι (a1 * a2 - (∏ i, c.xA i ^ c.C.α i) ^ N * b1 * b2) =
      Ideal.Quotient.mk _ (x1 * x2 - c.C.monomial ^ N * y1 * y2) := by
    simp only [map_sub, map_mul, map_pow, hιg, ← hx1, ← hx2, ← hy1', ← hy2']
  rw [hA, map_zero] at hι
  have hker : x1 * x2 - c.C.monomial ^ N * y1 * y2 ∈ Ideal.span {c.C.definingEquation p} :=
    Ideal.Quotient.eq_zero_iff_mem.1 hι.symm
  obtain ⟨d, hdFF⟩ := Ideal.mem_span_singleton'.1 hker
  obtain ⟨h, hΦ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.formalExpansionEquationIsDistinguishedSeries Vp c.C j τ J hL₁.2.1 hGG
  obtain ⟨Wu, hWu⟩ := exists_unit_formalExpansion_monomial_eq_teichmuller_mul hL₁.2.1 hGG
  have hy1 : untiltNorm Vp (j (c.C.definingEquation p)) (j y1) = 1 :=
    le_antisymm ((ChartDistanceProperties.untiltNormIsValuation Vp _ hd).2.2.2.2.2.1 _)
      (not_lt.1 fun h => hb1 ((mem_openUnitBallIdeal_iff hCy c hd b1 y1 hy1').2 h))
  obtain ⟨hc1, hJy1⟩ := isUnit_formalExpansion_of_untiltNorm_eq_one hGG hd hy1
  have hy2 : untiltNorm Vp (j (c.C.definingEquation p)) (j y2) = 1 :=
    le_antisymm ((ChartDistanceProperties.untiltNormIsValuation Vp _ hd).2.2.2.2.2.1 _)
      (not_lt.1 fun h => hb2 ((mem_openUnitBallIdeal_iff hCy c hd b2 y2 hy2').2 h))
  obtain ⟨-, hJy2⟩ := isUnit_formalExpansion_of_untiltNorm_eq_one hGG hd hy2
  set π₀ := ∏ i, τ i ^ c.C.α i with hπ₀def
  have hrel : J x1 * J x2 - algebraMap (WittVector p O) (MvPowerSeries (Fin c.n) (WittVector p O))
      (WittVector.teichmuller p (π₀ ^ N)) *
      (((Wu ^ N : (MvPowerSeries (Fin c.n) (WittVector p O))ˣ) : MvPowerSeries (Fin c.n) (WittVector p O)) *
        J y1 * J y2) ∈ Ideal.span {distinguishedPowerSeries π₀ h} := by
    have e := congrArg J hdFF
    rw [map_mul, hΦ, map_sub, map_mul, map_mul, map_mul, map_pow, hWu] at e
    rw [Ideal.mem_span_singleton']
    refine ⟨J d, ?_⟩
    rw [e, Units.val_pow_eq_pow_val, map_pow, map_pow]; ring
  have hw : IsUnit (((Wu ^ N : (MvPowerSeries (Fin c.n) (WittVector p O))ˣ) :
      MvPowerSeries (Fin c.n) (WittVector p O)) * J y1 * J y2) :=
    ((Units.isUnit _).mul hJy1).mul hJy2
  have hπ₀ : Vp.v π₀ < 1 := hL₁.2.1.2.2
  have hc : π₀ ^ N ≠ 0 := by
    intro h0
    have h1 := congrArg Vp.v h0
    rw [Valuation.map_pow, Valuation.map_zero] at h1
    exact hL₁.2.1.2.1 (Vp.eq_zero _ (pow_eq_zero_iff'.1 h1).1)
  obtain ⟨-, b, -, hψb, hccb⟩ := ChartDistanceProperties.divisorOfTeichmullerMulUnitNormConst Vp c.n π₀ (π₀ ^ N) h (J x1) (J x2) _ hπ₀ hc hw hrel ε ψ hb
  have eψΦ : ψ (distinguishedPowerSeries π₀ h) = (ψ.toRingHom.comp J) (c.C.definingEquation p) := by rw [← hΦ]; rfl
  have eψx : ψ (J x1) = (ψ.toRingHom.comp J) x1 := rfl
  have eccΦ : MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h) = j (c.C.definingEquation p) := by rw [← hΦ, hGG.1]
  rw [eψΦ, eψx, ← Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp (span_untiltGenerator_eq_span_definingEquation hCy hL₂)] at hψb
  rw [eccΦ, hGG.1, ← Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp (span_untiltGenerator_eq_span_definingEquation hCy hL₁)] at hccb
  obtain ⟨u1, hu1⟩ := hc1
  have hci : (j y1).coeff 0 * ((u1⁻¹ : Oˣ) : O) = 1 := by rw [← hu1]; exact u1.mul_inv
  have h2₁ : untiltNorm Vp P₁.ξ (j y1 - WittVector.teichmuller p ((j y1).coeff 0)) < 1 := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltNorm_lt_one_iff P₁.dist, ← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.constantCoeff_eq_coeff_zero, map_sub,
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.constantCoeff_eq_coeff_zero, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.constantCoeff_eq_coeff_zero, WittVector.teichmuller_coeff_zero, sub_self,
      Valuation.map_zero]
    exact zero_lt_one
  have h2₂ : untiltNorm Vp P₂.ξ ((ψ.toRingHom.comp J) y1 - WittVector.teichmuller p ((j y1).coeff 0)) < 1 := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltNorm_lt_one_iff P₂.dist, ← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.constantCoeff_eq_coeff_zero]
    have e : WittVector.constantCoeff ((ψ.toRingHom.comp J) y1 - WittVector.teichmuller p ((j y1).coeff 0)) =
        WittVector.constantCoeff ((ψ.toRingHom.comp J) y1 - j y1) := by
      rw [map_sub, map_sub, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.constantCoeff_eq_coeff_zero (WittVector.teichmuller p _),
        WittVector.teichmuller_coeff_zero]; rfl
    rw [e]; exact hSameCenter y1
  have hy1₁ : untiltNorm Vp P₁.ξ (j y1) = 1 := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp (span_untiltGenerator_eq_span_definingEquation hCy hL₁)]; exact hy1
  have hy1₂ := untiltNorm_eq_one_of_hasSameCenter hCy hL₂ hSameCenter hd hy1' hb1
  have s1 := isApproxTilt_mul_inv_of_mul_eq hCy hL₁ (hR₁ hm.1) hx1 hy1' e1 hy1₁ hci hccb h2₁
  have s2 := isApproxTilt_mul_inv_of_mul_eq hCy hL₂ (hR₂ hm.1) hx1 hy1' e1 hy1₂ hci hψb h2₂
  refine ⟨b * ((u1⁻¹ : Oˣ) : O), ?_, s1, s2⟩
  intro h0
  obtain ⟨_, hlt⟩ := s1
  rw [h0, Valuation.map_zero] at hlt
  exact absurd hlt (not_lt.2 (by positivity))

theorem inIntrinsicUnitBall_of_isOpenUnitBallPoint (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P Q : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O}
    {J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)} {τ τ₂ ε : Fin c.n → O}
    {ψ : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hL₁ : IsChartLift c (AlgHom.id Λ K) P j τ) (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C j J)
    (hb : IsOpenUnitBallPoint Vp ε ψ) (hL₂ : IsChartLift c (AlgHom.id Λ K) Q (ψ.toRingHom.comp J) τ₂)
    (hd : IsDistinguished Vp (j (c.C.definingEquation p)))
    (hcQ : IsCenter Q (localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j)))) :
    InIntrinsicUnitBall π (localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j))) P Q := by
  have hd₂ : IsDistinguished Vp ((ψ.toRingHom.comp J) (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C _ τ₂ hL₂.2.1
  have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ballPointIsNear Vp c.n c.S c.C j J ε ψ hGG hb
  have hSameCenter := hasSameCenter_of_near hN hd₂
  have hcP := isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hL₁ hd
  refine ⟨⟨hcP, hcQ, fun f h₁ h₂ hfR a ha => untiltFieldNorm_eval_sub_lt_one_of_hasSameCenter hCy hL₁ hL₂ hSameCenter hd f h₁ h₂ hfR a ha⟩,
    nearAt_of_isNear hCy hL₁ hL₂ hN hd hcP hcQ, fun x0 hm hP hQ => ?_⟩
  obtain ⟨b, hb0, ⟨h1, s1⟩, ⟨h2, s2⟩⟩ := exists_isApproxTilt_of_mem_boundaryMonoid hCy hL₁ hGG hb hL₂ hd hcQ.1 x0 hm
  exact ⟨b, hb0, s1, s2⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
