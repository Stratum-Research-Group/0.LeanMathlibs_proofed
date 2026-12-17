import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UnitSeminormNearChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (toricChart FrameOverBase boundaryTube)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart (laurentMonomial)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm (adjoin_le_toricChart algebraMap_mem_toricChart mem_toricChart_of_mem toFun_prod_of_mem isUnitIn_one toFun_prod_zpow_of_isUnitIn_of_ne_zero mem_of_isIntegral_of_isNormalVariety isUnitIn_of_toFun_ne_zero toFun_inv
  toFun_pow toFun_zpow toFun_prod_of_isUnitIn toFun_prod_zpow_of_isUnitIn)

universe u
variable (k : Type u) [CommRing k]

theorem chartProperty_of_laurentPolynomialValueConstOnBall [IsLocalRing k] (hTC : ExistsLocalizedToricChartOfBlowupOverBase k) (hTS : HomogeneousEqSumLaurentMonomials k) (hLaurentConstOnBall : LaurentPolynomialValueConstOnBall k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k)
    (hPt : ValuativePointProperties k) (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hM : ModelProperties k)
    (hIP : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormPullToExtension k) (hOL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FramePointsLieOverBase k) (hBR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) (hX : ChartPointExtendsAlongChartMap.{u}) :
    ClosedMoveCenterChart.ExistsChartContainingClosedMoveCenters k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hac hCy F₀ N l X' hb hbig P hP
  obtain ⟨wP, hwP⟩ := hT mt t K' p O V hCy P
  have hzP : wP ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X := GaussPoint.mem_boundaryTube_of_mem_untiltTube hwP hP
  obtain ⟨R', hR', hcP⟩ := hP.2.2.1
  have hcP' : wP.IsCentredAt R' := (GaussPoint.isCenter_iff_isCenteredAt hwP).1 hcP
  have h1 : (1 : K') ∉ X'.F.π R' := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.one_not_mem_boundaryIdeal_of_idealNorm_lt_one X'.F hR' hcP' hzP.2
  obtain ⟨-, c, E, f, -, -, hE, hTch, -, hR'A, -, -, -, hfT, ⟨d, hfd⟩, hfU, hAch, -, -, hAX, -⟩ :=
    hTC K K' p κ red e mt s t φ hW F₀ l X' hb.2 R' hR' h1
  obtain ⟨r, s, e, he0, hmem, hfs⟩ := hTS K K' p F₀.toEquivariantBoundaryVariety l X' F₀.pe hb.2 c E hE hTch f d hfT hfd
  refine ⟨away (toricChart c.A (E : Set K')) f, hAch, hAX, fun Q hQ => ?_⟩
  obtain ⟨-, w, hres, hw0, hcond⟩ := (X'.tube wP).1 hzP.1
  have hlt0 : idealNorm F₀.X F₀.π w < 1 := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.idealNorm_boundaryIdeal_eq_of_restrictsTo hIP hOL X' hzP.1 hres]; exact hzP.2
  have hAR' : toricChart c.A (E : Set K') ≤ R' := (hB.spec_iff.1 hR'A).2.1
  have hcA : ∀ a ∈ c.A, algebraMap K K' a ∈ R' := fun a ha => hAR' (algebraMap_mem_toricChart ha)
  have hwA : c.A ≤ w.R := fun a ha => by
    rw [hres.1]; exact hcP'.1 (hcA a ha)
  have hwA1 : ∀ a ∈ c.A, w.v a ≤ 1 := fun a ha => by
    rw [hres.2]; exact (hcP'.2 _ (hcA a ha)).1
  obtain ⟨R₀, hR₀A, hcw⟩ := hPt.cen_ex hwA hwA1
  have hR₀ : R₀ ∈ F₀.X := c.sub hR₀A
  have hwR : w.R = comapBase P.R := by rw [hres.1, hwP.1]
  have hwv : ∀ f : K, w.v f = P.seminorm (algebraMap K K' f) := fun f => (hres.2 f).trans (hwP.2 _)
  obtain ⟨j, τ, hlP⟩ := UntiltChartLift.exists_isChartLift_of_isCentredAt hM hX hac hCy F₀.toEquivariantBoundaryVariety c P w hwR hwv hw0 hlt0 R₀ hR₀ hcw hR₀A
  obtain ⟨-, hQt, hball, htilt⟩ := hQ
  have hr1 := ClosedMoveCenterChart.untiltIdealNorm_boundaryIdeal_pow_lt_one (N := N) (X' := X') hb.1 hP
  obtain ⟨j', τ', hlQ, hsc, hd⟩ :=
    hBR K K' p O V hac hCy F₀.π F₀.X (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.isSeparatedSpace_of_isNormalVariety F₀.var) _ c P Q j τ _ false hlP hr1.le (fun _ => hr1) hball
  rw [if_neg Bool.false_ne_true] at hd
  have hd1 : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < 1 := by exact_mod_cast hd.trans_lt hr1
  obtain ⟨wQ, hwQ⟩ := hT mt t K' p O V hCy Q
  have hmR : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ∈ R₀ := (hB.spec_iff.1 hR₀A).2.1 (∏ i, c.xA i ^ c.C.α i : c.A).2
  have hpos := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.toFun_generator_pos_of_isCentredAt hM F₀.toEquivariantBoundaryVariety hw0 hR₀ hcw hmR (c.pi R₀ hR₀A)
  have hmeq : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) = ∏ i, ((c.xA i : c.A) : K) ^ c.C.α i := by
    push_cast; rfl
  have hxw : ∀ i, ((c.xA i : c.A) : K) ∈ w.R := fun i => hwA (c.xA i).2
  have hprod := toFun_prod_of_mem w Finset.univ (fun i => ((c.xA i : c.A) : K) ^ c.C.α i)
    (fun i _ => pow_mem (hxw i) _)
  have hxpos : ∀ i ∈ c.C.xs, 0 < w.v ((c.xA i : c.A) : K) := by
    intro i hi
    rcases (w.nonneg _).lt_or_eq with h | h
    · exact h
    exfalso
    have h0 : w.v ((∏ i, c.xA i ^ c.C.α i : c.A) : K) = 0 := by
      rw [hmeq, hprod.2]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [(toFun_pow w (hxw i) _).2, ← h, zero_pow (by have := c.C.α_pos i hi; omega)]
    linarith
  have hxP : ∀ i ∈ c.C.xs, IsUnitIn wP.R (algebraMap K K' ((c.xA i : c.A) : K)) := by
    intro i hi
    have hmem : algebraMap K K' ((c.xA i : c.A) : K) ∈ wP.R := by
      rw [hwP.1]; exact (hlP.1 _ (c.xA i).2).1
    refine isUnitIn_of_toFun_ne_zero wP hmem (ne_of_gt ?_)
    rw [← hres.2]; exact hxpos i hi
  have hxQv : ∀ i ∈ c.C.xs, wQ.v (algebraMap K K' ((c.xA i : c.A) : K)) =
      wP.v (algebraMap K K' ((c.xA i : c.A) : K)) := by
    intro i hi
    rw [hwQ.2, hwP.2]; exact seminorm_logCoord_eq_of_chartDistance_lt_one hCy hlP hlQ hd1 hi
  have hxQ : ∀ i ∈ c.C.xs, IsUnitIn wQ.R (algebraMap K K' ((c.xA i : c.A) : K)) := by
    intro i hi
    have hmem : algebraMap K K' ((c.xA i : c.A) : K) ∈ wQ.R := by
      rw [hwQ.1]; exact (hlQ.1 _ (c.xA i).2).1
    refine isUnitIn_of_toFun_ne_zero wQ hmem ?_
    rw [hxQv i hi]; exact fun h => (wP.supp _ (hxP i hi).1).1 h (hxP i hi)
  have hinpos : 0 < idealNorm F₀.X F₀.π w := lt_of_lt_of_le hpos
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.toFun_le_idealNorm F₀.toEquivariantBoundaryVariety hR₀ hcw (by rw [c.pi R₀ hR₀A]; exact Submodule.subset_span (Set.mem_singleton _)))
  have hvP : ∀ i, IsUnitIn wP.R (X'.v i) := by
    intro i
    have hmem : X'.v i ∈ wP.R := by rw [hwP.1]; exact (OpenMoveReflexivity.coordinate_mem_support_seminorm_le_one hB X' hP i).1
    exact isUnitIn_of_toFun_ne_zero wP hmem (ne_of_gt (X'.vpos _ _ hinpos hcond i))
  have hvQv : ∀ i, wQ.v (X'.v i) = wP.v (X'.v i) := by
    intro i
    obtain ⟨vb, cc, htP, htQ, hcc⟩ := htilt i
    rw [if_neg Bool.false_ne_true] at hcc
    rw [hwQ.2, hwP.2, seminorm_eq_v_of_isTiltAt hCy htP, seminorm_eq_v_of_isTiltAt hCy htQ, map_mul, hcc, mul_one]
  have hvQ : ∀ i, IsUnitIn wQ.R (X'.v i) := by
    intro i
    obtain ⟨vb, cc, -, htQ, -⟩ := htilt i
    have hmem : X'.v i ∈ wQ.R := by rw [hwQ.1]; exact htQ.1
    refine isUnitIn_of_toFun_ne_zero wQ hmem ?_
    rw [hvQv i]; exact fun h => (wP.supp _ (hvP i).1).1 h (hvP i)
  have key : ∀ w' : LocalSeminorm k K', (∀ i ∈ c.C.xs, IsUnitIn w'.R (algebraMap K K' ((c.xA i : c.A) : K))) →
      (∀ i, IsUnitIn w'.R (X'.v i)) → ∀ (a : Fin c.n → ℤ) (b : Fin l → ℤ), (∀ i, i ∉ c.C.xs → a i = 0) →
      IsUnitIn w'.R ((∏ i, (algebraMap K K' ((c.xA i : c.A) : K)) ^ a i) * ∏ i, X'.v i ^ b i) ∧
      w'.v ((∏ i, (algebraMap K K' ((c.xA i : c.A) : K)) ^ a i) * ∏ i, X'.v i ^ b i) =
        (∏ i, w'.v (algebraMap K K' ((c.xA i : c.A) : K)) ^ a i) * ∏ i, w'.v (X'.v i) ^ b i := by
    intro w' hx hv a b ha0
    have h1 := toFun_prod_zpow_of_isUnitIn_of_ne_zero w' Finset.univ (fun i => algebraMap K K' ((c.xA i : c.A) : K)) a
      (fun i _ hai => hx i (by by_contra hi; exact hai (ha0 i hi)))
    have h2 := toFun_prod_zpow_of_isUnitIn w' Finset.univ (fun i => X'.v i) b (fun i _ => hv i)
    refine ⟨⟨mul_mem h1.1.1 h2.1.1, mul_ne_zero h1.1.2.1 h2.1.2.1, ?_⟩, ?_⟩
    · rw [mul_inv]; exact mul_mem h1.1.2.2 h2.1.2.2
    · rw [w'.mul _ h1.1.1 _ h2.1.1, h1.2, h2.2]
  have hE1 : ∀ χ ∈ E, χ ∈ wQ.R ∧ wQ.v χ ≤ 1 := by
    intro χ hχE
    obtain ⟨a, b, ha0, hχ⟩ := hE χ hχE
    have hχR' : χ ∈ R' := hAR' (mem_toricChart_of_mem (Finset.mem_coe.2 hχE))
    have hP1 : wP.v χ ≤ 1 := (hcP'.2 χ hχR').1
    obtain ⟨hQU, hQv⟩ := key wQ hxQ hvQ a b ha0
    obtain ⟨-, hPv⟩ := key wP hxP hvP a b ha0
    rw [hχ] at hP1 ⊢
    refine ⟨hQU.1, ?_⟩
    rw [hQv]; rw [hPv] at hP1
    convert hP1 using 2
    · refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ c.C.xs
      · rw [hxQv i hi]
      · rw [ha0 i hi, zpow_zero, zpow_zero]
    · exact Finset.prod_congr rfl fun i _ => by rw [hvQv i]
  have hD : Algebra.adjoin k (((mapToExtensionField (K' := K') c.A : Subalgebra k K') : Set K') ∪ (E : Set K')) ≤
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties.integers wQ := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨a, ha, rfl⟩ | hx)
    · have h := hlQ.1 a ha
      refine ⟨by rw [hwQ.1]; exact h.1, ?_⟩
      rw [hwQ.2]; exact h.2
    · exact hE1 x (Finset.mem_coe.1 hx)
  have hN : ∀ x : K', IsIntegral wQ.R x → x ∈ wQ.R := by
    rw [hwQ.1]; exact mem_of_isIntegral_of_isNormalVariety hB X'.F.var hQt.1
  have hle : toricChart c.A (E : Set K') ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties.integers wQ := ToricExtensionTube.normalization_le_integers hB wQ hN hD
  have hfQ : wQ.v f = 1 := seminorm_eq_one_of_isUnitIn_of_chartDistance_lt_one hLaurentConstOnBall hCy hwP hwQ hlP hlQ hsc hd1 hxP hxQ hvP hvQ hvQv hcP' hAR' he0 hmem hfs hfU
  have hfQR : f ∈ wQ.R := (hle hfT).1
  have hfU' : IsUnitIn wQ.R f := isUnitIn_of_toFun_ne_zero wQ hfQR (by rw [hfQ]; exact one_ne_zero)
  have hle' : away (toricChart c.A (E : Set K')) f ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties.integers wQ :=
    GradingProperties.away_le_of_inv_mem hle ⟨hfU'.2.2, by rw [toFun_inv wQ hfU', hfQ, inv_one]⟩
  obtain ⟨R, hRA, hcen⟩ := hPt.cen_ex (A := away (toricChart c.A (E : Set K')) f) (fun x hx => (hle' hx).1)
    (fun x hx => (hle' hx).2)
  exact ⟨R, hRA, (GaussPoint.isCenter_iff_isCenteredAt hwQ).2 hcen⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
