import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.TiltOfValue
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.BoundaryIdealNormBound
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.NormalizedBlowupToricChart.ToricChartCondition
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtBoundaryPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorUnitValue
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeminormOfCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeminormOfCoordinatesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedBall
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpaceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartMembership
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTubeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence.PolydiscDataOfTubePoint
open scoped BigOperators
section
universe u

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence.nonempty_polydiscData_of_mem_untiltTube {k : Type u} [CommRing k] (hloc : ∃ M : Submonoid ℤ, IsLocalization M k)
    (hBR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.ExistsLiftOfMemBall k) {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
    [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)] (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V)
    (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ (some N))
    (hTC : ∀ R' ∈ X'.F.X, (1 : K') ∉ X'.F.π R' → ∃ (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X) (E : Finset K') (f : K')
      (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K'), X'.F.X ⊆ Y ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety Y ∧ (∀ χ ∈ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial c X'.v χ) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) ∧ X'.F.G.IsHomogeneous (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) ∧
      R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) ⊆ Y ∧
      f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K') ∧ (∃ d, f ∈ X'.F.G.pc d) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' f ∧
      ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R f → R ∈ X'.F.X)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (hP : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube (V := V) X'.F X'.F.X) : Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) := by
  obtain ⟨M, hML⟩ := hloc
  have : IsNoetherianRing k := IsLocalization.isNoetherianRing M k inferInstance
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k
  have hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := k) hB
  have hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := k) hB hG
  have hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties (k := k) hB hG hV
  have hPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativePointProperties (k := k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureProperties_of_chartAxioms k hB)
  have hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsSeminormPointUnder k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsSeminormPointUnder k
  have hIP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormPullToExtension k := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k
  have hOL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FramePointsLieOverBase k := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hB
  obtain ⟨wP, hwP⟩ := hT K' p O V hCy P
  have hzP : wP ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.mem_boundaryTube_of_mem_untiltTube hwP hP
  obtain ⟨R', hR', hcP⟩ := hP.2.2.1
  have hcP' : wP.IsCentredAt R' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.isCenterOf_iff_isCenteredAt hwP).1 hcP
  have h1 : (1 : K') ∉ X'.F.π R' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.one_not_mem_boundaryIdeal_of_idealNorm_lt_one X'.F hR' hcP' hzP.2
  obtain ⟨c, E, f, Y, hXY, hVarY, hE, hAch, hInv, hR'A, hAY, hfT, hfhom, hfR', hAX⟩ := hTC R' hR' h1
  obtain ⟨-, w, hres, hw0, hcond⟩ := (X'.tube wP).1 hzP.1
  have hlt0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm F₀.X F₀.π w < 1 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.idealNorm_boundaryIdeal_eq_of_restrictsTo hIP hOL X' hzP.1 hres]; exact hzP.2
  have hAR' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K') ≤ R' := (hB.spec_iff.1 hR'A).2.1
  have hcA : ∀ a ∈ c.A, algebraMap K K' a ∈ R' := fun a ha => hAR' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.algebraMap_mem_toricChart ha)
  have hwA : c.A ≤ w.R := fun a ha => by
    rw [hres.1]; exact hcP'.1 (hcA a ha)
  have hwA1 : ∀ a ∈ c.A, w.v a ≤ 1 := fun a ha => by
    rw [hres.2]; exact (hcP'.2 _ (hcA a ha)).1
  obtain ⟨R₀, hR₀A, hcw⟩ := hPt.cen_ex hwA hwA1
  have hR₀ : R₀ ∈ F₀.X := c.sub hR₀A
  have hwR : w.R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase P.R := by rw [hres.1, hwP.1]
  have hwv : ∀ f : K, w.v f = P.seminorm (algebraMap K K' f) := fun f => (hres.2 f).trans (hwP.2 _)
  obtain ⟨j, τ, hlP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence.exists_isChartLift hI hac hCy F₀ c P w hwR hwv hw0 hlt0 R₀ hR₀ hcw hR₀A
  have hmR : ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) ∈ R₀ := (hB.spec_iff.1 hR₀A).2.1 (c.σ _).2
  have hpos := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence.pos_of_boundaryIdeal_eq_span hI F₀ hw0 hR₀ hcw hmR (c.pi R₀ hR₀A)
  have hmeq : ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) = ∏ i, ((c.σ (c.C.coord i) : c.A) : K) ^ c.C.α i := by
    simp [map_prod, map_pow]
  have hxw : ∀ i, ((c.σ (c.C.coord i) : c.A) : K) ∈ w.R := fun i => hwA (c.σ _).2
  have hprod := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.toFun_prod_of_mem w Finset.univ (fun i => ((c.σ (c.C.coord i) : c.A) : K) ^ c.C.α i)
    (fun i _ => pow_mem (hxw i) _)
  have hxpos : ∀ i ∈ c.C.xs, 0 < w.v ((c.σ (c.C.coord i) : c.A) : K) := by
    intro i hi
    rcases (w.nonneg _).lt_or_eq with h | h
    · exact h
    exfalso
    have h0 : w.v ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) = 0 := by
      rw [hmeq, hprod.2]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.toFun_pow w (hxw i) _).2, ← h, zero_pow (by have := c.C.α_pos i hi; omega)]
    linarith
  have hxP : ∀ i ∈ c.C.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn wP.R (algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K)) := by
    intro i hi
    have hmem : algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K) ∈ wP.R := by
      rw [hwP.1]; exact (hlP.1 _ (c.σ _).2).1
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.isUnitIn_of_toFun_ne_zero wP hmem (ne_of_gt ?_)
    rw [← hres.2]; exact hxpos i hi
  have hinpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm F₀.X F₀.π w := lt_of_lt_of_le hpos
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.toFun_le_idealNorm F₀ hR₀ hcw (by rw [c.pi R₀ hR₀A]; exact Submodule.subset_span (Set.mem_singleton _)))
  have hvP : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn wP.R (X'.v i) := by
    intro i
    have hmem : X'.v i ∈ wP.R := by rw [hwP.1]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.coordinate_mem_support_seminorm_le_one hB X' hP i).1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.isUnitIn_of_toFun_ne_zero wP hmem (ne_of_gt (X'.vpos _ _ hinpos hcond i))
  have key : ∀ w' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K', (∀ i ∈ c.C.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn w'.R (algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K))) →
      (∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn w'.R (X'.v i)) → ∀ (a : Fin c.n → ℤ) (b : Fin l → ℤ), (∀ i, i ∉ c.C.xs → a i = 0) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn w'.R ((∏ i, (algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K)) ^ a i) * ∏ i, X'.v i ^ b i) ∧
      w'.v ((∏ i, (algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K)) ^ a i) * ∏ i, X'.v i ^ b i) =
        (∏ i, w'.v (algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K)) ^ a i) * ∏ i, w'.v (X'.v i) ^ b i := by
    intro w' hx hv a b ha0
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.toFun_prod_zpow_of_isUnitIn_of_ne_zero w' Finset.univ (fun i => algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K)) a
      (fun i _ hai => hx i (by by_contra hi; exact hai (ha0 i hi)))
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.toFun_prod_zpow_of_isUnitIn w' Finset.univ (fun i => X'.v i) b (fun i _ => hv i)
    refine ⟨⟨mul_mem h1.1.1 h2.1.1, mul_ne_zero h1.1.2.1 h2.1.2.1, ?_⟩, ?_⟩
    · rw [mul_inv]; exact mul_mem h1.1.2.2 h2.1.2.2
    · rw [w'.mul _ h1.1.1 _ h2.1.1, h1.2, h2.2]
  obtain ⟨⟨J, hJ⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) c.n c.S c.C j
  obtain ⟨hh, hphi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationEqDistinguishedPowerSeries (V := V) c.n c.S c.C j τ J hlP.2.1 hJ
  have hv1 := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.coordinate_mem_support_seminorm_le_one hB X' hP i
  choose vb hvb using fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.exists_isTiltOfValue hCy (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed (V := V) hac) (hv1 i).1 (hv1 i).2
  refine ⟨{
    c := c
    j := j
    τ := τ
    lift := hlP
    J := J
    powerSeriesExt_compatible := hJ
    h := hh
    phi := hphi
    vb := vb
    tilt := hvb
    vne := fun i h0 => (wP.supp _ (hvP i).1).1 (by rw [hwP.2]; exact h0) (hvP i)
    ρ := (∏ i, τ i ^ c.C.α i) ^ N
    ρval := by rw [map_pow]
    E := E
    mono := hE
    chart := hAch
    inv := hInv
    f := f
    fT := hfT
    fhom := hfhom
    fP := (hwP.2 f).symm.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.toFun_eq_one_of_isUnitIn wP hcP' hfR')
    spec_le := hAX
    cen := fun Q hQ R hR hcQ => ?_ }⟩
  obtain ⟨-, hQt, hball, htilt⟩ := hQ
  have hr1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.untiltIdealNorm_boundaryIdeal_pow_lt_one (N := N) (X' := X') hb.1 hP
  obtain ⟨j', τ', hlQ, -, hd⟩ :=
    hBR K K' p O V hac hCy F₀.π F₀.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.isSeparatedSpace_of_isNormalVariety F₀.var) _ c P Q j τ _ false hlP hr1.le (fun _ => hr1) hball
  rw [if_neg Bool.false_ne_true] at hd
  have hd1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c.C j j' : ℝ) < 1 := by exact_mod_cast hd.trans_lt hr1
  obtain ⟨wQ, hwQ⟩ := hT K' p O V hCy Q
  have hxQv : ∀ i ∈ c.C.xs, wQ.v (algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K)) =
      wP.v (algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K)) := by
    intro i hi
    rw [hwQ.2, hwP.2]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.seminorm_coord_eq_of_chartDist_lt_one hCy hlP hlQ hd1 hi
  have hxQ : ∀ i ∈ c.C.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn wQ.R (algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K)) := by
    intro i hi
    have hmem : algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K) ∈ wQ.R := by
      rw [hwQ.1]; exact (hlQ.1 _ (c.σ _).2).1
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.isUnitIn_of_toFun_ne_zero wQ hmem ?_
    rw [hxQv i hi]; exact fun h => (wP.supp _ (hxP i hi).1).1 h (hxP i hi)
  have hvQv : ∀ i, wQ.v (X'.v i) = wP.v (X'.v i) := by
    intro i
    obtain ⟨vb, cc, htP, htQ, hcc⟩ := htilt i
    rw [if_neg Bool.false_ne_true] at hcc
    rw [hwQ.2, hwP.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.seminorm_eq_of_isTiltOfValue hCy htP, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.seminorm_eq_of_isTiltOfValue hCy htQ, map_mul, hcc, mul_one]
  have hvQ : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn wQ.R (X'.v i) := by
    intro i
    obtain ⟨vb, cc, -, htQ, -⟩ := htilt i
    have hmem : X'.v i ∈ wQ.R := by rw [hwQ.1]; exact htQ.1
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.isUnitIn_of_toFun_ne_zero wQ hmem ?_
    rw [hvQv i]; exact fun h => (wP.supp _ (hvP i).1).1 h (hvP i)
  have hE1 : ∀ χ ∈ E, χ ∈ wQ.R ∧ wQ.v χ ≤ 1 := by
    intro χ hχE
    obtain ⟨a, b, ha0, hχ⟩ := hE χ hχE
    have hχR' : χ ∈ R' := hAR' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.mem_toricChart_of_mem (Finset.mem_coe.2 hχE))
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
  have hD : Algebra.adjoin k (((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mapToExtensionField (K' := K') c.A : Subalgebra k K') : Set K') ∪ (E : Set K')) ≤
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties.integers wQ := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨a, ha, rfl⟩ | hx)
    · have h := hlQ.1 a ha
      refine ⟨by rw [hwQ.1]; exact h.1, ?_⟩
      rw [hwQ.2]; exact h.2
    · exact hE1 x (Finset.mem_coe.1 hx)
  have hN : ∀ x : K', IsIntegral wQ.R x → x ∈ wQ.R := by
    rw [hwQ.1]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.mem_of_isIntegral_of_isNormalVariety hB X'.F.var hQt.1
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K') ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties.integers wQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.normalization_le_integers hB wQ hN hD
  obtain ⟨R₁, hR₁A, hcen⟩ := hPt.cen_ex (A := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c.A (E : Set K')) (fun x hx => (hle hx).1)
    (fun x hx => (hle hx).2)
  rw [hPt.cen_uniq hVarY (hXY hR) (hAY hR₁A) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.isCenterOf_iff_isCenteredAt hwQ).1 hcQ) hcen]
  exact hR₁A

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence.PolydiscDataOfTubePoint
