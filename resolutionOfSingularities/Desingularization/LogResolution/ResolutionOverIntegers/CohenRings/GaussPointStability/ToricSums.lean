import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UnitSeminormNearChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart (laurentMonomial)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}
variable {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.IsToricSum (X' : FrameOverBase F₀ l K') (c : ZariskiChart p F₀.π F₀.X) (E : Finset K') (f : K') : Prop :=
  ∃ (d : Fin l → ℤ) (r : ℕ) (s : Fin r → c.A) (e : Fin r → Fin c.n → ℤ), (∀ m i, i ∉ c.C.xs → e m i = 0) ∧
    (∀ m, coordinateMonomial (K' := K') c (e m) * laurentMonomial X'.v d ∈ toricChart c.A (E : Set K')) ∧
    f = ∑ m, chartElement c (s m) * coordinateMonomial (K' := K') c (e m) * laurentMonomial X'.v d

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.chartElement_mem_away_toricChart {c : ZariskiChart p F₀.π F₀.X} (E : Set K') (f : K') (s : c.A) :
    chartElement (K' := K') c s ∈ away (toricChart c.A E) f :=
  GradingProperties.le_away _ _ (chartElement_mem_toricChart E s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.algebraMap_mem_away_toricChart {c : ZariskiChart p F₀.π F₀.X} (E : Set K') (f : K') {a : K} (ha : a ∈ c.A) :
    algebraMap K K' a ∈ away (toricChart c.A E) f :=
  GradingProperties.le_away _ _ (algebraMap_mem_toricChart ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.pos_and_isUnitIn_logCoords_of_mem_tube (hM : ModelProperties k) {c : ZariskiChart p F₀.π F₀.X} {E : Finset K'} {f : K'}
    (hAX : spec (away (toricChart c.A (E : Set K')) f) ⊆ X'.F.X)
    (hpi : ∀ w ∈ X'.F.tube (spec (away (toricChart c.A (E : Set K')) f)),
      idealNorm X'.F.X X'.F.π w = w.v (chartBoundaryGenerator (K' := K') c))
    (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {w : LocalSeminorm k K'} (hw : w ∈ X'.F.tube (spec (away (toricChart c.A (E : Set K')) f))) :
    0 < w.v (chartBoundaryGenerator (K' := K') c) ∧ ∀ i ∈ c.C.xs, IsUnitIn w.R (chartElement (K' := K') c (c.xA i)) := by
  obtain ⟨h1, h2, R', hR'A, hc⟩ := hw
  have hwX : w ∈ X'.F.tube X'.F.X := ⟨h1, h2, R', hAX hR'A, hc⟩
  have hpos := hM.pos (hM.self X'.F).1 (UntiltPointLift.isOpenSubspace_self X'.F) X'.F.idl (UntiltPointLift.isCosupportedIn_pullback_boundaryIdeal X'.F) hwX
  rw [hpi w ⟨h1, h2, R', hR'A, hc⟩] at hpos
  have hAR' : away (toricChart c.A (E : Set K')) f ≤ R' := (hB.spec_iff.1 hR'A).2.1
  have hxw : ∀ i, chartElement (K' := K') c (c.xA i) ∈ w.R := fun i => hc.1 (hAR' (chartElement_mem_away_toricChart _ _ _))
  refine ⟨hpos, fun i hi => isUnitIn_of_toFun_ne_zero w (hxw i) fun h0 => ?_⟩
  have hprod := toFun_prod_of_mem w Finset.univ (fun i => chartElement (K' := K') c (c.xA i) ^ c.C.α i)
    (fun i _ => pow_mem (hxw i) _)
  rw [chartBoundaryGenerator_eq_prod_chartElement_pow, hprod.2, Finset.prod_eq_zero (Finset.mem_univ i)] at hpos
  · exact lt_irrefl _ hpos
  · rw [(toFun_pow w (hxw i) _).2, h0, zero_pow (by have := c.C.α_pos i hi; omega)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.exists_isCentredAt_away_of_isMove (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hLaurentConstOnBall : LaurentPolynomialValueConstOnBall k) (hCy : UntiltFieldIsValued V) {N : ℕ}
    {c : ZariskiChart p F₀.π F₀.X} {E : Finset K'} (hE : ∀ χ ∈ E, IsLaurentMonomial c X'.v χ) {f : K'}
    (hFR : IsToricSum X' c E f) (hfT : f ∈ toricChart c.A (E : Set K')) (hf0 : f ≠ 0)
    {P Q : UntiltPoint V k K' t} {wP wQ : LocalSeminorm k K'} (hwP : P.LiesOver wP) (hwQ : Q.LiesOver wQ)
    {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O}
    (hlP : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) (hlQ : IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ')
    (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j') (hd1 : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < 1) (hQ : IsMove (some N) X' P Q false)
    (hxP : ∀ i ∈ c.C.xs, IsUnitIn wP.R (chartElement (K' := K') c (c.xA i))) (hvP : ∀ j, IsUnitIn wP.R (X'.v j))
    {R' : Subalgebra k K'} (hR'A : R' ∈ spec (away (toricChart c.A (E : Set K')) f)) (hcP : wP.IsCentredAt R') :
    ∃ R ∈ spec (away (toricChart c.A (E : Set K')) f), wQ.IsCentredAt R := by
  obtain ⟨hxQ, hvQ, hconst⟩ := toFun_eq_of_isMove_of_dist_lt_one hCy hwP hwQ hlP hlQ hd1 hQ hxP hvP
  obtain ⟨hR'T, hfU⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hfT hf0 hR'A
  obtain ⟨RT, hCenterMemSpec, hcQ⟩ := exists_center_mem_spec_toricChart_of_isMove hB hPt hE hwQ hR'T hcP hQ.2.1.1 hlQ hconst
  have hTR' : toricChart c.A (E : Set K') ≤ R' := (hB.spec_iff.1 hR'T).2.1
  obtain ⟨d, r, s, e, he0, hmem, hfs⟩ := hFR
  have hvQv : ∀ i, wQ.v (X'.v i) = wP.v (X'.v i) := fun i => (hconst _ (NormalizedBlowupToricChart.isLaurentMonomial_apply c X'.v i)).2
  have hfQ : wQ.v f = 1 :=
    seminorm_eq_one_of_isUnitIn_of_chartDistance_lt_one hLaurentConstOnBall hCy hwP hwQ hlP hlQ hsc hd1 hxP hxQ hvP hvQ hvQv hcP hTR' he0 hmem hfs hfU
  have hfRT : f ∈ RT := (hB.spec_iff.1 hCenterMemSpec).2.1 hfT
  have hU : IsUnitIn RT f := by
    by_contra hn
    have := ((hcQ.2 f hfRT).2).2 hn
    rw [hfQ] at this
    exact lt_irrefl _ this
  exact ⟨RT, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hfT hf0 hCenterMemSpec hU, hcQ⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
