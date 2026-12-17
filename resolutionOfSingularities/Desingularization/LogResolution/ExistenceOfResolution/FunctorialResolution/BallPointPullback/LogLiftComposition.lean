import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.MoveLiftProperties
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.LiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.BallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.ChartsOverWindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.LogLiftComposition
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.span_chart_equation_comp_logLift {n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S')
    (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (j : S' →+* WittVector p O) :
    Ideal.span {(j.comp Φ.Φ) (C.equation p)} = Ideal.span {j (C'.equation p)} := by
  rw [RingHom.comp_apply, Φ.map_relation, map_mul]
  exact Ideal.span_singleton_mul_left_unit (Φ.v_unit.map j) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.isChartUntiltPoint_comp_logLift (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V W : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ'.C)
    (j' : χ'.S →+* WittVector p O) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ (j'.comp Φ.Φ) := by
  obtain ⟨τ', hL'⟩ := hj'.1
  obtain ⟨J', hJ'⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) χ'.n χ'.S χ'.C j').1
  obtain ⟨J, hJ⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) χ.n χ.S χ.C (j'.comp Φ.Φ)).1
  obtain ⟨⟨τ, hL, -⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.logLiftFunctoriality Vp χ.n χ.S χ'.n χ'.S χ.C χ'.C Φ j' τ' J' J hL' hJ' hJ
  exact ⟨⟨τ, hL⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp χ.n χ.S χ.C _ τ hL⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.image_point_comp_logLift {V W : Scheme.{u}} (f : W ⟶ V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ''.C)
    (φq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ''.S ⧸ Ideal.span {χ''.C.equation p}))
    (hq : φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ)
    (hc : χ''.c ≫ f = Spec.map (CommRingCat.ofHom φq) ≫ χ.c) (j'' : χ''.S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver f χ'' j'' χ (j''.comp Φ.Φ) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction f χ'' χ Φ.Φ φq hq hc.symm j'' (j''.comp Φ.Φ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.span_chart_equation_comp_logLift χ.C χ''.C Φ j'').symm
    (fun s => by show j'' (Φ.Φ s) - j'' (Φ.Φ s) ∈ _; rw [sub_self]; exact zero_mem _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.definesSamePoint_of_chart_over {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n))
    (χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L'' : Fin s → Finset (Fin χ''.n)) (j : χ.S →+* WittVector p O)
    (j'' : χ''.S →+* WittVector p O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.IsLogLiftOver X χ L χ'' L'' j j'') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ χ'' j j'' := by
  obtain ⟨Φ, φq, -, hq, -, hc, -, -, hsd⟩ := h
  have hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 X.V) χ'' j'' χ j :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction (𝟙 X.V) χ'' χ Φ.Φ φq hq hc.symm j'' j
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.span_chart_equation_comp_logLift χ.C χ''.C Φ j'').symm.trans hsd.1.symm)
      (fun s => by rw [← neg_sub]; exact neg_mem (hsd.2 s))
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm χ'' χ j'' j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_of_imagePoint_id hI)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.untiltIdealNorm_of_principal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (K : V.IdealSheafData) (g : χ.S)
    (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap χ.c) = (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) g} : Set _)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j K = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j g) : ℝ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  rw [hK]
  refine IsGreatest.csSup_eq ⟨⟨g, Ideal.mem_span_singleton_self _, rfl⟩, ?_⟩
  rintro r ⟨s, hs, rfl⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hs
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul, Ideal.Quotient.eq] at ha
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.1 ha
  have hm : j s - j a' * j g ∈ Ideal.span {j (χ.C.equation p)} := by
    rw [Ideal.mem_span_singleton']
    refine ⟨j (-k), ?_⟩
    rw [← map_mul, ← map_mul, ← map_sub]
    congr 1
    linear_combination -hk
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_mod Vp _ hm]
  exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le Vp _ (j a') (j g)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.LogLiftComposition
