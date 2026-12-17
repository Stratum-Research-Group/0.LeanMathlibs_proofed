import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.ChartSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.FiniteGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.GeometricSetup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.JacobianConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.DifferentialsBasis
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.AffineIdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.ChartGenerators
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.exists_jacobian_chart_generators : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.ExistsJacobianChartGenerators.{u} p := by
  intro E N h hN hh s X ρ hOv x hx
  obtain ⟨χ, χ'', Φ, ψ, hst, hoi, ⟨Tl, hTl, hAd⟩, hoi'', hxr, hPi, hψ, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.geometric_setup E N X ρ hOv x hx
  haveI := hoi
  haveI := hoi''
  obtain ⟨M, g, hg, hgen⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.exists_finite_generators χ E.I
  choose w c hwc using fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.division E N X ρ hOv χ χ'' Φ ψ hψ hc Tl hTl (g a) (hg a)
  set vinv : χ''.S := ↑(Φ.v_unit.unit⁻¹) with hvinv
  have hvv : vinv * Φ.v = 1 := Φ.v_unit.val_inv_mul
  set Dχ : χ.S → Fin χ.n → χ.S := fun z i =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differentialsBasis χ.C).repr (KaehlerDifferential.D ℤ χ.S z) i * χ.C.logCoordOrOne i with hDχ
  set σ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartSection χ'' with hσ
  have hψz : ∀ z, ψ (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (Φ.Φ z) := fun z => RingHom.congr_fun hψ z
  have hmem : ∀ a, σ (Ideal.Quotient.mk _ (Φ.Φ (g a))) ∈ (E.I.comap ρ).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ'') := by
    intro a
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.chartSection_mem
    rw [← hψz, ← Scheme.IdealSheafData.comap_comp, hc, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.mem_affineIdeal_comap ψ _ (hg a)
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ'', χ, M, Matrix.of fun a i => σ (Ideal.Quotient.mk _
      (Φ.Φ (Dχ (g a) i) - c a * vinv * Φ.Φ (Dχ (χ.C.equation p) i))),
    fun a => σ (Ideal.Quotient.mk _ (Φ.Φ (g a))), σ (Ideal.Quotient.mk _ (Φ.Φ Tl)), Tl, g,
    hoi, ⟨hxr, hst, hTl, hAd, hg, hgen, ?_⟩, hmem⟩
  intro O _ _ _ Vp hAC hSF χ' j' hc' ⟨χ₁, j₁, hst₁, hc₁, hI₁⟩ hU
  have hη := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.untiltPoint_factors_through_chart χ'' χ' j' hU
  obtain ⟨j'', hCh'', hsp'', hj''⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.witt_lift Vp hAC hSF E X ρ hOv.2.1 χ'' hPi χ' j' hc' χ₁ j₁ hst₁ hc₁ hI₁ _ hη
  have hpt : ∀ r : χ''.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ'') χ' j' hU (σ (Ideal.Quotient.mk _ r)) =
      Ideal.Quotient.mk (Ideal.span {j' (χ'.C.equation p)}) (j'' r) := fun r => (hj'' r).symm
  set j : χ.S →+* WittVector p O := j''.comp Φ.Φ with hjdef
  obtain ⟨⟨Jg, hJg⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) χ.n χ.S χ.C j
  obtain ⟨τ', hτ'⟩ := hCh''.1
  obtain ⟨⟨J'', hJ''⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) χ''.n χ''.S χ''.C j''
  obtain ⟨⟨τ, hτ, -⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.logLiftFunctoriality Vp χ.n χ.S χ''.n χ''.S χ.C χ''.C Φ j'' τ' J'' Jg hτ' hJ'' hJg
  have hCh : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j := ⟨⟨τ, hτ⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp χ.n χ.S χ.C j τ hτ⟩
  have hjE : j (χ.C.equation p) = j'' Φ.v * j'' (χ''.C.equation p) := by
    rw [hjdef, RingHom.comp_apply, Φ.map_relation, map_mul]
  have hv1 : j'' vinv * j'' Φ.v = 1 := by rw [← map_mul, hvv, map_one]
  have hspE : Ideal.span {j' (χ'.C.equation p)} = Ideal.span {j (χ.C.equation p)} := by
    rw [hjE, Ideal.span_singleton_mul_left_unit (Φ.v_unit.map j''), hsp'']
  have hring : ((Ideal.quotEquivOfEq hspE).toRingHom.comp
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ'') χ' j' hU).comp σ)).comp ψ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun z => ?_)
    simp only [RingHom.comp_apply]
    rw [hψz, hpt, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      Ideal.quotEquivOfEq_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk]
    rfl
  have hImg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' χ j := by
    refine ⟨hspE, ?_⟩
    rw [← hη, Category.assoc, hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, ← hring]
    simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have hdec : ∀ a, j (g a) = j Tl ^ (N - 1) * j'' (w a) + j'' (c a * vinv) * j (χ.C.equation p) := by
    intro a
    rw [hjE]
    simp only [hjdef, RingHom.comp_apply, hwc a, map_add, map_mul, map_pow]
    linear_combination (-(j'' (c a) * j'' (χ''.C.equation p))) * hv1
  refine ⟨j, Jg, fun a => j'' (w a), fun a => j'' (c a * vinv), hCh, hImg,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.in_neighborhood_of_generators Vp χ j hCh.2 E.I E.boundaryFunction N Tl hTl g _ _ hdec hgen, hJg, hdec, ?_, ?_, ?_⟩
  · intro a i
    simp only [Matrix.of_apply]
    rw [hpt]
    congr 1
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix, Matrix.of_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.linearPart_eq_basis_repr χ.C j Jg hJg, hDχ, hjdef, RingHom.comp_apply, map_sub,
      map_mul]
  · intro a
    rw [hpt, Ideal.Quotient.eq, hspE]
    have e : j'' (Φ.Φ (g a)) = j (g a) := rfl
    rw [e, hdec a, add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [hpt]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.ChartGenerators
