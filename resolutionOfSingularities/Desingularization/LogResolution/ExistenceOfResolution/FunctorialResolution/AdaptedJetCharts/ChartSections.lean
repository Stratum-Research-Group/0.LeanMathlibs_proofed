import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.FiniteGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.ExtendedIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.ImagePointsOnCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.MovesThroughChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.TransportConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.ChartSections
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c] : V.affineOpens :=
  ⟨χ.c.opensRange, isAffineOpen_opensRange χ.c⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.range_fromSpec_chartImage_subset {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c] :
    Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ)).fromSpec.base ⊆ Set.range χ.c.base := by
  rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ)).range_fromSpec]
  intro z hz
  exact hz

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartSection {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c] :
    (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* Γ(V, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ).1) :=
  (Spec.preimage (IsOpenImmersion.lift χ.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ)).fromSpec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.range_fromSpec_chartImage_subset χ))).hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartSection_spec {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c] :
    Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartSection χ)) ≫ χ.c = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ)).fromSpec := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartSection, CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.untiltPoint_factors_through_chart {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c] (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j' : χ'.S →+* WittVector p O)
    (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base z ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ).1) :
    Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ) χ' j' hU).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartSection χ))) ≫ χ.c = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.untiltPoint_eq_comp_fromSpec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ) χ' j' hU, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartSection_spec χ, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.witt_lift (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s)
    (ρ : X.V ⟶ E.EE) (hπ : X.π = E.boundaryIdeal.comap ρ) (χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (hPi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ'' X.π)
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (j' : χ'.S →+* WittVector p O) (hc' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j') (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p)
    (j₁ : χ₁.S →+* WittVector p O) (hst₁ : χ₁.IsStrictForRootedSetup E) (hc₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁) (hI₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' χ₁ j₁)
    (η : (χ''.S ⧸ Ideal.span {χ''.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}))
    (hη : Spec.map (CommRingCat.ofHom η) ≫ χ''.c = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j') :
    ∃ j'' : χ''.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ'' j'' ∧ Ideal.span {j'' (χ''.C.equation p)} = Ideal.span {j' (χ'.C.equation p)} ∧
      ∀ z, Ideal.Quotient.mk (Ideal.span {j' (χ'.C.equation p)}) (j'' z) = η (Ideal.Quotient.mk _ z) := by
  obtain ⟨h₁, hI⟩ := hI₁
  set qe := (Ideal.quotEquivOfEq h₁).toRingHom with hqe
  have hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X.π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j')) =
      (Ideal.span {η (Ideal.Quotient.mk _ (∏ i, χ''.C.coord i ^ χ''.C.α i))} : Set _) := by
    rw [← hη, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq η _ _ hPi
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((X.π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j')).comap (Spec.map (CommRingCat.ofHom qe))) =
      (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₁ j₁ (Ideal.Quotient.mk _ (∏ i, χ₁.C.coord i ^ χ₁.C.α i))} : Set _) := by
    rw [hπ, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc, hI, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq,
      Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq _ _ _ hst₁.1
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq qe _ _ hA
  have hspan := SetLike.coe_injective (hC.symm.trans hB)
  obtain ⟨τ₀, hτ, hne, hlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ₁ j₁ hc₁
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (η (Ideal.Quotient.mk _ (∏ i, χ''.C.coord i ^ χ''.C.α i)))
  have hna : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ'.C.equation p)) a = Vp.v (∏ i, τ₀ i ^ χ₁.C.α i) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.untiltNorm_congr_span Vp h₁ a, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ← Ideal.quotEquivOfEq_mk h₁ a]
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp _ (qe (Ideal.Quotient.mk _ a)) = _
    rw [ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_of_span_eq Vp _ hspan, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, hτ]
  have hpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ'.C.equation p)) a := by
    rw [hna]
    exact pos_iff_ne_zero.2 fun h0 => hne (Vp.eq_zero _ h0)
  obtain ⟨j'', hCh, hsp, hj⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift p X.V χ'' O Vp hAC hSF (j' (χ'.C.equation p)) hc'.2 η ⟨a, ha, hpos, hna ▸ hlt⟩
  exact ⟨j'', hCh, hsp, hj⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.ChartSections
