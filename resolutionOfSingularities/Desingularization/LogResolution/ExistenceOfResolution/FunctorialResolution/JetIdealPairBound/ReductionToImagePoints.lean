import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ImagePointConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.PowerBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ValuationIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ReductionToImagePoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.global_section_image_mem_comap {X Y : Scheme.{u}} [IsAffine X] (f : X ⟶ Y) (g : Γ(Y, ⊤)) :
    f.appTop g ∈ ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).comap f).ideal ⟨⊤, isAffineOpen_top X⟩ := by
  rw [Scheme.IdealSheafData.comap, Scheme.Hom.ker_apply]
  show ((pullback.fst f _).appTop).hom (f.appTop g) = 0
  have e := congrArg (fun φ => (Scheme.Hom.appTop φ).hom g)
    (pullback.condition (f := f) (g := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).subschemeι))
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at e
  rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.subschemeι_global_section_eq_zero, map_zero]

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.le_untiltIdealNorm_span (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (g : Γ(V, ⊤)) {Tl : χ.S} (hT : χ.IsLiftOfSection g Tl) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_le_untiltIdealNorm Vp χ j _ ⟨χ.c.appTop g, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.global_section_image_mem_comap χ.c g, hT⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.functionNorm_eq_untiltIdealNorm_span (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (g : Γ(V, ⊤)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j g : ℝ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})) := by
  obtain ⟨Tl, hTl⟩ := Ideal.Quotient.mk_surjective
    ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop g))
  have hT : χ.IsLiftOfSection g Tl := hTl.symm
  refine le_antisymm ?_ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltIdealNorm_span_le Vp χ j g hT).trans (by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltNorm_lift_le_functionNorm Vp χ j g hT))
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j g ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) := by
    refine csSup_le ⟨_, Tl, hT, rfl⟩ ?_
    rintro r ⟨T', hT', rfl⟩
    have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.le_untiltIdealNorm_span Vp χ j g hT').trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltIdealNorm_span_le Vp χ j g hT)
    exact_mod_cast this
  exact (by exact_mod_cast this : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j g : ℝ) ≤ _).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.le_untiltIdealNorm_span Vp χ j g hT)

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltIdealNorm_boundary_mem_Ioo (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (π : V.IdealSheafData) {ι : Type} (B : ι → Set V) (hχ : χ.IsStrict π B) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) :
    0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j π ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j π < 1 := by
  have he : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j π = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ i, χ.C.coord i ^ χ.C.α i)) : ℝ) :=
    le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_le_of_span Vp χ j π _ hχ.1)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_le_untiltIdealNorm Vp χ j π (by rw [hχ.1]; exact Ideal.subset_span rfl))
  obtain ⟨⟨τ, hL⟩, hD⟩ := hj
  have hfac : ∀ i, ∃ u : (WittVector p O)ˣ,
      j (χ.C.coord i ^ χ.C.α i) = WittVector.teichmuller p (τ i ^ χ.C.α i) * u := by
    intro i
    by_cases hi : i ∈ χ.C.xs
    · obtain ⟨w, hw, hwe⟩ := hL.1 i hi
      exact ⟨hw.unit ^ χ.C.α i, by rw [map_pow, hwe, mul_pow, map_pow, Units.val_pow_eq_pow_val, IsUnit.unit_spec]⟩
    · exact ⟨1, by rw [χ.C.α_zero i hi]; simp⟩
  choose u hu using hfac
  have hprod : j (∏ i, χ.C.coord i ^ χ.C.α i) =
      WittVector.teichmuller p (∏ i, τ i ^ χ.C.α i) * ((∏ i, u i : (WittVector p O)ˣ) : WittVector p O) := by
    rw [map_prod, Finset.prod_congr rfl (fun i _ => hu i), Finset.prod_mul_distrib, map_prod, Units.coe_prod]
  rw [he, hprod, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hD _ (Units.isUnit _)]
  refine ⟨?_, by exact_mod_cast hL.2.2⟩
  have hne : Vp.v (∏ i, τ i ^ χ.C.α i) ≠ 0 := fun h0 => hL.2.1 (Vp.eq_zero _ h0)
  exact_mod_cast pos_iff_ne_zero.2 hne

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.isImage_of_sameUntiltPoint {W V : Scheme.{u}} (ρ : W ⟶ V) (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (j' : χ'.S →+* WittVector p O)
    (χ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j₀ : χ₀.S →+* WittVector p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' χ₀ j₀) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₀ χ j₀ j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' χ j := by
  obtain ⟨h, hc⟩ := h1
  obtain ⟨h', hc'⟩ := h2
  refine ⟨h.trans h', ?_⟩
  have e : (Ideal.quotEquivOfEq (h.trans h')).toRingHom =
      (Ideal.quotEquivOfEq h').toRingHom.comp (Ideal.quotEquivOfEq h).toRingHom := by
    ext x
    simp [Ideal.quotEquivOfEq_mk]
  rw [e, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hc]
  exact hc'

end

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.exists_adapted_image_point_of_exists_image_point (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ExistsImageUntiltPoint.{u} p) (hAd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsAdaptedStrictChart.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ExistsAdaptedImageUntiltPoint.{u} p := by
  intro E N s X ρ hU O _ _ _ Vp hAC hF1 χ' j' hχ' hj'
  obtain ⟨χ₀, j₀, hj₀, hIm₀⟩ := hP E N s X ρ hU O Vp hAC hF1 χ' j' hχ' hj'
  have hn : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ₀ j₀ E.boundaryFunction : ℝ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' X.π := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.functionNorm_eq_untiltIdealNorm_span, hU.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp ρ _ χ' j' χ₀ j₀ hIm₀]
  obtain ⟨h0, h1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltIdealNorm_boundary_mem_Ioo Vp χ' j' X.π X.B hχ' hj'
  obtain ⟨χ, j, hst, hj, hA, hSP⟩ := hAd E O Vp hAC hF1 χ₀ j₀ hj₀
    (by rw [← NNReal.coe_lt_coe, hn]; exact_mod_cast h0) (by rw [← NNReal.coe_lt_coe, hn]; exact_mod_cast h1)
  exact ⟨χ, j, hst, hj, hA, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.isImage_of_sameUntiltPoint ρ χ' j' χ₀ j₀ χ j hIm₀ hSP⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.jet_ideal_pair_bound_of_image_points (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ExistsImageUntiltPoint.{u} p) (hAd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsAdaptedStrictChart.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairBound.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.jet_ideal_pair_bound hS (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.exists_adapted_image_point_of_exists_image_point hP hAd)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ReductionToImagePoints
