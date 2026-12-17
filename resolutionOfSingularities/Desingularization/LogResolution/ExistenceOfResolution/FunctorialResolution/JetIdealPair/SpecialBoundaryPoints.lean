import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.MovesThroughChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.SameUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.SpecialBoundaryPoints
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.specMap_quotEquivOfEq_self {R : Type u} [CommRing R] {I : Ideal R} (h : I = I) :
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) = 𝟙 _ := by
  have hid : (Ideal.quotEquivOfEq h).toRingHom = RingHom.id _ :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun s => by simp)
  rw [hid]
  exact Spec.map_id _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.untiltPoint_comp_eq_of_isImage {W V : Scheme.{u}} {ρ : W ⟶ V} {χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p} {j' : χ'.S →+* WittVector p O}
    {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} {j : χ.S →+* WittVector p O}
    (h : Ideal.span {j' (χ'.C.equation p)} = Ideal.span {j (χ.C.equation p)})
    (e : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' ≫ ρ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' ≫ ρ = Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h.symm).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by
  rw [← e, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.spec_map_quotEquivOfEq_comp h h.symm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.specMap_quotEquivOfEq_self, Category.id_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.comap_boundary_untiltPoint {W V : Scheme.{u}} (ρ : W ⟶ V) (π : V.IdealSheafData) (πW : W.IdealSheafData) (hπ : πW = π.comap ρ)
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (j' : χ'.S →+* WittVector p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _))
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' χ j) :
    πW.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j') = _root_.Desingularization.Blowup.specIdealSheaf (Ideal.span {(Ideal.Quotient.mk (Ideal.span {j' (χ'.C.equation p)})
      (j (∏ i, χ.C.coord i ^ χ.C.α i)))}) := by
  obtain ⟨h, e⟩ := hI
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.untiltPoint_comp_eq_of_isImage h e
  rw [hπ, ← Scheme.IdealSheafData.comap_comp, hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq]
  simp only [Scheme.IdealSheafData.comap_comp]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.comap_eq_specIdealSheaf_span π χ hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, Ideal.map_span,
    Ideal.map_span, Set.image_singleton, Set.image_singleton]
  congr 2

set_option maxHeartbeats 900000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_special_point_in_boundary (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) {W V : Scheme.{u}} (ρ : W ⟶ V)
    (π : V.IdealSheafData) (πW : W.IdealSheafData) (hπ : πW = π.comap ρ)
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (j' : χ'.S →+* WittVector p O) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j') (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _))
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' χ j) :
    ∃ x : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)})), (∀ y, y ⤳ x) ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base x ∈ (πW.support : Set W) ∧
      ∀ (χ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) [IsOpenImmersion χ₀.c], (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base x ∈ Set.range χ₀.c.base →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (πW.comap χ₀.c) =
          (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ i, χ₀.C.coord i ^ χ₀.C.α i)} : Set _) →
        ∃ j₀ : χ₀.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₀ j₀ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₀ χ' j₀ j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ₀ j₀ χ j := by
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.comap_boundary_untiltPoint ρ π πW hπ χ' j' χ j hs hI
  obtain ⟨h, e⟩ := hI
  obtain ⟨τ₀, hτ, hne, hlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ j hj
  have hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j' (χ'.C.equation p)) (Ideal.Quotient.mk _ (j (∏ i, χ.C.coord i ^ χ.C.α i))) = Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.untiltNorm_congr_span Vp h, hτ]
  have hq0 : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j' (χ'.C.equation p)) (Ideal.Quotient.mk _ (j (∏ i, χ.C.coord i ^ χ.C.α i))) := by
    rw [hq]; exact pos_iff_ne_zero.2 fun h0 => hne (Vp.eq_zero _ h0)
  have hq1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j' (χ'.C.equation p)) (Ideal.Quotient.mk _ (j (∏ i, χ.C.coord i ^ χ.C.α i))) < 1 := by
    rw [hq]; exact hlt
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj'.2
  refine ⟨IsLocalRing.closedPoint _, fun y => IsLocalRing.specializes_closedPoint y, ?_, ?_⟩
  · have h2 : IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}) ∈
        (πW.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j')).support := by
      rw [hb]
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.mem_support_specIdealSheaf_span (R := WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}) _ _ ?_
      show _ ∈ IsLocalRing.maximalIdeal _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp _ hj'.2]
      exact ne_of_lt hq1
    rw [Scheme.IdealSheafData.support_comap] at h2
    exact h2
  · intro χ₀ _ hx h₀
    obtain ⟨j₀, hCh₀, hsp₀, e₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_chart_untilt_point_through Vp hAC hSF πW (j' (χ'.C.equation p)) hj'.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j') _
      (fun y => IsLocalRing.specializes_closedPoint y) χ₀ hx h₀ _ hb hq0 hq1
    refine ⟨j₀, hCh₀, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_iff χ₀ χ' j₀ j').2 ⟨hsp₀, e₀⟩, hsp₀.trans h, ?_⟩
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.spec_map_quotEquivOfEq_comp hsp₀ h, Category.assoc, reassoc_of% e₀, e]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.SpecialBoundaryPoints
