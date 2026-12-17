import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.UntiltRingLocality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOfSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOffSupport
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.NonzeroOffBoundary
open AlgebraicGeometry CategoryTheory Topology
open scoped NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.untiltNorm_ne_zero {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {x : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ} (hx : x ≠ 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x ≠ 0 := by
  obtain ⟨-, hdom, hmul, hadd, hzero, halg, hle⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp ξ hξ
  rw [← halg]
  intro h0
  exact hx (IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) (by rw [(hzero _).1 h0, map_zero]))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.untiltNormNonzeroOffBoundary : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.UntiltNormNonzeroOffBoundary.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb hC O _ _ _ Vp hAC hF1 j hj hOyL P' hP'ν w h x hx
  have hdom : IsDomain (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isDomain_untiltRing Vp hj.2
  have hoff := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.map_genericPointOfSpec_not_mem_support X Vp χ L γ hC.2.2.2.2.2.1 j hj (ξ' := j (χ.C.equation p)) rfl
  have hid : (Ideal.quotEquivOfEq (rfl : Ideal.span {j (χ.C.equation p)} = Ideal.span {j (χ.C.equation p)})).toRingHom =
      RingHom.id _ := by
    ext y
    simp [Ideal.quotEquivOfEq_mk]
  rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at hoff
  set η := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec (p := p) (O := O) (ξ := j (χ.C.equation p))
  have hgZ : P'.base η ∉ ((X.π.comap ν).support : Set W) := by
    intro hm
    rw [Scheme.IdealSheafData.support_comap] at hm
    apply hoff
    rw [← hP'ν, Scheme.Hom.comp_apply]
    exact hm
  have hηc : η ⤳ IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) :=
    IsLocalRing.specializes_closedPoint η
  have hg : P'.base η ⤳ w := (hηc.map P'.continuous).trans h
  have hu := hx _ hg hgZ
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.untiltNorm_ne_zero Vp hj.2 (fun h0 => ?_)
  have h1 : P'.stalkMap (IsLocalRing.closedPoint _) (W.presheaf.stalkSpecializes h x) = 0 := by
    have : (Scheme.stalkClosedPointTo P').hom (W.presheaf.stalkSpecializes h x) =
        (stalkClosedPointIso _).hom.hom
          (P'.stalkMap (IsLocalRing.closedPoint _) (W.presheaf.stalkSpecializes h x)) := rfl
    rw [this] at h0
    exact (map_eq_zero_iff _ (stalkClosedPointIso _).commRingCatIsoToRingEquiv.injective).1 h0
  have key := Scheme.Hom.stalkSpecializes_stalkMap_apply P' η _ hηc (W.presheaf.stalkSpecializes h x)
  rw [h1, map_zero] at key
  have e : W.presheaf.stalkSpecializes (hηc.map P'.continuous) (W.presheaf.stalkSpecializes h x) =
      W.presheaf.stalkSpecializes hg x := by
    rw [← CategoryTheory.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]
  have hu' := hu.map (P'.stalkMap η).hom
  rw [← e] at hu'
  rw [key] at hu'
  exact not_isUnit_zero hu'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.NonzeroOffBoundary
