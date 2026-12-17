import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.RankOneValuationCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.SupremaOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointsOfRankOnePoints.PointNorms
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointsOfRankOnePoints.untiltPoint_eq {V : Scheme.{u}} (U : V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (ξ : WittVector p O) (hjξ : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ})
    (η : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {ξ}))
    (hjη : ∀ s, Ideal.Quotient.mk (Ideal.span {ξ}) (j s) = η (Ideal.Quotient.mk _ s))
    (ηU : Γ(V, U) →+* (WittVector p O ⧸ Ideal.span {ξ}))
    (hη : Spec.map (CommRingCat.ofHom η) ≫ χ.c = Spec.map (CommRingCat.ofHom ηU) ≫ U.2.fromSpec) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j = Spec.map (CommRingCat.ofHom ((Ideal.quotEquivOfEq hjξ).symm.toRingHom.comp ηU)) ≫ U.2.fromSpec := by
  have hq : Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))) =
      (Ideal.quotEquivOfEq hjξ).symm.toRingHom.comp η := by
    apply Ideal.Quotient.ringHom_ext
    ext s
    simp only [RingHom.comp_apply, Ideal.quotientMap_mk, ← hjη, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint
  rw [hq, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hη, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointsOfRankOnePoints.exists_centred_pointHom {V : Scheme.{u}} (U : V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (ξ : WittVector p O) (hjξ : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ})
    (ηU : Γ(V, U) →+* (WittVector p O ⧸ Ideal.span {ξ}))
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j = Spec.map (CommRingCat.ofHom ((Ideal.quotEquivOfEq hjξ).symm.toRingHom.comp ηU)) ≫ U.2.fromSpec) :
    ∃ hU : (∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j hU = (Ideal.quotEquivOfEq hjξ).symm.toRingHom.comp ηU := by
  have hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1 := by
    intro z
    rw [h]
    exact (U.2.range_fromSpec).subset ⟨_, rfl⟩
  refine ⟨hU, ?_⟩
  have hl : IsOpenImmersion.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.range_untiltPoint_subset U χ j hU) =
      Spec.map (CommRingCat.ofHom ((Ideal.quotEquivOfEq hjξ).symm.toRingHom.comp ηU)) := by
    rw [← cancel_mono (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec, IsOpenImmersion.lift_fac, h]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom
  rw [hl, Spec.preimage_map]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointsOfRankOnePoints.pointNorm_eq (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) {V : Scheme.{u}} (U : V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    (hjξ : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ})
    (ηU : Γ(V, U) →+* (WittVector p O ⧸ Ideal.span {ξ})) (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1)
    (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j hU = (Ideal.quotEquivOfEq hjξ).symm.toRingHom.comp ηU) (a : Γ(V, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j hU a = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (ηU a) : ℝ) := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (ηU a)
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j hU a = Ideal.Quotient.mk _ x := by
    rw [hP, RingHom.comp_apply, ← hx]
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm Vp U χ j hU h1 hjξ, ← hx, (hC ξ hξ).1]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointsOfRankOnePoints.PointNorms
