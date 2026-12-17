import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.SupremaOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.AffineStructureMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.ValuationPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UncountablePerfectValuation
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.PointHoms
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.spec_map_pointHom_comp_fromSpec {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : Scheme.{u}} (U : V.affineOpens)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1) :
    Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j hU)) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom
  rw [CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.pointHom_unique {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : Scheme.{u}} (U : V.affineOpens)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1)
    (ψ : Γ(V, U.1) →+* (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))
    (h : Spec.map (CommRingCat.ofHom ψ) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j hU = ψ := by
  have e : Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j hU)) = Spec.map (CommRingCat.ofHom ψ) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    exact (IsOpenImmersion.lift_uniq _ _ _ _ h).symm
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.exists_chartUntiltPoint_of_valuation (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type}
    (B : ι → Set V) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (hχ : χ.IsStrict π B)
    (U : V.affineOpens) (w : Valuation Γ(V, U) ℝ≥0) (hw : ∀ a, w a ≤ 1)
    (P : PrimeSpectrum Γ(V, U)) (hP : ∀ a, w a < 1 ↔ a ∈ P.asIdeal) (hπP : π.ideal U ≤ P.asIdeal)
    (hπw : ∃ a ∈ π.ideal U, w a ≠ 0) (hPχ : U.2.fromSpec.base P ∈ Set.range χ.c.base) :
    ∃ (O : Type u) (_ : CommRing O) (_ : CharP O p) (_ : PerfectRing O p) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp ∧ ∃ j : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j ∧
        ∃ hU : (∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1), ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j hU a = (w a : ℝ) := by
  obtain ⟨O, _, _, _, Vp, hAC, hF1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.existsUncountablePerfectValuation.{u} p
  have hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hpU : ((p : ℕ) : Γ(V, U)) ∈ π.ideal U := hV.2.2.2.2.2.1 U
  have hwp : w ((p : ℕ) : Γ(V, U)) < 1 := (hP _).2 (hπP hpU)
  obtain ⟨ξ, hξ, ηU, hηU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_untilt_point_of_valuation O Vp hAC hF1 Γ(V, U) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnAffine s U) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnAffine_finiteType s U hV.2.1) w hw hwp
  let m : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal Vp ξ hC hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal_isPrime Vp ξ hC hξ⟩
  let ψ : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) ⟶ V := Spec.map (CommRingCat.ofHom ηU) ≫ U.2.fromSpec
  have hm : PrimeSpectrum.comap ηU m = P := by
    ext a
    show ηU a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal Vp ξ hC hξ ↔ a ∈ P.asIdeal
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.mem_normLtOneIdeal_iff, hηU, ← hP]
  have hψm : ψ.base m ∈ Set.range χ.c.base := by
    have : ψ.base m = U.2.fromSpec.base P := by rw [← hm]; rfl
    rw [this]; exact hPχ
  obtain ⟨η, hη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.etale_maps_lift_untilt_points O Vp hAC hF1 ξ hξ V _ χ.c χ.et ψ m (fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.mem_normLtOneIdeal_iff Vp ξ hC hξ x) hψm
  set g : χ.S ⧸ Ideal.span {χ.C.equation p} := Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i) with hg
  obtain ⟨Iπ, hIπs, hIπ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_globalIdealOfSpec_comap_eq U χ.c η ηU hη π
  have hIπg : Iπ = Ideal.span {g} := by
    apply SetLike.coe_injective; rw [← hIπs]; exact hχ.1
  rw [hIπg, Ideal.map_span, Set.image_singleton] at hIπ
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (η g) < 1 := by
    have hmem : η g ∈ Ideal.span {η g} := Ideal.subset_span rfl
    rw [hIπ] at hmem
    have hle : (π.ideal U).map ηU ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal Vp ξ hC hξ := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (ηU a) < 1
      rw [hηU]; exact (hP a).2 (hπP ha)
    exact hle hmem
  have hpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (η g) := by
    obtain ⟨a, ha, hw0⟩ := hπw
    have hmem : ηU a ∈ Ideal.span {η g} := by rw [hIπ]; exact Ideal.mem_map_of_mem _ ha
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hmem
    have h' : w a ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (η g) := by
      rw [← hηU, ← hr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_mul Vp ξ hC hξ]
      exact mul_le_of_le_one_left (by positivity) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_le_one Vp ξ hC hξ r)
    exact lt_of_lt_of_le (pos_iff_ne_zero.2 hw0) h'
  obtain ⟨j, hj, hjξ, hjη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift p V χ O Vp hAC hF1 ξ hξ η
    ⟨Function.surjInv Ideal.Quotient.mk_surjective (η g), Function.surjInv_eq _ _, hpos, hlt⟩
  refine ⟨O, inferInstance, inferInstance, inferInstance, Vp, hAC, hF1, j, hj, ?_⟩
  let e : (WittVector p O ⧸ Ideal.span {ξ}) →+* (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) :=
    (Ideal.quotEquivOfEq hjξ.symm).toRingHom
  have he : ∀ b, e (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ b := fun b => Ideal.quotEquivOfEq_mk _ _
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j = Spec.map (CommRingCat.ofHom (e.comp η)) ≫ χ.c := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint
    congr 2
    congr 1
    apply Ideal.Quotient.ringHom_ext
    ext s
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, Ideal.quotientMap_mk, ← hjη s, he]
  have hfac : Spec.map (CommRingCat.ofHom (e.comp ηU)) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by
    rw [h1, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc,
      Category.assoc, hη]
  have hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1 := by
    intro z
    rw [← hfac]
    show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec).base ((Spec.map (CommRingCat.ofHom (e.comp ηU))).base z) ∈ U.1
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).range_fromSpec.subset (Set.mem_range_self _)
  refine ⟨hU, fun a => ?_⟩
  have hpt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j hU = e.comp ηU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.pointHom_unique U χ j hU _ hfac
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm
  rw [hpt, RingHom.comp_apply]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (ηU a)
  rw [← hb, he, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_span Vp hjξ, ← (hC ξ hξ).1, hb, hηU]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.PointHoms
