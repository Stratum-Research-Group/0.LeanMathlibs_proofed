import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.AffineStructureMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.ValuationPoints
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UncountablePerfectValuation
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ChartPoints
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_chart_point_of_valuation (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type}
    (B : ι → Set V) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (hχ : χ.IsStrict π B)
    (U : V.affineOpens) (w : Valuation Γ(V, U) ℝ≥0) (hw : ∀ a, w a ≤ 1)
    (P : PrimeSpectrum Γ(V, U)) (hP : ∀ a, w a < 1 ↔ a ∈ P.asIdeal) (hπP : π.ideal U ≤ P.asIdeal)
    (hπw : ∃ a ∈ π.ideal U, w a ≠ 0) (hPχ : U.2.fromSpec.base P ∈ Set.range χ.c.base) :
    ∃ (O : Type u) (_ : CommRing O) (_ : CharP O p) (_ : PerfectRing O p) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp ∧ ∃ j : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j ∧
        ∀ J : V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w J := by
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
  refine ⟨O, inferInstance, inferInstance, inferInstance, Vp, hAC, hF1, j, hj, fun J => ?_⟩
  obtain ⟨I1, hI1s, hI1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_globalIdealOfSpec_comap_eq U χ.c η ηU hη J
  have hset : {r | ∃ s : χ.S, Ideal.Quotient.mk _ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap χ.c) ∧
      r = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ)} = (fun x => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x : ℝ)) '' (η '' (I1 : Set _)) := by
    have hu : ∀ s : χ.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (η (Ideal.Quotient.mk _ s)) := by
      intro s
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltNorm_congr_span Vp hjξ, ← hjη, (hC ξ hξ).1]
    ext r
    simp only [Set.mem_image, hI1s]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨η (Ideal.Quotient.mk _ s), ⟨_, hs, rfl⟩, by rw [hu]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨s, hy, by rw [hu]⟩
  have hU : (fun a => (w a : ℝ)) '' (J.ideal U : Set Γ(V, U)) =
      (fun x => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x : ℝ)) '' (ηU '' (J.ideal U : Set Γ(V, U))) := by
    rw [Set.image_image]; simp only [hηU]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm
  rw [hset, hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.sSup_untiltRingNorm_span Vp ξ hC hξ _ (Set.Nonempty.image _ ⟨0, I1.zero_mem⟩),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.sSup_untiltRingNorm_span Vp ξ hC hξ _ (Set.Nonempty.image _ ⟨0, (J.ideal U).zero_mem⟩)]
  have e1 : Ideal.span (η '' (I1 : Set _)) = I1.map η := rfl
  have e2 : Ideal.span (ηU '' (J.ideal U : Set Γ(V, U))) = (J.ideal U).map ηU := rfl
  rw [e1, e2, hI1]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ChartPoints
