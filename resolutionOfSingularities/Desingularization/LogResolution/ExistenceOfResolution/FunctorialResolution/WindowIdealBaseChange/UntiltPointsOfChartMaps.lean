import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.Gluing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceAlongLogLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.UntiltNormMatchingUpward
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.UntiltPointsOfChartMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.untiltNorm_of_isUnit (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {w : WittVector p O}
    (hw : IsUnit w) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ w = 1 := by
  obtain ⟨t1, t2, t3, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  obtain ⟨u, rfl⟩ := hw
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (u : WittVector p O) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ ((u⁻¹ : (WittVector p O)ˣ) : WittVector p O) = 1 := by
    rw [← t2, Units.mul_inv, ← map_one (WittVector.teichmuller p), t1, map_one]
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one Vp ξ (u : WittVector p O)
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one Vp ξ ((u⁻¹ : (WittVector p O)ˣ) : WittVector p O)
  by_contra hne
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (u : WittVector p O) < 1 := lt_of_le_of_ne h2 hne
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (u : WittVector p O) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ ((u⁻¹ : (WittVector p O)ˣ) : WittVector p O) < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt h3
  rw [h1] at this
  exact lt_irrefl _ this

variable {n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.monomial_eq_unit_mul_teichmuller (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} {j' : S' →+* WittVector p O} {τ₀' : Fin n' → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C' j' τ₀') (e : Fin n' → ℕ) (he : ∀ l ∉ C'.xs, e l = 0) :
    ∃ w : WittVector p O, IsUnit w ∧
      ∏ l, j' (C'.coord l) ^ e l = WittVector.teichmuller p (∏ l, τ₀' l ^ e l) * w := by
  have : ∀ l, ∃ w : WittVector p O, IsUnit w ∧
      j' (C'.coord l) ^ e l = WittVector.teichmuller p (τ₀' l ^ e l) * w := by
    intro l
    by_cases hl : l ∈ C'.xs
    · obtain ⟨w, hw, h⟩ := hL.1 l hl
      exact ⟨w ^ e l, hw.pow _, by rw [h, mul_pow, map_pow]⟩
    · exact ⟨1, isUnit_one, by simp [he l hl]⟩
  choose w hw using this
  refine ⟨∏ l, w l, ?_, ?_⟩
  · exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun l _ => (hw l).1)
  · rw [Finset.prod_congr rfl (fun l _ => (hw l).2), Finset.prod_mul_distrib, map_prod]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isLift_comp_logLift (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    {j' : S' →+* WittVector p O}
    {τ₀' : Fin n' → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C' j' τ₀') (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j' (C'.equation p))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C (j'.comp Φ.Φ) (fun i => ∏ l, τ₀' l ^ Φ.a i l) := by
  have hx : ∀ i ∈ C.xs, ∃ w : WittVector p O, IsUnit w ∧
      j' (Φ.Φ (C.coord i)) = WittVector.teichmuller p (∏ l, τ₀' l ^ Φ.a i l) * w := by
    intro i hi
    obtain ⟨w, hw, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.monomial_eq_unit_mul_teichmuller Vp hL (Φ.a i) (fun l hl => Φ.a_zero i l hl)
    refine ⟨w * j' (Φ.u i), hw.mul ((Φ.u_unit i).map j'), ?_⟩
    rw [Φ.hx i hi, map_mul, map_prod]
    simp only [map_pow]
    rw [h, mul_assoc]
  have hall : ∀ i, ∃ w : WittVector p O, IsUnit w ∧
      j' (Φ.Φ (C.coord i)) ^ C.α i = WittVector.teichmuller p ((∏ l, τ₀' l ^ Φ.a i l) ^ C.α i) * w := by
    intro i
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, hw, h⟩ := hx i hi
      exact ⟨w ^ C.α i, hw.pow _, by rw [h, mul_pow, map_pow]⟩
    · exact ⟨1, isUnit_one, by simp [C.α_zero i hi]⟩
  choose W hW using hall
  obtain ⟨w2, hw2, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.monomial_eq_unit_mul_teichmuller Vp hL C'.α (fun l hl => C'.α_zero l hl)
  have hkey : WittVector.teichmuller p (∏ i, (∏ l, τ₀' l ^ Φ.a i l) ^ C.α i) * ∏ i, W i =
      WittVector.teichmuller p (∏ l, τ₀' l ^ C'.α l) * (w2 * j' Φ.wπ) := by
    have := congrArg j' Φ.hπ
    simp only [map_prod, map_pow, map_mul] at this
    rw [Finset.prod_congr rfl (fun i _ => (hW i).2), Finset.prod_mul_distrib, ← map_prod] at this
    rw [this, h2, mul_assoc]
  have hWu : IsUnit (∏ i, W i) :=
    Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun i _ => (hW i).1)
  have hu2 : IsUnit (w2 * j' Φ.wπ) := hw2.mul (Φ.wπ_unit.map j')
  obtain ⟨t1, t2, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  have hv := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C'.equation p))) hkey
  rw [t2, t2, t1, t1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.untiltNorm_of_isUnit Vp hd hWu, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.untiltNorm_of_isUnit Vp hd hu2, mul_one, mul_one] at hv
  obtain ⟨-, hne, hlt⟩ := hL
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨w, hw, h⟩ := hx i hi
    exact ⟨w, hw, by rw [RingHom.comp_apply, h]⟩
  · intro h0
    apply hne
    apply Vp.eq_zero
    rw [← hv, h0, map_zero]
  · rw [hv]
    exact hlt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.untiltIdealNorm_comap_chart (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V V' : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V' p)
    (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ'.C) (φq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p}))
    (hq : φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ) (j' : χ'.S →+* WittVector p O)
    (KC : χ.Domain.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ'.asChartOfDomain j' (KC.comap (Spec.map (CommRingCat.ofHom φq))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ.asChartOfDomain (j'.comp Φ.Φ) KC := by
  obtain ⟨I, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf KC
  have hξ : Ideal.span {(j'.comp Φ.Φ) (χ.C.equation p)} = Ideal.span {j' (χ'.C.equation p)} := by
    rw [RingHom.comp_apply, Φ.map_relation, map_mul]
    exact Ideal.span_singleton_mul_left_unit ((Φ.v_unit).map j') _
  have h1 : ((_root_.Desingularization.Blowup.specIdealSheaf I).comap (Spec.map (CommRingCat.ofHom φq))).comap χ'.asChartOfDomain.c =
      _root_.Desingularization.Blowup.specIdealSheaf (I.map φq) := by
    show ((_root_.Desingularization.Blowup.specIdealSheaf I).comap (Spec.map (CommRingCat.ofHom φq))).comap (𝟙 _) = _
    rw [Scheme.IdealSheafData.comap_id, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap]
  have h2 : (_root_.Desingularization.Blowup.specIdealSheaf I).comap χ.asChartOfDomain.c = _root_.Desingularization.Blowup.specIdealSheaf I := by
    show (_root_.Desingularization.Blowup.specIdealSheaf I).comap (𝟙 _) = _
    rw [Scheme.IdealSheafData.comap_id]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ideal_norm_eq_sSup Vp _ χ'.asChartOfDomain j' (I.map φq) h1 (j' (χ'.C.equation p)) rfl (RingHom.id _) (fun w => rfl),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ideal_norm_eq_sSup Vp _ χ.asChartOfDomain (j'.comp Φ.Φ) I h2 (j' (χ'.C.equation p)) hξ (Ideal.quotEquivOfEq hξ).toRingHom
      (fun w => Ideal.quotEquivOfEq_mk hξ w)]
  congr 3
  refine (Ideal.map_map _ _).trans ?_
  congr 1
  apply Ideal.Quotient.ringHom_ext
  ext x
  have := RingHom.congr_fun hq x
  simp only [RingHom.comp_apply] at this
  show (Ideal.quotientMap (Ideal.span {j' (χ'.C.equation p)}) j' ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))) (φq (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) x)) =
    (Ideal.quotEquivOfEq hξ) (Ideal.quotientMap (Ideal.span {(j'.comp Φ.Φ) (χ.C.equation p)}) (j'.comp Φ.Φ)
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))
      (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) x))
  rw [this, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotEquivOfEq_mk]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.chart_maps_preserve_untilt_points_of_smooth_cancel (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.SmoothOfCompEtale.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.ChartMapsPreserveUntiltPoints.{u} p := by
  intro s X X' f hf χ L γ hχ χ' L' γ' hχ' Φ φq φb hq hb hc hsm
  refine ⟨?_, fun O _ _ _ Vp hAC hF j' τb' hj' hc' => ?_⟩
  · have h1 : Smooth (χ'.c ≫ f) := by
      have := χ'.et
      have := hf.1.1
      infer_instance
    rw [hc] at h1
    exact hSC _ _ _ _ χ.c χ.et h1
  · obtain ⟨⟨τ₀', hL'⟩, hd'⟩ := hj'
    have hFFe : (j'.comp Φ.Φ) (χ.C.equation p) = j' Φ.v * j' (χ'.C.equation p) := by
      rw [RingHom.comp_apply, Φ.map_relation, map_mul]
    have hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (τb'.comp φb) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb').comp Φ.Φ := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom
      rw [RingHom.comp_assoc, hb, ← RingHom.comp_assoc]
    have hR := fun KC => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.untiltIdealNorm_comap_chart Vp χ χ' Φ φq hq j' KC
    refine ⟨⟨⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isLift_comp_logLift Vp Φ hL' hd'⟩, ?_⟩, ?_, ?_, hR⟩
    · rw [hFFe]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.isDistinguished_isUnit_mul Vp ((Φ.v_unit).map j') hd'
    · rw [hch]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePullsBackAlongLogLift_of_untiltNormIsValuation Vp χ.n χ'.n χ.S χ'.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hAC χ.C χ'.C Φ j' τ₀' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') hL' hd' hc'
    · intro J
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.chartIdealUntiltNorm_self Vp χ' j' (J.comap f), ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.chartIdealUntiltNorm_self Vp χ (j'.comp Φ.Φ) J,
        ← Scheme.IdealSheafData.comap_comp, hc, Scheme.IdealSheafData.comap_comp, hR]
      rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.UntiltPointsOfChartMaps
