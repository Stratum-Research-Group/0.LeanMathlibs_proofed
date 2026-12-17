import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryValuationConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValueLeLiftsGivenEvalSeminorm.UntiltValuationLifts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormWithTopPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationPoints
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untilt_valuation_points (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltLiftOfValuation V := by
  intro hAC hF1 n S' _ C' k L _ _ _ β w hw hFF _hp h1 hπ0 hπlt
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have top : ∀ x : L, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  have hunit : ∀ s : S', IsUnit s → w.v (β s) = 1 := by
    intro s hs
    obtain ⟨u, rfl⟩ := hs
    have hm : w.v (β u) * w.v (β ↑u⁻¹) = 1 := by
      rw [← w.mul _ (top _) _ (top _), ← map_mul, Units.mul_inv, map_one, w.one]
    have ha := h1 u
    have hb := h1 ↑u⁻¹
    have ha0 := w.nonneg (β u)
    by_contra hne
    have hlt : w.v (β u) < 1 := lt_of_le_of_ne ha hne
    have : w.v (β u) * w.v (β ↑u⁻¹) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right ha0 hb) hlt
    linarith
  have hpe : β (p : S') = β (∏ l, C'.coord l ^ C'.α l) * β C'.g := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub]; exact hFF
  let ws : S' → ℝ≥0 := fun s => ⟨w.v (β s), w.nonneg _⟩
  have ws_mul : ∀ x y, ws (x * y) = ws x * ws y := fun x y => Subtype.ext (by
    show w.v (β (x * y)) = w.v (β x) * w.v (β y)
    rw [map_mul, w.mul _ (top _) _ (top _)])
  have ws_add : ∀ x y, ws (x + y) ≤ max (ws x) (ws y) := fun x y => by
    rw [← NNReal.coe_le_coe, NNReal.coe_max]
    show w.v (β (x + y)) ≤ max (w.v (β x)) (w.v (β y))
    rw [map_add]; exact w.add _ (top _) _ (top _)
  have ws_zero : ws 0 = 0 := Subtype.ext (by
    show w.v (β 0) = 0
    rw [map_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_zero w)
  have ws_one : ws 1 = 1 := Subtype.ext (by
    show w.v (β 1) = 1
    rw [map_one]; exact w.one)
  have ws_le : ∀ s, ws s ≤ 1 := fun s => by
    rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact h1 s
  have ws_p : ws (p : S') < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    show w.v (β (p : S')) < 1
    rw [hpe, w.mul _ (top _) _ (top _)]
    calc w.v (β (∏ l, C'.coord l ^ C'.α l)) * w.v (β C'.g)
        ≤ w.v (β (∏ l, C'.coord l ^ C'.α l)) * 1 := mul_le_mul_of_nonneg_left (h1 _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hπlt
  have : Algebra.EssFiniteType ℤ S' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValueLeLiftsGivenEvalSeminorm.chart_essFiniteType_int C'
  have hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm (fun x : Algebra.EssFiniteType.subalgebra ℤ S' => ws x) :=
    ⟨ws_zero, ws_one, fun x y => ws_mul x y, fun x y => ws_add x y⟩
  have hp0 : ws ((p : Algebra.EssFiniteType.subalgebra ℤ S') : S') < 1 := by
    have e : ((p : Algebra.EssFiniteType.subalgebra ℤ S') : S') = (p : S') := by simp
    rw [e]; exact ws_p
  obtain ⟨ξ, η0, hξ, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsPointOfSeminorm V hAC hF1
    (Algebra.EssFiniteType.subalgebra ℤ S') (fun x => ws x) hs (fun x => ws_le x) hp0
  have hU : ∀ y : Algebra.EssFiniteType.submonoid ℤ S', IsUnit (η0 y) := by
    intro y
    have hy : IsUnit (algebraMap (Algebra.EssFiniteType.subalgebra ℤ S') S' y) :=
      (IsUnit.mem_submonoid_iff _).1 (Submonoid.mem_comap.1 y.2)
    have h1' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η0 y) = 1 := by rw [hn]; exact Subtype.ext (hunit _ hy)
    obtain ⟨c, hc1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.exists_eq_mul_of_untiltRingNorm_le V ξ hN hξ 1 (η0 y)
      (by rw [h1', _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_one V ξ hN hξ])
    exact IsUnit.of_mul_eq_one c hc1.symm
  obtain ⟨η, hηx⟩ : ∃ η : S' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ,
      ∀ x, η (algebraMap (Algebra.EssFiniteType.subalgebra ℤ S') S' x) = η0 x :=
    ⟨IsLocalization.lift hU, fun x => IsLocalization.lift_eq hU x⟩
  have hη : ∀ s : S', _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η s) = ws s := by
    intro s
    obtain ⟨x, y, rfl⟩ :=
      IsLocalization.exists_mk'_eq (S := S') (Algebra.EssFiniteType.submonoid ℤ S') s
    have e1 := congrArg η (IsLocalization.mk'_spec S' x y)
    rw [map_mul, hηx, hηx] at e1
    have e2 := congrArg ws (IsLocalization.mk'_spec S' x y)
    rw [ws_mul] at e2
    have hy : IsUnit (algebraMap (Algebra.EssFiniteType.subalgebra ℤ S') S' y) :=
      (IsUnit.mem_submonoid_iff _).1 (Submonoid.mem_comap.1 y.2)
    have hy1 : ws (algebraMap (Algebra.EssFiniteType.subalgebra ℤ S') S' y) = 1 :=
      Subtype.ext (hunit _ hy)
    have hyn : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η0 y) = 1 := by rw [hn]; exact hy1
    rw [hy1, mul_one] at e2
    have e3 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ) e1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mul V ξ hN hξ, hyn, mul_one, hn] at e3
    rw [e3, e2]; rfl
  have hηFF : η (C'.equation p) = 0 := by
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_eq_zero_iff V ξ hN hξ _).1 ?_
    rw [hη]
    exact Subtype.ext (by
      show w.v (β (C'.equation p)) = 0
      rw [hFF]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_zero w)
  have hβx : ∀ i ∈ C'.xs, β (C'.coord i) ≠ 0 := by
    intro i hi h
    have hne : β (∏ l, C'.coord l ^ C'.α l) ≠ 0 := by
      intro h0; rw [h0, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_zero w] at hπ0; exact lt_irrefl _ hπ0
    apply hne
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [map_pow, h]; exact zero_pow (by have := C'.α_pos i hi; omega))
  have hηx' : ∀ i ∈ C'.xs, η (C'.coord i) ≠ 0 := by
    intro i hi h
    have e := hη (C'.coord i)
    rw [h, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_eq_zero_iff V ξ hN hξ 0).2 rfl] at e
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_ne_zero_of_point_eq_top w hw (hβx i hi) (congrArg Subtype.val e).symm
  have hηπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η (∏ i, C'.coord i ^ C'.α i)) < 1 := by
    rw [hη, ← NNReal.coe_lt_coe, NNReal.coe_one]; exact hπlt
  obtain ⟨j, τ₀, hL, hjη, hspan⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsLiftOfUntiltPoint V n S' hAC C' ξ η hξ hηFF hηx' hηπ
  refine ⟨j, τ₀, hL, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S' C' j τ₀ hL, fun s => ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.untiltNorm_eq_of_span_eq V hspan, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V ξ hN hξ (j s), hjη, hη]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationPoints
