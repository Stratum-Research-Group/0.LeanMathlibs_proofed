import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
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
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValueLeLiftsGivenEvalSeminorm.UntiltValuationLifts
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValueLeLiftsGivenEvalSeminorm.chart_essFiniteType_int {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : Algebra.EssFiniteType ℤ S := by
  let _ := C.τ.toAlgebra
  have _ : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S := C.eft
  exact Algebra.EssFiniteType.comp ℤ (MvPolynomial (Fin n) ℤ) S

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untilt_valuation_lifts (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValueLeLiftsGivenEvalSeminorm V Λ := by
  intro hF1 hAC K _ _ _ n S' _ C' A' σ' R a b _hsurj hker hR hxs hπ hlift w hw hc
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have top : ∀ x : K, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  obtain ⟨q, -, rfl⟩ := hR
  have hAR : ∀ x ∈ A', x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have h1 : ∀ s : S', w.v ((σ' s : A') : K) ≤ 1 := fun s => (hc.2 _ (hAR _ (σ' s).2)).1
  have hunit : ∀ s : S', IsUnit s → w.v ((σ' s : A') : K) = 1 := by
    intro s hs
    obtain ⟨u, rfl⟩ := hs
    have hm : ((σ' u : A') : K) * ((σ' ↑u⁻¹ : A') : K) = 1 := by
      rw [← Subalgebra.coe_mul, ← map_mul, Units.mul_inv, map_one, Subalgebra.coe_one]
    have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q) ((σ' u : A') : K) :=
      ⟨hAR _ (σ' u).2, left_ne_zero_of_mul_eq_one hm,
        by rw [inv_eq_of_mul_eq_one_right hm]; exact hAR _ (σ' _).2⟩
    have hcu := hc.2 _ hu.1
    exact le_antisymm hcu.1 (not_lt.1 fun hlt => hcu.2.1 hlt hu)
  have hπ0 : ((σ' (∏ l, C'.coord l ^ C'.α l) : A') : K) ≠ 0 := by
    rw [map_prod, SubmonoidClass.coe_finsetProd, Finset.prod_ne_zero_iff]
    intro i _
    by_cases hi : i ∈ C'.xs
    · rw [map_pow, SubmonoidClass.coe_pow]; exact pow_ne_zero _ (hxs i hi)
    · rw [C'.α_zero i hi, pow_zero, map_one, OneMemClass.coe_one]; exact one_ne_zero
  have hπlt : w.v ((σ' (∏ l, C'.coord l ^ C'.α l) : A') : K) < 1 := (hc.2 _ hπ.1).2.2 hπ.2
  have hFF : σ' (C'.equation p) = 0 := by
    rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self _
  have hpe : σ' (p : S') = σ' (∏ l, C'.coord l ^ C'.α l) * σ' C'.g := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub]; exact hFF
  let ws : S' → ℝ≥0 := fun s => ⟨w.v ((σ' s : A') : K), w.nonneg _⟩
  have ws_mul : ∀ x y, ws (x * y) = ws x * ws y := fun x y => Subtype.ext (by
    show w.v ((σ' (x * y) : A') : K) = w.v ((σ' x : A') : K) * w.v ((σ' y : A') : K)
    rw [map_mul, Subalgebra.coe_mul, w.mul _ (top _) _ (top _)])
  have ws_add : ∀ x y, ws (x + y) ≤ max (ws x) (ws y) := fun x y => by
    rw [← NNReal.coe_le_coe, NNReal.coe_max]
    show w.v ((σ' (x + y) : A') : K) ≤ max (w.v ((σ' x : A') : K)) (w.v ((σ' y : A') : K))
    rw [map_add, Subalgebra.coe_add]; exact w.add _ (top _) _ (top _)
  have ws_zero : ws 0 = 0 := Subtype.ext (by
    show w.v ((σ' 0 : A') : K) = 0
    rw [map_zero, Subalgebra.coe_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_zero w)
  have ws_one : ws 1 = 1 := Subtype.ext (by
    show w.v ((σ' 1 : A') : K) = 1
    rw [map_one, Subalgebra.coe_one]; exact w.one)
  have ws_le : ∀ s, ws s ≤ 1 := fun s => by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact h1 s
  have ws_p : ws (p : S') < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    show w.v ((σ' (p : S') : A') : K) < 1
    rw [hpe, Subalgebra.coe_mul, w.mul _ (top _) _ (top _)]
    calc w.v ((σ' (∏ l, C'.coord l ^ C'.α l) : A') : K) * w.v ((σ' C'.g : A') : K)
        ≤ w.v ((σ' (∏ l, C'.coord l ^ C'.α l) : A') : K) * 1 := mul_le_mul_of_nonneg_left (h1 _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hπlt
  have : Algebra.EssFiniteType ℤ S' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValueLeLiftsGivenEvalSeminorm.chart_essFiniteType_int C'
  have hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm (fun x : Algebra.EssFiniteType.subalgebra ℤ S' => ws x) :=
    ⟨ws_zero, ws_one, fun x y => ws_mul x y, fun x y => ws_add x y⟩
  have hp0 : ws ((p : Algebra.EssFiniteType.subalgebra ℤ S') : S') < 1 := by
    have e : ((p : Algebra.EssFiniteType.subalgebra ℤ S') : S') = (p : S') := by simp
    rw [e]; exact ws_p
  obtain ⟨ξ, η0, hξ, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsPointOfSeminorm V hAC hF1 (Algebra.EssFiniteType.subalgebra ℤ S')
    (fun x => ws x) hs (fun x => ws_le x) hp0
  have hU : ∀ y : Algebra.EssFiniteType.submonoid ℤ S', IsUnit (η0 y) := by
    intro y
    have hy : IsUnit (algebraMap (Algebra.EssFiniteType.subalgebra ℤ S') S' y) :=
      (IsUnit.mem_submonoid_iff _).1 (Submonoid.mem_comap.1 y.2)
    have h1' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η0 y) = 1 := by rw [hn]; exact Subtype.ext (hunit _ hy)
    obtain ⟨c, hc1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.exists_eq_mul_of_untiltRingNorm_le V ξ hN hξ 1 (η0 y) (by rw [h1', _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_one V ξ hN hξ])
    exact IsUnit.of_mul_eq_one c hc1.symm
  obtain ⟨η, hηx⟩ : ∃ η : S' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ, ∀ x, η (algebraMap (Algebra.EssFiniteType.subalgebra ℤ S') S' x) = η0 x :=
    ⟨IsLocalization.lift hU, fun x => IsLocalization.lift_eq hU x⟩
  have hη : ∀ s : S', _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η s) = ws s := by
    intro s
    obtain ⟨x, y, rfl⟩ := IsLocalization.exists_mk'_eq (S := S') (Algebra.EssFiniteType.submonoid ℤ S') s
    have e1 := congrArg η (IsLocalization.mk'_spec S' x y)
    rw [map_mul, hηx, hηx] at e1
    have e2 := congrArg ws (IsLocalization.mk'_spec S' x y)
    rw [ws_mul] at e2
    have hy : IsUnit (algebraMap (Algebra.EssFiniteType.subalgebra ℤ S') S' y) :=
      (IsUnit.mem_submonoid_iff _).1 (Submonoid.mem_comap.1 y.2)
    have hy1 : ws (algebraMap (Algebra.EssFiniteType.subalgebra ℤ S') S' y) = 1 := Subtype.ext (hunit _ hy)
    have hyn : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η0 y) = 1 := by rw [hn]; exact hy1
    rw [hy1, mul_one] at e2
    have e3 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ) e1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mul V ξ hN hξ, hyn, mul_one, hn] at e3
    rw [e3, e2]; rfl
  have hηFF : η (C'.equation p) = 0 := by
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_eq_zero_iff V ξ hN hξ _).1 ?_
    rw [hη]
    exact Subtype.ext (by
      show w.v ((σ' (C'.equation p) : A') : K) = 0
      rw [hFF, Subalgebra.coe_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_zero w)
  have hηx' : ∀ i ∈ C'.xs, η (C'.coord i) ≠ 0 := by
    intro i hi h
    have e := hη (C'.coord i)
    rw [h, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_eq_zero_iff V ξ hN hξ 0).2 rfl] at e
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_ne_zero_of_point_eq_top w hw (hxs i hi) (congrArg Subtype.val e).symm
  have hηπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η (∏ i, C'.coord i ^ C'.α i)) < 1 := by
    rw [hη, ← NNReal.coe_lt_coe, NNReal.coe_one]; exact hπlt
  obtain ⟨j, τ₀, hL, hjη, hspan⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsLiftOfUntiltPoint V n S' hAC C' ξ η hξ hηFF hηx' hηπ
  have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S' C' j τ₀ hL
  have hle := hlift j τ₀ hL hd
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.untiltNorm_eq_of_span_eq V hspan, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V ξ hN hξ (j a),
    ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V ξ hN hξ (j b), hjη, hjη, hη, hη] at hle
  exact NNReal.coe_le_coe.2 hle

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValueLeLiftsGivenEvalSeminorm.UntiltValuationLifts
