import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.OrderSeminormAtPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValueLeLiftsGivenEvalSeminorm.UntiltValuationLifts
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
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPointAtPrime
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_untilt_point_at_prime (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm V := by
  intro hF1 hAC n S' _ C' q q₀ hq hq₀ hle hFF hpq hpq₀ hπ hxs
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have : Algebra.EssFiniteType ℤ S' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValueLeLiftsGivenEvalSeminorm.chart_essFiniteType_int C'
  have : IsNoetherianRing S' := Algebra.EssFiniteType.isNoetherianRing ℤ S'
  let Q : Ideal (S' ⧸ q₀) := q.map (Ideal.Quotient.mk q₀)
  have hmemQ : ∀ s, Ideal.Quotient.mk q₀ s ∈ Q ↔ s ∈ q := fun s => Ideal.mem_quotient_iff_mem hle
  have hQp : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hle)
  have hQ : Q ≠ ⊥ := by
    intro h
    have h1 := (hmemQ (p : S')).2 hpq
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact hpq₀ h1
  obtain ⟨W, hWs, hW1, hW0, hWlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.exists_seminorm_lt_one_iff_mem_prime Q hQ
  let ws : S' → ℝ≥0 := fun s => W (Ideal.Quotient.mk q₀ s)
  have ws_mul : ∀ x y, ws (x * y) = ws x * ws y := fun x y => by
    show W _ = _; rw [map_mul]; exact hWs.2.2.1 _ _
  have ws_zero0 : ∀ s, ws s = 0 ↔ s ∈ q₀ := fun s => by
    show W _ = 0 ↔ _; rw [hW0, Ideal.Quotient.eq_zero_iff_mem]
  have ws_lt : ∀ s, ws s < 1 ↔ s ∈ q := fun s => by
    show W _ < 1 ↔ _; rw [hWlt, hmemQ]
  have hunit : ∀ s : S', IsUnit s → ws s = 1 := by
    intro s hs
    obtain ⟨u, rfl⟩ := hs
    have hm : ws u * ws ↑u⁻¹ = 1 := by
      rw [← ws_mul, Units.mul_inv]; show W _ = 1; rw [map_one]; exact hWs.2.1
    refine le_antisymm (hW1 _) (not_lt.1 fun hlt => ?_)
    have : ws u * ws ↑u⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' (hW1 _)) hlt
    rw [hm] at this; exact lt_irrefl _ this
  have hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm (fun x : Algebra.EssFiniteType.subalgebra ℤ S' => ws x) :=
    ⟨by show W _ = 0; rw [ZeroMemClass.coe_zero, map_zero]; exact hWs.1,
     by show W _ = 1; rw [OneMemClass.coe_one, map_one]; exact hWs.2.1,
     fun x y => by show W _ = W _ * W _; rw [MulMemClass.coe_mul, map_mul]; exact hWs.2.2.1 _ _,
     fun x y => by show W _ ≤ max (W _) (W _); rw [AddMemClass.coe_add, map_add]; exact hWs.2.2.2 _ _⟩
  have hp0 : ws ((p : Algebra.EssFiniteType.subalgebra ℤ S') : S') < 1 := by
    have e : ((p : Algebra.EssFiniteType.subalgebra ℤ S') : S') = (p : S') := by simp
    rw [e, ws_lt]; exact hpq
  obtain ⟨ξ, η0, hξ, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsPointOfSeminorm V hAC hF1 (Algebra.EssFiniteType.subalgebra ℤ S')
    (fun x => ws x) hs (fun x => hW1 _) hp0
  have hU : ∀ y : Algebra.EssFiniteType.submonoid ℤ S', IsUnit (η0 y) := by
    intro y
    have hy : IsUnit (algebraMap (Algebra.EssFiniteType.subalgebra ℤ S') S' y) :=
      (IsUnit.mem_submonoid_iff _).1 (Submonoid.mem_comap.1 y.2)
    have h1' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η0 y) = 1 := by rw [hn]; exact hunit _ hy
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
    have hy1 : ws (algebraMap (Algebra.EssFiniteType.subalgebra ℤ S') S' y) = 1 := hunit _ hy
    have hyn : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η0 y) = 1 := by rw [hn]; exact hy1
    rw [hy1, mul_one] at e2
    have e3 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ) e1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mul V ξ hN hξ, hyn, mul_one, hn] at e3
    rw [e3, e2]; rfl
  have hηz : ∀ s, η s = 0 ↔ s ∈ q₀ := fun s => by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_eq_zero_iff V ξ hN hξ, hη, ws_zero0]
  have hηFF : η (C'.equation p) = 0 := (hηz _).2 hFF
  have hηx' : ∀ i ∈ C'.xs, η (C'.coord i) ≠ 0 := fun i hi h => hxs i hi ((hηz _).1 h)
  have hηπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η (∏ i, C'.coord i ^ C'.α i)) < 1 := by rw [hη, ws_lt]; exact hπ
  obtain ⟨j, τ₀, hL, hjη, hspan⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsLiftOfUntiltPoint V n S' hAC C' ξ η hξ hηFF hηx' hηπ
  have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S' C' j τ₀ hL
  refine ⟨j, τ₀, hL, hd, fun s hs => ?_, fun s => ?_⟩
  · rw [hspan, ← Ideal.Quotient.eq_zero_iff_mem, hjη]; exact (hηz s).2 hs
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.untiltNorm_eq_of_span_eq V hspan, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V ξ hN hξ (j s), hjη, hη, ws_lt]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPointAtPrime
