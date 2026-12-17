import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceAlongLogLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.TeichmullerSpans
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceInBall
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CorrespondenceChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JacobianNormLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
section
open NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_congr {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  have : ∀ c : O, Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O)) := by
    intro c
    rw [Ideal.span_insert, Ideal.span_insert, h]
  simp only [this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.span_singleton_isUnit_mul {u ξ : WittVector p O} (hu : IsUnit u) :
    Ideal.span {u * ξ} = Ideal.span {ξ} := by
  obtain ⟨u, rfl⟩ := hu
  exact Ideal.span_singleton_mul_left_unit u.isUnit ξ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNormMonoidHom {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) : WittVector p O →* ℝ≥0 where
  toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ
  map_one' := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  map_mul' := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_prod {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {ι : Type*} (s : Finset ι)
    (f : ι → WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (∏ i ∈ s, f i) = ∏ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (f i) :=
  map_prod (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNormMonoidHom V hξ) f s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_pow {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O) (k : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x ^ k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ^ k :=
  map_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNormMonoidHom V hξ) x k

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.mem_span_of_mul_mem_of_untiltNorm_ne_zero {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {a x : WittVector p O}
    (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ a ≠ 0)
    (h : a * x ∈ Ideal.span {ξ}) : x ∈ Ideal.span {ξ} := by
  obtain ⟨-, hmul, -, -, hzero, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ
  rw [← hzero] at h ⊢
  rw [hmul] at h
  exact (mul_eq_zero.1 h).resolve_left ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.isDistinguished_p : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (p : WittVector p O) :=
  ⟨0, 1, by simp [map_zero], isUnit_one, by simp [WittVector.teichmuller_zero]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_le_of_mem_span_singleton {x c : O} (h : x ∈ Ideal.span {c}) : V.v x ≤ V.v c := by
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [map_mul]
  exact mul_le_of_le_one_left (by positivity) (V.le_one d)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_p (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (p : WittVector p O) x = V.v (WittVector.constantCoeff x) := by
  obtain ⟨-, -, -, hle, -, -, -, -, hex, -⟩ :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (p : WittVector p O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.isDistinguished_p V)
  obtain ⟨c0, hc0⟩ := hex x
  apply le_antisymm
  · rw [hle]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.mem_span_teichmuller_natCast_of_constantCoeff_mem
    exact Ideal.mem_span_singleton_self _
  · rw [hc0]
    have : x ∈ Ideal.span ({WittVector.teichmuller p c0, (p : WittVector p O)} :
        Set (WittVector p O)) := (hle x c0).1 hc0.le
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_le_of_mem_span_singleton V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.constantCoeff_mem_span_of_mem_span_teichmuller_natCast c0 x this)

variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_one {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ 1 = 1 :=
  ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_coord_of_isLift {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀)
    {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {i : Fin n} (hi : i ∈ C.xs) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (C.coord i)) = V.v (τ₀ i) := by
  obtain ⟨hT, hmul, -, -, -, -, -, -, -, hunit, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ
  obtain ⟨w, hw, hjw⟩ := hj.1 i hi
  rw [hjw, hmul, hT, hunit w hw, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.ne_zero_of_isLift_of_mem_logCoords {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀)
    {i : Fin n} (hi : i ∈ C.xs) : τ₀ i ≠ 0 := by
  intro h0
  apply hj.2.1
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [h0]; exact zero_pow (by have := C.α_pos i hi; omega)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_monomial_of_isLift {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀)
    {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ₀ i ^ C.α i) := by
  rw [map_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_prod V hξ, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_pow V hξ, map_pow]
  by_cases hi : i ∈ C.xs
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_coord_of_isLift V hj hξ hi]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_monomial_ne_zero_of_isLift {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀)
    {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) ≠ 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_monomial_of_isLift V hj hξ]; intro h; exact hj.2.1 (V.eq_zero _ h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_logFactor_ne_zero {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀)
    {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (i : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (C.logCoordOrOne i)) ≠ 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
  split_ifs with hi
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_coord_of_isLift V hj hξ hi]; intro h; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.ne_zero_of_isLift_of_mem_logCoords V hj hi (V.eq_zero _ h)
  · rw [map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_one V hξ]; exact one_ne_zero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_congr {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} (j j' j'' : S →+* WittVector p O)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j'' (C.equation p)))
    (hsp : Ideal.span {j' (C.equation p)} = Ideal.span {j'' (C.equation p)})
    (hc : ∀ s, j' s - j'' s ∈ Ideal.span {j'' (C.equation p)}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j'' := by
  obtain ⟨-, -, -, -, -, -, hcongr, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_congr V hsp]
  congr 1; funext i
  rw [hcongr (j' (C.coord i) - j (C.coord i)) (j'' (C.coord i) - j (C.coord i))]
  rw [show j' (C.coord i) - j (C.coord i) - (j'' (C.coord i) - j (C.coord i)) = j' (C.coord i) - j'' (C.coord i) by ring]
  exact hc _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.equation_eq_of_cofactor_eq_zero {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} (hg : C.g = 0) : C.equation p = (p : S) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, hg]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_eq_tiltChartDist_of_cofactor_eq_zero {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} (hg : C.g = 0) (j j' : S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C (WittVector.constantCoeff.comp j) (WittVector.constantCoeff.comp j') := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist
  congr 1; funext i
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.equation_eq_of_cofactor_eq_zero hg, map_natCast, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_p, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_p]
  simp [map_sub]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_constantCoeff_lt_one_of_isDistinguished {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) :
    V.v (WittVector.constantCoeff ξ) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  rw [map_add, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_p_eq_zero, zero_mul, add_zero]; exact ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_constantCoeff_lt_one_of_untiltNorm_lt_one {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {x : WittVector p O}
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x < 1) :
    V.v (WittVector.constantCoeff x) < 1 := by
  obtain ⟨-, -, -, hle, -, -, -, -, hex, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ
  obtain ⟨c0, hc0⟩ := hex x
  have hm := (hle x c0).1 hc0.le
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hm
  rw [← hab, map_add, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller]
  refine lt_of_le_of_lt (V.v.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _))
      (by rw [← hc0]; exact hx)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_constantCoeff_lt_one_of_isDistinguished V hξ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_constantCoeff_lt_one_of_mem_span {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {x : WittVector p O}
    (hx : x ∈ Ideal.span {ξ}) :
    V.v (WittVector.constantCoeff x) < 1 := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_constantCoeff_lt_one_of_untiltNorm_lt_one V hξ
  rw [(((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.2.2.2.1 x).2 hx]; exact zero_lt_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_sub_constantCoeff_le_ballRadius {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ)
    {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (g : MvPowerSeries (Fin n) (WittVector p O)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (ψ g - MvPowerSeries.constantCoeff g) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.normLeRadiusOfConstantCoeffZero V n
    (g - algebraMap (WittVector p O) _ (MvPowerSeries.constantCoeff g)) ε ψ ξ
    (by simp [MvPowerSeries.algebraMap_apply]) hψ hξ
  rwa [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeffAlgHom :
    MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { (MvPowerSeries.constantCoeff :
      MvPowerSeries (Fin n) (WittVector p O) →+* WittVector p O) with
    commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeffAlgHom_apply (g : MvPowerSeries (Fin n) (WittVector p O)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeffAlgHom g = MvPowerSeries.constantCoeff g := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.isOpenUnitBallPoint_constantCoeffAlgHom : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V (fun _ : Fin n => (0 : O)) _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeffAlgHom :=
  ⟨fun _ => by simp, fun i => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeffAlgHom_apply, WittVector.teichmuller_zero]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.ballRadius_eq_zero_of_forall {ε : Fin n → O} (h : ∀ i, V.v (ε i) = 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε = 0 :=
  le_antisymm (Finset.sup_le fun i _ => le_of_eq (h i)) (by positivity)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
