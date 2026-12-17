import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.ResidueSubalgebraFactor
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.UnitMonomials
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.DescentDataAway
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.MonomialNorms
section
open NNReal Classical
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.untiltNorm_eq_of_mul_sub_mem (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) (Del a b m : S)
    (ha : IsUnit a) (hb : IsUnit b)
    (hr : Del * a - m * b ∈ Ideal.span {C.equation p}) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j Del) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j m) := by
  obtain ⟨-, hmul, -, -, -, -, hcong, -, -, hunit, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (j (C.equation p)) hd
  have h1 : j (Del * a) - j (m * b) ∈ Ideal.span {j (C.equation p)} := by
    rw [← map_sub]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hr
    rw [← hc, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have h2 := hcong _ _ h1
  rw [map_mul, map_mul, hmul, hmul, hunit _ (ha.map j), hunit _ (hb.map j), mul_one, mul_one] at h2
  exact h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.untiltNorm_monomial (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) {ξ : WittVector p O}
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (e : Fin n → ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (∏ l, C.coord l ^ e l)) = ∏ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (C.coord l)) ^ e l := by
  rw [map_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_prod V hξ]
  exact Finset.prod_congr rfl fun l _ => by rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_pow V hξ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.untiltNorm_monomial_lt_sq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) (τ : Fin n → O)
    (hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) (μ ν : Fin n → ℕ) (hαμ : ∀ l, C.α l = 2 * μ l + ν l)
    (hν : ∀ l ∈ C.xs, 1 ≤ ν l) (hμ0 : ∀ l, l ∉ C.xs → μ l = 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (∏ l, C.coord l ^ C.α l)) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (∏ l, C.coord l ^ μ l)) ^ 2 := by
  set ξ := j (C.equation p)
  obtain ⟨-, -, -, -, -, hle1, -, -, -, -, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hd
  set N : Fin n → ℝ≥0 := fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (C.coord l))
  have hxa : ∀ e : Fin n → ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (∏ l, C.coord l ^ e l)) = ∏ l, N l ^ e l :=
    fun e => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.untiltNorm_monomial V C j hd e
  rw [hxa, hxa]
  have hsplit : ∏ l, N l ^ C.α l = (∏ l, N l ^ μ l) ^ 2 * ∏ l, N l ^ ν l := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.prod_pow_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by rw [hαμ l, pow_add]
  have hlt1 : ∏ l, N l ^ C.α l < 1 := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_monomial_of_isLift V hl hd
    rw [hxa] at this
    rw [this]; exact hl.2.2
  obtain ⟨l0, hl0x, hl0⟩ : ∃ l ∈ C.xs, N l < 1 := by
    by_contra hcon
    push_neg at hcon
    apply (lt_irrefl (1 : ℝ≥0))
    calc (1 : ℝ≥0) = ∏ l, N l ^ C.α l := by
          symm; refine Finset.prod_eq_one fun l _ => ?_
          by_cases hx : l ∈ C.xs
          · have h1 : N l = 1 := le_antisymm (hle1 _) (hcon l hx)
            rw [h1, one_pow]
          · rw [C.α_zero l hx, pow_zero]
      _ < 1 := hlt1
  have hpos : 0 < ∏ l, N l ^ μ l := by
    refine Finset.prod_pos fun l _ => ?_
    by_cases hx : l ∈ C.xs
    · have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_coord_of_isLift V hl hd hx
      have hne : N l ≠ 0 := by
        change _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (C.coord l)) ≠ 0
        rw [e]; intro h; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.ne_zero_of_isLift_of_mem_logCoords V hl hx (V.eq_zero _ h)
      exact pow_pos (pos_iff_ne_zero.2 hne) _
    · rw [hμ0 l hx, pow_zero]; exact one_pos
  have hνlt : ∏ l, N l ^ ν l < 1 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l0)]
    calc N l0 ^ ν l0 * ∏ l ∈ Finset.univ.erase l0, N l ^ ν l ≤ N l0 ^ ν l0 * 1 := by
          gcongr
          exact Finset.prod_le_one' fun l _ => pow_le_one' (hle1 _) _
      _ < 1 := by
          rw [mul_one]
          exact pow_lt_one' hl0 (by have := hν l0 hl0x; omega)
  rw [hsplit]
  calc (∏ l, N l ^ μ l) ^ 2 * ∏ l, N l ^ ν l < (∏ l, N l ^ μ l) ^ 2 * 1 :=
        mul_lt_mul_of_pos_left hνlt (pow_pos hpos 2)
    _ = _ := mul_one _

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.MonomialNorms
