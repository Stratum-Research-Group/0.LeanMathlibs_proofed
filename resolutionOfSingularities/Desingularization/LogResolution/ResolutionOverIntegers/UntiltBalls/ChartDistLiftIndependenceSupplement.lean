import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependenceSupplement
section

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.ne_zero_of_mem_logCoords (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type w} [CommRing S] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
    {j : S →+* WittVector p O} {τ₀ : Fin n → O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) {i : Fin n}
    (hi : i ∈ C.xs) :
    τ₀ i ≠ 0 := by
  intro h0
  apply hj.2.1
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [h0]
  exact zero_pow (by have := C.α_pos i hi; omega)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.untiltNorm_logCoordOrOne_eq_and_coord_sub_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {n : ℕ} {S : Type w} [CommRing S]
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j₂ : S →+* WittVector p O) (τ₀ τ₂ : Fin n → O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀)
    (hj₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j₂ τ₂) {ξ ξ' : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (hξ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ')
    (hjj : ∀ s, j₂ s - j s ∈ Ideal.span {ξ}) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j₂ (C.logCoordOrOne i)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j (C.logCoordOrOne i)) ∧ 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j (C.logCoordOrOne i)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j₂ (C.coord i) - j (C.coord i)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' ξ * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (j (C.logCoordOrOne i)) := by
  obtain ⟨htm, hmul, -, -, hzero, -, hcong, -, -, hunit, -⟩ := hN ξ hξ
  obtain ⟨htm', hmul', -, -, -, hle1', -, -, -, hunit', -⟩ := hN ξ' hξ'
  by_cases hi : i ∈ C.xs
  · have hν : ∀ k : S →+* WittVector p O, k (C.logCoordOrOne i) = k (C.coord i) := fun k => by
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
    rw [hν, hν]
    obtain ⟨w, hw, hjt⟩ := hj.1 i hi
    obtain ⟨w₂, hw₂, hj₂t⟩ := hj₂.1 i hi
    have hτ0 : V.v (τ₀ i) ≠ 0 := fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.ne_zero_of_mem_logCoords V hj hi (V.eq_zero _ h)
    have hτ : V.v (τ₂ i) = V.v (τ₀ i) := by
      have := hcong _ _ (hjj (C.coord i))
      rwa [hjt, hj₂t, hmul, hmul, htm, htm, hunit _ hw, hunit _ hw₂, mul_one, mul_one] at this
    obtain ⟨e, he⟩ := V.dvd_of_le (τ₂ i) (τ₀ i) hτ.le
    have hdiff : j₂ (C.coord i) - j (C.coord i) =
        WittVector.teichmuller p (τ₀ i) * (WittVector.teichmuller p e * w₂ - w) := by
      rw [hjt, hj₂t, he, map_mul]
      ring
    have hz : WittVector.teichmuller p e * w₂ - w ∈ Ideal.span {ξ} := by
      have hm : WittVector.teichmuller p (τ₀ i) * (WittVector.teichmuller p e * w₂ - w) ∈
          Ideal.span {ξ} := by
        rw [← hdiff]
        exact hjj _
      have h0 := (hzero _).2 hm
      rw [hmul, htm] at h0
      exact (hzero _).1 ((mul_eq_zero.1 h0).resolve_left hτ0)
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hz
    refine ⟨?_, ?_, ?_⟩
    · rw [hjt, hj₂t, hmul', hmul', htm', htm', hunit' _ hw, hunit' _ hw₂, hτ]
    · rw [hjt, hmul', htm', hunit' _ hw, mul_one]
      exact pos_iff_ne_zero.2 hτ0
    · rw [hdiff, ← hz, hmul', hmul', hjt, hmul', htm', hunit' _ hw, mul_one]
      calc _ ≤ V.v (τ₀ i) * (1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' ξ) := by gcongr; exact hle1' z
        _ = _ := by ring
  · have hν : ∀ k : S →+* WittVector p O, k (C.logCoordOrOne i) = 1 := fun k => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
    rw [hν, hν, hunit' 1 isUnit_one]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (hjj (C.coord i))
    refine ⟨rfl, one_pos, ?_⟩
    rw [← hz, hmul', mul_one]
    calc _ ≤ 1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' ξ := by gcongr; exact hle1' z
      _ = _ := one_mul _

end

section

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDistIndepOfLift_of_chartEquationNormLeDist {n : ℕ} {S : Type w} [CommRing S] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (hB1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNormLeDist V n S) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (h12 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormSymmUltrametric V) (hLD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.EquationAtLiftIsDistinguished V n S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistIndepOfLift V n S := by
  intro hAC C j j₂ j' j'₂ τ₀ τ₂ τ₀' τ₂' hj hj₂ hj' hj'₂ hjj hj'j hSC hd
  have hξ := hLD C j τ₀ hj
  have hξ' := hLD C j' τ₀' hj'
  have hξ'₂ := hLD C j'₂ τ₂' hj'₂
  have hB := hB1 hAC C j j' τ₀ τ₀' hj hj' hSC hd
  have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.untiltNorm_eq_of_span_eq V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.span_singleton_eq_of_sub_mem_span V hN h12 hξ' hξ'₂ (hj'j _))
  have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.untiltNorm_logCoordOrOne_eq_and_coord_sub_le V hN C j j₂ τ₀ τ₂ hj hj₂ hξ hξ' hjj
  obtain ⟨-, -, hadd', -, -, -, hcong', -, -, -, -⟩ := hN _ hξ'
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist at hB ⊢
  rw [← hU]
  have hfun : (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j'₂ (C.coord i) - j₂ (C.coord i)) /
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j₂ (C.logCoordOrOne i))) =
      fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j₂ (C.coord i)) /
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.logCoordOrOne i)) := by
    funext i
    rw [(hD i).1, hcong' _ _ ?_]
    rw [show j'₂ (C.coord i) - j₂ (C.coord i) - (j' (C.coord i) - j₂ (C.coord i)) = j'₂ (C.coord i) - j' (C.coord i) by
      ring]
    exact hj'j _
  rw [hfun]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.sup_div_eq_of_le_max (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)))
    (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j₂ (C.coord i)))
    (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.logCoordOrOne i)))
    (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j₂ (C.coord i) - j (C.coord i))) _ hj.2.2 (fun i => (hD i).2.1)
    (fun i => ((hD i).2.2).trans (mul_le_mul_of_nonneg_right hB zero_le)) (fun i => ?_)
    (fun i => ?_)
  · rw [show j' (C.coord i) - j₂ (C.coord i) = (j' (C.coord i) - j (C.coord i)) - (j₂ (C.coord i) - j (C.coord i)) by
      ring]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.untiltNorm_sub_le_max V hN hξ' _ _
  · rw [show j' (C.coord i) - j (C.coord i) = (j' (C.coord i) - j₂ (C.coord i)) + (j₂ (C.coord i) - j (C.coord i)) by
      ring]
    exact hadd' _ _

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependenceSupplement
