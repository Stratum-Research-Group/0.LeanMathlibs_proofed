import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.UltrametricNorms
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.UntiltNormArithmetic
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.CoordinateNorms
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

section
variable {n : ℕ} {S' : Type u} [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.coord_ne_zero {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} {j : S' →+* WittVector p O} {s : S' →+* O} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j s) {l : Fin n}
    (hl : l ∈ C.xs) : s (C.coord l) ≠ 0 := by
  intro h0
  apply hc.1.1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  apply Finset.prod_eq_zero (Finset.mem_univ l)
  rw [h0]
  exact zero_pow (by have := C.α_pos l hl; omega)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_coord_sub_teichmuller_lt {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} {j : S' →+* WittVector p O} {s : S' →+* O} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j s) {l : Fin n}
    (hl : l ∈ C.xs) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (C.coord l) - WittVector.teichmuller p (s (C.coord l))) < V.v (s (C.coord l)) := by
  have hpos : 0 < V.v (s (C.coord l)) :=
    pos_iff_ne_zero.2 (fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.coord_ne_zero V hc hl (V.eq_zero _ h))
  refine (hc.2.1 l hl).trans_lt ?_
  calc V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C s) * V.v (s (C.coord l)) < 1 * V.v (s (C.coord l)) := mul_lt_mul_of_pos_right hc.1.2 hpos
    _ = _ := one_mul _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_sub_teichmuller_le {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} {j : S' →+* WittVector p O} {s : S' →+* O} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j s)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) (s' : S') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j s' - WittVector.teichmuller p (s s')) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C s) :=
  ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd).2.2.2.1 (j s' - WittVector.teichmuller p (s s')) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C s) |>.2 (hc.2.2 s')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_sub_teichmuller_lt_one {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} {j : S' →+* WittVector p O} {s : S' →+* O} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j s)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) (s' : S') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j s' - WittVector.teichmuller p (s s')) < 1 :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_sub_teichmuller_le V hc hd s').trans_lt hc.1.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_coord_eq {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} {j : S' →+* WittVector p O} {s : S' →+* O} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j s)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) {l : Fin n} (hl : l ∈ C.xs) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (C.coord l)) = V.v (s (C.coord l)) := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_coord_sub_teichmuller_lt V hc hl
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_teichmuller V hd] at h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_eq_of_norm_sub_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_add_le V hd) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_neg V hd) h, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_teichmuller V hd]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_monomial_eq {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} {j : S' →+* WittVector p O} {s : S' →+* O} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j s)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) (e : Fin n → ℕ) (he : ∀ l, l ∉ C.xs → e l = 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (∏ l, C.coord l ^ e l)) = V.v (s (∏ l, C.coord l ^ e l)) := by
  rw [map_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_prod V hd, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_pow V hd, map_pow, map_pow]
  by_cases hl : l ∈ C.xs
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_coord_eq V hc hd hl]
  · rw [he l hl, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.val_coord_sub_lt_of_tiltChartDist {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} {j : S' →+* WittVector p O} {s σ : S' →+* O} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j s)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) (Del : S') (μ : Fin n → ℕ) (hμ : ∀ l, l ∉ C.xs → μ l = 0)
    (hnorm : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j Del) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (∏ l, C.coord l ^ μ l)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (∏ l, C.coord l ^ C.α l)) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (∏ l, C.coord l ^ μ l)) ^ 2)
    (hdb : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) s σ : ℝ) * V.v (s Del) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C s)) {l : Fin n} (hl : l ∈ C.xs) :
    V.v (σ (C.coord l) - s (C.coord l)) < V.v (s (C.coord l)) := by
  set N := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p))
  set M := V.v (s (∏ l, C.coord l ^ μ l)) with hMdef
  have hM : N (j (∏ l, C.coord l ^ μ l)) = M := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_monomial_eq V hc hd μ hμ
  have hxal : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C s = s (∏ l, C.coord l ^ C.α l) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer; rw [map_prod]; simp [map_pow]
  have hA : N (j (∏ l, C.coord l ^ C.α l)) = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C s) := by
    rw [hxal]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_monomial_eq V hc hd C.α C.α_zero
  have h1 : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C s) < M ^ 2 := by rw [← hA, ← hM]; exact hnorm.2
  have hM1 : M ≤ 1 := V.le_one _
  have hMpos : 0 < M := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0] at h1
    simp at h1
  have h2 : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C s) < M :=
    lt_of_lt_of_le h1 (by rw [sq]; exact mul_le_of_le_one_left (by positivity) hM1)
  have hDel : V.v (s Del) = M := by
    have hcl : N (WittVector.teichmuller p (s Del) - j Del) < N (j Del) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_comm N (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_neg V hd), hnorm.1, hM]
      exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_sub_teichmuller_le V hc hd Del) h2
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_eq_of_norm_sub_lt N (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_add_le V hd) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_neg V hd) hcl
    have e : N (WittVector.teichmuller p (s Del)) = V.v (s Del) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_teichmuller V hd _
    rw [← e, this, hnorm.1, hM]
  have hdb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) s σ * M ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C s) := by
    rw [← hDel]; exact_mod_cast hdb
  have hd1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) s σ < 1 := by
    have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) s σ * M < 1 * M := by
      rw [one_mul]; exact lt_of_le_of_lt hdb' h2
    exact lt_of_mul_lt_mul_right h3 (by positivity)
  have hle : V.v (σ (C.coord l) - s (C.coord l)) / V.v (s ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).logCoordOrOne l)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) s σ := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist
    exact Finset.le_sup
      (f := fun i => V.v (σ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).coord i) - s ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).coord i)) / V.v (s ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).logCoordOrOne i)))
      (Finset.mem_univ l)
  have hν : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).logCoordOrOne l = C.coord l := by
    show (if l ∈ C.xs then C.coord l else 1) = C.coord l
    rw [if_pos hl]
  rw [hν] at hle
  have hpos : 0 < V.v (s (C.coord l)) :=
    pos_iff_ne_zero.2 (fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.coord_ne_zero V hc hl (V.eq_zero _ h))
  rw [div_le_iff₀ hpos] at hle
  calc V.v (σ (C.coord l) - s (C.coord l)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) s σ * V.v (s (C.coord l)) := hle
    _ < 1 * V.v (s (C.coord l)) := mul_lt_mul_of_pos_right hd1 hpos
    _ = _ := one_mul _
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.CoordinateNorms
