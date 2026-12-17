import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductionsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.MoveLiftAdditive
section

open NNReal

universe u w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
open WittVector

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.exists_teichmuller_decomposition (z : WittVector p O) :
    ∃ w : WittVector p O, z = teichmuller p (z.coeff 0) + (p : WittVector p O) * w := by
  set y := z - teichmuller p (z.coeff 0) with hy
  have hy0 : y.coeff 0 = 0 := by
    have h := (constantCoeff (p := p) (R := O)).map_sub z (teichmuller p (z.coeff 0))
    simp only [constantCoeff_apply, teichmuller_coeff_zero, sub_self] at h
    rw [hy]; exact h
  set y' : WittVector p O := WittVector.mk p (fun n => y.coeff (n + 1))
  have hV : verschiebung y' = y := by
    ext n
    cases n with
    | zero => rw [verschiebung_coeff_zero, hy0]
    | succ n => rw [verschiebung_coeff_succ]
  obtain ⟨w, hw⟩ := (frobenius_bijective p O).surjective y'
  refine ⟨w, ?_⟩
  have h2 := verschiebung_frobenius w
  rw [hw, hV] at h2
  rw [mul_comm, ← h2, hy]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.teichmuller_add_sub_mem (a b : O) : ∃ w : WittVector p O,
    WittVector.teichmuller p (a + b) - WittVector.teichmuller p a - WittVector.teichmuller p b
      = (p : WittVector p O) * w := by
  obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.exists_teichmuller_decomposition (p := p)
    (WittVector.teichmuller p (a + b) - WittVector.teichmuller p a - WittVector.teichmuller p b)
  have h0 : (WittVector.teichmuller p (a + b) - WittVector.teichmuller p a
      - WittVector.teichmuller p b).coeff 0 = 0 := by
    have h := (constantCoeff (p := p) (R := O)).map_sub
      (WittVector.teichmuller p (a + b) - WittVector.teichmuller p a) (WittVector.teichmuller p b)
    have h' := (constantCoeff (p := p) (R := O)).map_sub
      (WittVector.teichmuller p (a + b)) (WittVector.teichmuller p a)
    simp only [constantCoeff_apply, teichmuller_coeff_zero] at h h'
    rw [h, h']; ring
  rw [h0, teichmuller_zero, zero_add] at hw
  exact ⟨w, hw⟩

end

variable {nB : ℕ} {SB : Type w'} [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.moveLift_unit (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (N : ℕ) (j j₁ : SB →+* WittVector p O)
    (β : Fin nB → O)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N j β j₁) (i : Fin nB) :
    j₁ (CB.logCoordOrOne i) = j (CB.logCoordOrOne i) * (1 + j (∏ m, CB.coord m ^ (N * CB.α m)) *
      (if i ∈ CB.xs then WittVector.teichmuller p (β i) else 0)) := by
  by_cases hi : i ∈ CB.xs
  · rw [if_pos hi]
    have e : CB.logCoordOrOne i = CB.coord i := by simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hi]
    rw [e, h.2 i, e]; ring
  · rw [if_neg hi]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_neg hi, map_one]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.moveLift_monomial (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (N : ℕ) (j j₁ : SB →+* WittVector p O)
    (β : Fin nB → O)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N j β j₁) : ∃ b : WittVector p O, j₁ (∏ m, CB.coord m ^ (N * CB.α m)) =
      j (∏ m, CB.coord m ^ (N * CB.α m)) * (1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * b) := by
  set P := j (∏ m, CB.coord m ^ (N * CB.α m)) with hP
  let f : Fin nB → WittVector p O :=
    fun m => if m ∈ CB.xs then 1 + P * WittVector.teichmuller p (β m) else 1
  have key : ∀ m, j₁ (CB.coord m) ^ (N * CB.α m) = j (CB.coord m) ^ (N * CB.α m) * f m ^ (N * CB.α m) := by
    intro m
    by_cases hm : m ∈ CB.xs
    · rw [← mul_pow]; congr 1
      simp only [f, if_pos hm]
      rw [h.2 m]; simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hm]; ring
    · rw [CB.α_zero m hm]; simp
  have hprod : j₁ (∏ m, CB.coord m ^ (N * CB.α m)) = P * ∏ m, f m ^ (N * CB.α m) := by
    rw [hP, map_prod, map_prod]
    simp_rw [map_pow, key]
    exact Finset.prod_mul_distrib
  let I : Ideal (WittVector p O) := Ideal.span {P}
  have hU : Ideal.Quotient.mk I (∏ m, f m ^ (N * CB.α m)) = Ideal.Quotient.mk I 1 := by
    rw [map_prod, map_one]
    refine Finset.prod_eq_one fun m _ => ?_
    rw [map_pow]
    by_cases hm : m ∈ CB.xs
    · simp only [f, if_pos hm]
      rw [map_add, map_one, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
        zero_mul, add_zero, one_pow]
    · simp [f, hm]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hU)
  refine ⟨b, ?_⟩
  rw [hprod]
  linear_combination (-P) * hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.isPointLift_of_moveLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (N : ℕ) (j j' : SB →+* WittVector p O)
    (τ β : Fin nB → O)
    (hN : 1 ≤ N) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j τ) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N j β j') : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j' τ := by
  obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.exists_units_map_prod_coord_pow_eq V CB N j τ hj
  have hlt := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.v_prod_pow_exponent_pow_lt_one V CB j τ hj N hN
  refine ⟨fun i hi => ?_, hj.2.1, hj.2.2⟩
  obtain ⟨w, hw, he⟩ := hj.1 i hi
  refine ⟨w * (1 + WittVector.teichmuller p ((∏ i, τ i ^ CB.α i) ^ N) *
      ((W : WittVector p O) * WittVector.teichmuller p (β i))),
    hw.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _), ?_⟩
  rw [h.2 i, hW]
  have e : CB.logCoordOrOne i = CB.coord i := by simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hi]
  rw [e, he]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.untiltNorm_p_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (j : SB →+* WittVector p O)
    (τ : Fin nB → O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j τ) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (CB.equation p))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (CB.equation p)) (p : WittVector p O) ≤ V.v (∏ i, τ i ^ CB.α i) := by
  obtain ⟨hTm, hmul, -, -, -, hle1, hcongr, -, -, hunit, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.exists_units_map_prod_coord_pow_eq V CB 1 j τ hj
  have e : (p : WittVector p O) - j (∏ m, CB.coord m ^ (1 * CB.α m)) * j CB.g
      ∈ Ideal.span {j (CB.equation p)} := by
    have h : j (CB.equation p) = (p : WittVector p O) - j (∏ m, CB.coord m ^ (1 * CB.α m)) * j CB.g := by
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_natCast, map_mul, one_mul]
    rw [← h]; exact Ideal.mem_span_singleton_self _
  rw [hcongr _ _ e, hmul, hW, hmul, hTm, hunit _ W.isUnit, mul_one, pow_one]
  exact mul_le_of_le_one_right zero_le (hle1 _)

end

section

open NNReal

universe u w'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.moveLift_additive {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive V nB SB := by
  intro _ CB N l j j₁ j₂ j₃ τ β β' g hN hj _ _ h1 h2 h3 _ _ hD3
  obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.exists_units_map_prod_coord_pow_eq V CB N j τ hj
  have hlt := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.v_prod_pow_exponent_pow_lt_one V CB j τ hj N hN
  have hunitX : ∀ y, IsUnit (1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * y) := fun y => by
    rw [hW, mul_assoc]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _
  obtain ⟨b1, hb1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.moveLift_monomial V CB N j j₁ β h1
  obtain ⟨hTm, hmul, hadd, -, hzero, hle1, -, -, -, hunit, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD3
  have hpn := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.untiltNorm_p_le V CB j₃ τ
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.isPointLift_of_moveLift V CB N j j₃ τ (β + β') hN hj h3) hD3
  have hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₃ (CB.equation p)) (j (∏ m, CB.coord m ^ (N * CB.α m)))
      = V.v (∏ i, τ i ^ CB.α i) ^ N := by
    rw [hW, hmul, hTm, hunit _ W.isUnit, mul_one, map_pow]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have e : j₃ s - j₂ s = (j₃ s - j s) - (j₁ s - j s) - (j₂ s - j₁ s) := by ring
    rw [e, (WittVector.constantCoeff (p := p) (R := O)).map_sub,
      (WittVector.constantCoeff (p := p) (R := O)).map_sub]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (h3.1 s) (h1.1 s))) (h2.1 s))
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
    refine Finset.sup_le fun i _ => ?_
    have hn1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.moveLift_unit V CB N j j₁ β h1 i
    have hn2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.moveLift_unit V CB N j₁ j₂ β' h2 i
    set a1 : WittVector p O := if i ∈ CB.xs then WittVector.teichmuller p (β i) else 0
    set a2 : WittVector p O := if i ∈ CB.xs then WittVector.teichmuller p (β' i) else 0
    have hu := (hunitX a1).mul (hunitX ((1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * b1) * a2))
    have hj2ν : j₂ (CB.logCoordOrOne i) = j (CB.logCoordOrOne i) * ((1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * a1) *
        (1 + j (∏ m, CB.coord m ^ (N * CB.α m)) *
          ((1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * b1) * a2))) := by
      rw [hn2, hb1, hn1]; ring
    have hnorm2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₃ (CB.equation p)) (j₂ (CB.logCoordOrOne i)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₃ (CB.equation p)) (j (CB.logCoordOrOne i)) := by
      rw [hj2ν, hmul, hunit _ hu, mul_one]
    obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.teichmuller_add_sub_mem (p := p) (β i) (β' i)
    have hP : j₁ (CB.logCoordOrOne i) * j₁ (∏ m, CB.coord m ^ (N * CB.α m)) =
        j (CB.logCoordOrOne i) * j (∏ m, CB.coord m ^ (N * CB.α m)) *
        (1 + j (∏ m, CB.coord m ^ (N * CB.α m)) *
          (a1 + b1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * a1 * b1)) := by
      rw [hn1, hb1]; ring
    have e3 := h3.2 i
    have e2 := h2.2 i
    have e1 := h1.2 i
    simp only [Pi.add_apply] at e3
    have hD : j₃ (CB.coord i) - j₂ (CB.coord i) = j (CB.logCoordOrOne i) * j (∏ m, CB.coord m ^ (N * CB.α m)) *
        ((p : WittVector p O) * w + j (∏ m, CB.coord m ^ (N * CB.α m)) *
          (-((a1 + b1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * a1 * b1) *
            WittVector.teichmuller p (β' i)))) := by
      linear_combination e3 - e2 - e1 + (j (CB.logCoordOrOne i) * j (∏ m, CB.coord m ^ (N * CB.α m))) * hw -
        WittVector.teichmuller p (β' i) * hP
    have hπ1 : V.v (∏ i, τ i ^ CB.α i) ^ N ≤ V.v (∏ i, τ i ^ CB.α i) :=
      pow_le_of_le_one zero_le (V.le_one _) (by omega)
    have hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₃ (CB.equation p)) ((p : WittVector p O) * w +
          j (∏ m, CB.coord m ^ (N * CB.α m)) *
          (-((a1 + b1 + j (∏ m, CB.coord m ^ (N * CB.α m)) * a1 * b1) *
            WittVector.teichmuller p (β' i))))
        ≤ V.v (∏ i, τ i ^ CB.α i) := by
      refine (hadd _ _).trans (max_le ?_ ?_)
      · rw [hmul]; exact (mul_le_of_le_one_right zero_le (hle1 _)).trans hpn
      · rw [hmul, hX]; exact (mul_le_of_le_one_right zero_le (hle1 _)).trans hπ1
    rw [hnorm2, hD, hmul, hmul, hX]
    by_cases h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₃ (CB.equation p)) (j (CB.logCoordOrOne i)) = 0
    · rw [h0]; simp
    · rw [div_le_iff₀ (pos_of_ne_zero h0)]
      calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₃ (CB.equation p)) (j (CB.logCoordOrOne i)) * V.v (∏ i, τ i ^ CB.α i) ^ N * _
          ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₃ (CB.equation p)) (j (CB.logCoordOrOne i)) * V.v (∏ i, τ i ^ CB.α i) ^ N *
              V.v (∏ i, τ i ^ CB.α i) := by
            gcongr
        _ = V.v (∏ i, τ i ^ CB.α i) ^ (N + 1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₃ (CB.equation p)) (j (CB.logCoordOrOne i)) := by ring
  · intro a
    rw [sub_self, (hzero 0).mpr (Ideal.zero_mem _)]
    exact zero_le

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive.MoveLiftAdditive
