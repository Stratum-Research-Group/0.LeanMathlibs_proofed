import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.ApproximationStep
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.TeichmullerSums
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.UnitCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.UntiltNorm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.DistinguishedDivisorCondition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PrimePowerNewton
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.Existence
section

open Finset

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.exists_distinguished_divisor (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (x w : WittVector p O) (ϖ : O) (d : ℕ)
    (hd : 0 < d) (hϖ : V.v ϖ < 1) (hw : IsUnit w)
    (hx : x - (p : WittVector p O) ^ d * w ∈ Ideal.span {WittVector.teichmuller p ϖ}) :
    ∃ ξ : WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ ∧ ξ ∣ x := by
  have hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (p : WittVector p O) := ⟨0, 1, by rw [map_zero]; exact zero_lt_one,
    isUnit_one, by rw [WittVector.teichmuller_zero, zero_add, mul_one]⟩
  have hpp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (p : WittVector p O) (p : WittVector p O) = 0 :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_eq_zero_iff V hp).2 (Ideal.mem_span_singleton_self _)
  set ε₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (p : WittVector p O) x with hε₀def
  have hε₀ : ε₀ < 1 := by
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_add_le V hp (x - (p : WittVector p O) ^ d * w) ((p : WittVector p O) ^ d * w)
    rw [sub_add_cancel, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_mul V hp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_pow V hp, hpp, zero_pow (by omega), zero_mul] at h1
    exact lt_of_le_of_lt (h1.trans (max_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_le_teichmuller V hp hx) zero_le)) hϖ
  have hM1 : max ε₀ (1 / 2) < 1 := max_lt hε₀ (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
  have hdd : (0 : ℝ) < ((d * d : ℕ) : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Nat.mul_pos hd hd)
  set μ : NNReal := (max ε₀ (1 / 2)) ^ (((d * d : ℕ) : ℝ)⁻¹) with hμdef
  have hμdd : μ ^ (d * d) = max ε₀ (1 / 2) :=
    NNReal.rpow_inv_natCast_pow _ (by have := Nat.mul_pos hd hd; omega)
  have hμ1 : μ < 1 := NNReal.rpow_lt_one hM1 hdd
  have hμ0 : 0 < μ := NNReal.rpow_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  set Λ : NNReal := μ ^ d with hΛdef
  have hΛ1 : Λ < 1 := pow_lt_one₀ zero_le hμ1 (by omega)
  have hΛμ : Λ ≤ μ := pow_le_of_le_one zero_le hμ1.le (by omega)
  have hε₀Λ : ε₀ ≤ Λ ^ d := by rw [hΛdef, ← pow_mul, hμdd]; exact le_max_left _ _
  choose T hT using fun ξ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.approximation_step V hAC hd hϖ hw hx Λ ε₀ hε₀Λ hΛ1 ξ
  set f : WittVector p O → WittVector p O := fun ξ => ξ - WittVector.teichmuller p (T ξ) with hf
  have inv : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (f^[k] (p : WittVector p O)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (f^[k] (p : WittVector p O)) (p : WittVector p O) ≤ Λ ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (f^[k] (p : WittVector p O)) x ≤ Λ ^ k * ε₀ := by
    intro k
    induction k with
    | zero => exact ⟨hp, by rw [Function.iterate_zero_apply, hpp]; exact zero_le,
        by rw [Function.iterate_zero_apply, pow_zero, one_mul]⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have h3' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (f^[k] (p : WittVector p O)) x ≤ ε₀ :=
        h3.trans (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hΛ1.le))
      obtain ⟨g1, g2, g3, -⟩ := hT _ h1 h2 h3'
      rw [Function.iterate_succ_apply']
      exact ⟨g1, g2, g3.trans ((mul_le_mul' le_rfl h3).trans (le_of_eq (by ring)))⟩
  have hstep : ∀ k, V.v (T (f^[k] (p : WittVector p O))) ≤ μ ^ k := by
    intro k
    obtain ⟨h1, h2, h3⟩ := inv k
    have h3' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (f^[k] (p : WittVector p O)) x ≤ ε₀ :=
      h3.trans (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hΛ1.le))
    obtain ⟨-, -, -, g4⟩ := hT _ h1 h2 h3'
    have : V.v (T (f^[k] (p : WittVector p O))) ^ d ≤ (μ ^ k) ^ d := by
      calc _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (f^[k] (p : WittVector p O)) x := g4
        _ ≤ Λ ^ k * ε₀ := h3
        _ ≤ Λ ^ k * 1 := mul_le_mul' le_rfl hε₀.le
        _ = (μ ^ k) ^ d := by rw [mul_one, hΛdef, ← pow_mul, ← pow_mul, mul_comm]
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by omega : d ≠ 0)).1 this
  obtain ⟨ϖ₁, hϖ₁⟩ := V.exists_val μ hμ0 hμ1.le
  have hϖ₁0 : ϖ₁ ≠ 0 := fun h => hμ0.ne' (by rw [← hϖ₁, h, map_zero])
  have hϖ₁1 : V.v ϖ₁ < 1 := by rw [hϖ₁]; exact hμ1
  have hJpow : ∀ k, (Ideal.span {WittVector.teichmuller p ϖ₁}) ^ k =
      Ideal.span {WittVector.teichmuller p (ϖ₁ ^ k)} := fun k => by
    rw [Ideal.span_singleton_pow, map_pow]
  have hdiff : ∀ k, f^[k + 1] (p : WittVector p O) - f^[k] (p : WittVector p O) ∈
      (Ideal.span {WittVector.teichmuller p ϖ₁}) ^ k := by
    intro k
    rw [Function.iterate_succ_apply', hJpow]
    show f^[k] (p : WittVector p O) - WittVector.teichmuller p (T (f^[k] (p : WittVector p O)))
      - f^[k] (p : WittVector p O) ∈ _
    rw [sub_sub_cancel_left]
    exact neg_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.teichmuller_mem_span_of_le V (by rw [map_pow, hϖ₁]; exact hstep k))
  have hcauchy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PthRootApproximation.sub_mem_pow_of_monotone_of_succ_sub_mem (Ideal.span {WittVector.teichmuller p ϖ₁}) id monotone_id
    (fun k => f^[k] (p : WittVector p O)) hdiff
  obtain ⟨L, hL⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PthRootApproximation.exists_limit_of_isPrecomplete (Ideal.span {WittVector.teichmuller p ϖ₁})
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V ϖ₁ hϖ₁0 hϖ₁1).toIsPrecomplete (fun k => f^[k] (p : WittVector p O)) hcauchy
  have hLk : ∀ k, L - f^[k] (p : WittVector p O) ∈
      Ideal.span {WittVector.teichmuller p (ϖ₁ ^ k)} := fun k => by
    rw [← hJpow, ← neg_sub]; exact neg_mem (hL k)
  obtain ⟨h11, -, -⟩ := inv 1
  have hLd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V L := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.isDistinguished_add V h11 hϖ₁1 (by simpa using hLk 1)
    simpa using this
  have hbound : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V L x ≤ μ ^ k := by
    intro k
    obtain ⟨h1, -, h3⟩ := inv k
    have hu := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric V L (f^[k] (p : WittVector p O)) hLd h1).2 x
    have hk1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (f^[k] (p : WittVector p O)) L ≤ μ ^ k := by
      have hm : L - (L - f^[k] (p : WittVector p O)) ∈
          Ideal.span {f^[k] (p : WittVector p O)} := by
        rw [sub_sub_cancel]; exact Ideal.mem_span_singleton_self _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_congr V h1 hm]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_le_teichmuller V h1 (hLk k)).trans (by rw [map_pow, hϖ₁])
    have hk2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (f^[k] (p : WittVector p O)) x ≤ μ ^ k := by
      calc _ ≤ Λ ^ k * ε₀ := h3
        _ ≤ μ ^ k * 1 := mul_le_mul' (pow_le_pow_left₀ zero_le hΛμ k) hε₀.le
        _ = μ ^ k := mul_one _
    exact hu.trans (max_le hk2 hk1)
  have hzero : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V L x = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hne) hμ1
    exact absurd (hbound k) (not_le.2 hk)
  exact ⟨L, hLd, Ideal.mem_span_singleton.1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_eq_zero_iff V hLd).1 hzero)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.existsDistinguishedDivisor : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.DistinguishedDivisorExists.{u} := by
  intro p _ O _ _ _ V hAC x w ϖ d hd hϖ hw hx
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.exists_distinguished_divisor V hAC x w ϖ d hd hϖ hw hx

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.Existence
