import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.UntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.UnitCoefficients
section

open Finset

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.teichmuller_mem_span_of_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {c d : O} (h : V.v c ≤ V.v d) :
    WittVector.teichmuller p c ∈ Ideal.span {WittVector.teichmuller p d} := by
  obtain ⟨k, rfl⟩ := V.dvd_of_le c d h
  rw [map_mul]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_pow (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O)
    (n : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x ^ n) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_unit V hξ isUnit_one]
  | succ n ih => rw [pow_succ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_mul V hξ, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.exists_unit_coeff (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ x w : WittVector p O} {ϖ : O} {d : ℕ} (hd : 0 < d)
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (hϖ : V.v ϖ < 1) (hw : IsUnit w)
    (hx : x - (p : WittVector p O) ^ d * w ∈ Ideal.span {WittVector.teichmuller p ϖ})
    (e : ℕ → O) (R : WittVector p O)
    (hxe : x = ∑ n ∈ range (d + 1), WittVector.teichmuller p (e n) * ξ ^ n + ξ ^ (d + 1) * R) :
    ∃ m, m ≤ d ∧ V.v (e m) = 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hlt : ∀ n ∈ range (d + 1), V.v (e n) < 1 := fun n hn =>
    lt_of_le_of_ne (V.le_one _) (hcon n (by have := Finset.mem_range.1 hn; omega))
  obtain ⟨a, wξ, ha, hwξ, rfl⟩ := hξ
  set S : Finset O := insert ϖ (insert a ((range (d + 1)).image e)) with hS
  obtain ⟨ρ, hρS, hρ⟩ := S.exists_max_image V.v ⟨ϖ, Finset.mem_insert_self _ _⟩
  have hρ1 : V.v ρ < 1 := by
    rw [hS, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hρS
    rcases hρS with rfl | rfl | ⟨n, hn, rfl⟩
    · exact hϖ
    · exact ha
    · exact hlt n hn
  have hJ : ∀ y ∈ S, WittVector.teichmuller p y ∈ Ideal.span {WittVector.teichmuller p ρ} :=
    fun y hy => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.teichmuller_mem_span_of_le V (hρ y hy)
  have hz : ∀ y ∈ S, Ideal.Quotient.mk (Ideal.span {WittVector.teichmuller p ρ})
      (WittVector.teichmuller p y) = 0 := fun y hy =>
    Ideal.Quotient.eq_zero_iff_mem.2 (hJ y hy)
  have hmemJ : (p : WittVector p O) ^ d * (w - (p : WittVector p O) * wξ ^ (d + 1) * R) ∈
      Ideal.span {WittVector.teichmuller p ρ} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hx1 := Ideal.Quotient.eq.2 (Ideal.span_le.2
      (Set.singleton_subset_iff.2 (hJ ϖ (Finset.mem_insert_self _ _))) hx)
    have ha' : a ∈ S := by rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have he' : ∀ n ∈ range (d + 1), e n ∈ S := fun n hn => by
      rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem e hn))
    have hx2 : Ideal.Quotient.mk (Ideal.span {WittVector.teichmuller p ρ}) x =
        (Ideal.Quotient.mk (Ideal.span {WittVector.teichmuller p ρ}) (p : WittVector p O) *
          Ideal.Quotient.mk (Ideal.span {WittVector.teichmuller p ρ}) wξ) ^ (d + 1) *
          Ideal.Quotient.mk (Ideal.span {WittVector.teichmuller p ρ}) R := by
      rw [hxe, map_add, map_sum, Finset.sum_eq_zero (fun n hn => by
        rw [map_mul, hz (e n) (he' n hn), zero_mul]), zero_add, map_mul, map_pow, map_add,
        hz a ha', zero_add, map_mul]
    simp only [map_mul, map_pow, map_sub] at hx1 ⊢
    linear_combination hx2 - hx1
  have hρ' : (V.v ρ : ℝ) < 1 := by exact_mod_cast hρ1
  have hmid1 : V.v ρ < (V.v ρ + 1) / 2 := by
    rw [← NNReal.coe_lt_coe]; push_cast; linarith
  have hmid2 : (V.v ρ + 1) / 2 < 1 := by
    rw [← NNReal.coe_lt_coe]; push_cast; linarith
  have hdpos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hd)
  set s : NNReal := ((V.v ρ + 1) / 2) ^ ((d : ℝ)⁻¹) with hsdef
  have hs_pow : s ^ d = (V.v ρ + 1) / 2 := NNReal.rpow_inv_natCast_pow _ (by omega)
  have hs1 : s < 1 := NNReal.rpow_lt_one hmid2 hdpos
  have hs0 : 0 < s := NNReal.rpow_pos (by positivity)
  obtain ⟨c, hc⟩ := V.exists_val s hs0 hs1.le
  have hη : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (WittVector.teichmuller p c + (p : WittVector p O) * 1) :=
    ⟨c, 1, by rw [hc]; exact hs1, isUnit_one, rfl⟩
  have hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (WittVector.teichmuller p c + (p : WittVector p O) * 1)
      (p : WittVector p O) = s := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_congr V hη (x := (p : WittVector p O)) (y := -WittVector.teichmuller p c) (by
      rw [sub_neg_eq_add, mul_one, add_comm]; exact Ideal.mem_span_singleton_self _),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_neg_teichmuller V hη, hc]
  have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (WittVector.teichmuller p c + (p : WittVector p O) * 1)
      (w - (p : WittVector p O) * wξ ^ (d + 1) * R) = 1 := by
    apply le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_le_one V hη _)
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_add_le V hη (w - (p : WittVector p O) * wξ ^ (d + 1) * R)
      ((p : WittVector p O) * wξ ^ (d + 1) * R)
    rw [sub_add_cancel, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_unit V hη hw] at h1
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (WittVector.teichmuller p c + (p : WittVector p O) * 1)
        ((p : WittVector p O) * wξ ^ (d + 1) * R) < 1 := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_mul V hη, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_mul V hη, hp]
      calc s * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (WittVector.teichmuller p c + (p : WittVector p O) * 1) (wξ ^ (d + 1)) *
            _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (WittVector.teichmuller p c + (p : WittVector p O) * 1) R
          ≤ s * 1 * 1 := mul_le_mul' (mul_le_mul' le_rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_le_one V hη _)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_le_one V hη _)
        _ < 1 := by rw [mul_one, mul_one]; exact hs1
    rcases le_max_iff.1 h1 with h | h
    · exact h
    · exact absurd h (not_le.2 h2)
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_le_teichmuller V hη hmemJ
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_mul V hη, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_pow V hη, hp, hu, mul_one, hs_pow] at hle
  exact absurd hle (not_le.2 hmid1)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.UnitCoefficients
