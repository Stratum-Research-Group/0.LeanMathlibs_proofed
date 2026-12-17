import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.RationalToIntegralAdjoin
section

open Polynomial

variable {L : Type*} [Field L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.isIntegral_mul_of_coeff_mul_mem (S : Subring L) {x f : L} (p : L[X]) (hp : p.Monic) (hx : p.eval x = 0)
    (hf : f ∈ S) (hc : ∀ i, f * p.coeff i ∈ S) : IsIntegral S (f * x) := by
  classical
  have hl : p.scaleRoots f ∈ lifts (algebraMap S L) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    by_cases hi : i < p.natDegree
    · obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      have hm : p.coeff i * f ^ (p.natDegree - i) ∈ S := by
        rw [hk, show p.coeff i * f ^ (k + 1) = f ^ k * (f * p.coeff i) by ring]
        exact S.mul_mem (S.pow_mem hf k) (hc i)
      exact ⟨⟨_, hm⟩, rfl⟩
    · have h0 : p.natDegree - i = 0 := by omega
      rw [h0, pow_zero, mul_one]
      rcases eq_or_lt_of_le (not_lt.1 hi) with h | h
      · rw [← h, hp.coeff_natDegree]
        exact ⟨1, by simp⟩
      · rw [coeff_eq_zero_of_natDegree_lt h]
        exact ⟨0, by simp⟩
  have hmon : (p.scaleRoots f).Monic := (monic_scaleRoots_iff f).2 hp
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hmon
  refine ⟨q, hqm, ?_⟩
  rw [eval₂_eq_eval_map, hq]
  have key := scaleRoots_eval₂_mul (p := p) (RingHom.id L) x f
  simp only [RingHom.id_apply, eval₂_id] at key
  rw [key, hx, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.isIntegral_of_le {S S' : Subring L} (h : S ≤ S') {x : L} (hx : IsIntegral S x) :
    IsIntegral S' x := by
  letI : Algebra S S' := (Subring.inclusion h).toAlgebra
  haveI : IsScalarTower S S' L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_nat_mul_mem_adjoin_int_of_mem_adjoin_rat [CharZero L] (s : Set L) {b : L} (hb : b ∈ Algebra.adjoin ℚ s) :
    ∃ m : ℕ, 0 < m ∧ (m : L) * b ∈ Algebra.adjoin ℤ s := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using Algebra.subset_adjoin hx⟩
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    have hd : (q.den : L) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
    have e : (q.den : L) * algebraMap ℚ L q = (q.num : L) := by
      rw [eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hd]
    rw [e]
    exact intCast_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨m₁, h₁, e₁⟩ := hx
    obtain ⟨m₂, h₂, e₂⟩ := hy
    refine ⟨m₁ * m₂, Nat.mul_pos h₁ h₂, ?_⟩
    rw [show ((m₁ * m₂ : ℕ) : L) * (x + y) = (m₂ : L) * ((m₁ : L) * x) + (m₁ : L) * ((m₂ : L) * y) by
      push_cast; ring]
    exact add_mem (mul_mem (natCast_mem _ _) e₁) (mul_mem (natCast_mem _ _) e₂)
  | mul x y _ _ hx hy =>
    obtain ⟨m₁, h₁, e₁⟩ := hx
    obtain ⟨m₂, h₂, e₂⟩ := hy
    refine ⟨m₁ * m₂, Nat.mul_pos h₁ h₂, ?_⟩
    rw [show ((m₁ * m₂ : ℕ) : L) * (x * y) = ((m₁ : L) * x) * ((m₂ : L) * y) by push_cast; ring]
    exact mul_mem e₁ e₂

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.RationalToIntegralAdjoin
