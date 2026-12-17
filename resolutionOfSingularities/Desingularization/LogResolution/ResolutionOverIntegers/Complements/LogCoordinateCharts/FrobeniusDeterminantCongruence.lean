import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.JacobianMinorNormBound
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace FrobeniusTeichmuller

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem sub_pow_mul_mem_span_of_frobenius_mul (t q ξ yq dξ : WittVector p O)
    (hq : WittVector.frobenius q = q ^ p + (p : WittVector p O) * yq)
    (hξ : WittVector.frobenius ξ = ξ ^ p + (p : WittVector p O) * dξ)
    (ht : (p : WittVector p O) * t = WittVector.frobenius (q * ξ) - (q * ξ) ^ p) :
    t - q ^ p * dξ ∈ Ideal.span {(p : WittVector p O), ξ} := by
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  have e : t = q ^ p * dξ + ξ ^ p * yq + (p : WittVector p O) * yq * dξ := by
    rw [← sub_eq_zero]
    apply eq_zero_of_p_mul_eq_zero
    rw [map_mul, hq, hξ] at ht
    linear_combination ht
  have hξp : ξ ^ p = ξ ^ m * ξ := by
    have := pow_succ ξ m
    rwa [← hm] at this
  rw [Ideal.mem_span_pair]
  refine ⟨yq * dξ, ξ ^ m * yq, ?_⟩
  rw [e]
  linear_combination (-yq) * hξp

theorem det_sub_prod_mul_det_pow_mem_of_sub_mem {A : Type*} [CommRing A] (I : Ideal A)
    (hpI : (p : A) ∈ I) {n : Type*} [Fintype n] [DecidableEq n] (M N : Matrix n n A)
    (d : n → A) (h : ∀ i k, N i k - d i * M i k ^ p ∈ I) :
    N.det - (∏ i, d i) * M.det ^ p ∈ I := by
  by_cases hI : I = ⊤
  · simp [hI]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hpI)
  set q := Ideal.Quotient.mk I
  have hN : N.map q = Matrix.diagonal (fun i => q (d i)) *
      (M.map q).map (frobenius (A ⧸ I) p) := by
    ext i k
    simp only [Matrix.map_apply, Matrix.diagonal_mul, frobenius_def]
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq]
    exact h i k
  have := congrArg Matrix.det hN
  rw [Matrix.det_mul, Matrix.det_diagonal] at this
  have e1 : q N.det = (N.map q).det := RingHom.map_det q N
  have e2 : q M.det = (M.map q).det := RingHom.map_det q M
  have e3 : frobenius (A ⧸ I) p (M.map q).det = ((M.map q).map (frobenius (A ⧸ I) p)).det :=
    RingHom.map_det _ _
  rw [e1, this, ← e3, ← e2, frobenius_def, map_mul, map_pow, map_prod]

theorem untiltNorm_le_untiltRingNorm_pow_of_lt (V : PerfectCompleteValuation p O) (hC : UntiltFieldIsValued V) (ξ : WittVector p O) (hD : IsDistinguished V ξ)
    (D u m z : WittVector p O) (hrel : D - u * m ^ p - (p : WittVector p O) * z ∈ Ideal.span {ξ})
    (h : untiltNorm V ξ (p : WittVector p O) < untiltNorm V ξ D) :
    untiltNorm V ξ D ≤ untiltRingNorm V ξ (Ideal.Quotient.mk _ m) ^ p := by
  obtain ⟨h1, -, hmul, hadd, -, hO, hle⟩ := hC ξ hD
  have hE : Ideal.Quotient.mk (Ideal.span {ξ}) D = Ideal.Quotient.mk (Ideal.span {ξ}) u *
      Ideal.Quotient.mk (Ideal.span {ξ}) m ^ p +
      Ideal.Quotient.mk (Ideal.span {ξ}) (p : WittVector p O) * Ideal.Quotient.mk (Ideal.span {ξ}) z := by
    rw [← sub_eq_zero, ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    convert hrel using 1
    ring
  have n1 : ∀ x : UntiltRing V ξ, untiltFieldNorm V ξ (algebraMap (UntiltRing V ξ) (UntiltField V ξ) x) ≤ 1 := fun x => (hle _).2 ⟨x, rfl⟩
  have npow : ∀ (x : UntiltField V ξ) (k : ℕ), untiltFieldNorm V ξ (x ^ (k + 1)) = untiltFieldNorm V ξ x ^ (k + 1) := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, hmul, ih, ← pow_succ]
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  set mk := Ideal.Quotient.mk (Ideal.span {ξ})
  set ι := algebraMap (UntiltRing V ξ) (UntiltField V ξ)
  have hpow : untiltFieldNorm V ξ (ι (mk m) ^ p) = untiltRingNorm V ξ (mk m) ^ p := by
    have := npow (ι (mk m)) k
    rw [← hk, hO] at this
    exact this
  have key : untiltNorm V ξ D ≤ max (untiltRingNorm V ξ (mk m) ^ p) (untiltNorm V ξ (p : WittVector p O)) := by
    rw [← h1, ← hO, hE, map_add, map_mul, map_mul, map_pow]
    refine le_trans (hadd _ _) (max_le_max ?_ ?_)
    · rw [hmul, hpow]
      exact mul_le_of_le_one_left zero_le (n1 _)
    · rw [hmul, hO, h1]
      exact mul_le_of_le_one_right zero_le (n1 _)
  rcases le_max_iff.1 key with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.2 h)

end FrobeniusTeichmuller
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
