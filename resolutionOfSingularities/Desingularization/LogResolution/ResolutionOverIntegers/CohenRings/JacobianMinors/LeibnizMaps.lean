import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogDerivations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAppend
universe u v w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

section

variable {R0 : Type u} [CommRing R0] {B : Type v} [CommRing B] {M : Type w} [AddCommGroup M] [Module B M]

theorem map_one_eq_zero_of_leibniz (ψ : R0 →+* B) (δ : R0 →+ M) (hmul : ∀ a b, δ (a * b) = ψ a • δ b + ψ b • δ a) : δ 1 = 0 := by
  have h := hmul 1 1
  simp only [mul_one, map_one, one_smul] at h
  have h2 : δ 1 + δ 1 = δ 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem map_natCast_eq_zero_of_leibniz (ψ : R0 →+* B) (δ : R0 →+ M) (hmul : ∀ a b, δ (a * b) = ψ a • δ b + ψ b • δ a) (k : ℕ) :
    δ (k : R0) = 0 := by
  rw [← nsmul_one, map_nsmul, map_one_eq_zero_of_leibniz ψ δ hmul, smul_zero]

theorem map_pow_succ_of_leibniz (ψ : R0 →+* B) (δ : R0 →+ M) (hmul : ∀ a b, δ (a * b) = ψ a • δ b + ψ b • δ a) (x : R0) :
    ∀ k : ℕ, δ (x ^ (k + 1)) = ((k + 1 : ℕ) : B) • (ψ x ^ k • δ x)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, hmul, map_pow_succ_of_leibniz ψ δ hmul x k, map_pow, smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring

theorem map_prod_eq_zero_of_leibniz (ψ : R0 →+* B) (δ : R0 →+ M) (hmul : ∀ a b, δ (a * b) = ψ a • δ b + ψ b • δ a)
    {ι : Type*} (s : Finset ι) (f : ι → R0) (hf : ∀ i ∈ s, δ (f i) = 0) : δ (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using map_one_eq_zero_of_leibniz ψ δ hmul
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hmul, hf a (Finset.mem_insert_self a s),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), smul_zero, smul_zero, add_zero]

theorem map_eq_zero_of_map_pBasis_eq_zero (p : ℕ) (hp : 0 < p) (ψ : R0 →+* B) (δ : R0 →+ M)
    (hmul : ∀ a b, δ (a * b) = ψ a • δ b + ψ b • δ a) {d : ℕ} (c : Fin d → R0)
    (hrep : ∀ a : R0, ∃ (co : (Fin d → Fin p) → R0) (b : R0), a = ∑ α, co α ^ p * NilpotentLifting.monomial c α + (p : R0) * b)
    (hc : ∀ i, δ (c i) = 0)
    (hsep : (⨅ k : ℕ, (Ideal.span {(p : B)}) ^ k • (⊤ : Submodule B M)) = ⊥) (a : R0) : δ a = 0 := by
  have key : ∀ k : ℕ, ∀ a : R0, δ a ∈ (Ideal.span {(p : B)}) ^ k • (⊤ : Submodule B M) := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      obtain ⟨co, b, hab⟩ := hrep a
      have hmono : ∀ α : Fin d → Fin p, δ (NilpotentLifting.monomial c α) = 0 := fun α =>
        map_prod_eq_zero_of_leibniz ψ δ hmul _ _ (fun i _ => by
          rcases Nat.eq_zero_or_pos (α i : ℕ) with h0 | hpos
          · rw [h0, pow_zero]; exact map_one_eq_zero_of_leibniz ψ δ hmul
          · obtain ⟨k', hk'⟩ : ∃ k', (α i : ℕ) = k' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
            rw [hk', map_pow_succ_of_leibniz ψ δ hmul, hc i, smul_zero, smul_zero])
      have hpI : (p : B) ∈ Ideal.span {(p : B)} := Ideal.mem_span_singleton_self _
      have hP : ∀ x ∈ (Ideal.span {(p : B)}) ^ k • (⊤ : Submodule B M),
          (p : B) • x ∈ (Ideal.span {(p : B)}) ^ (k + 1) • (⊤ : Submodule B M) := by
        intro x hx
        rw [pow_succ', Submodule.mul_smul]
        exact Submodule.smul_mem_smul hpI hx
      rw [hab, map_add, hmul (p : R0) b, map_natCast_eq_zero_of_leibniz ψ δ hmul, smul_zero, add_zero, map_natCast]
      rw [map_sum]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun α _ => ?_) (hP _ (ih b))
      rw [hmul, hmono α, smul_zero, zero_add]
      obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp).symm⟩
      have h1 : δ (co α ^ p) = (p : B) • (ψ (co α) ^ p' • δ (co α)) := by
        rw [hp', map_pow_succ_of_leibniz ψ δ hmul]
      rw [h1]
      exact Submodule.smul_mem _ _ (hP _ (Submodule.smul_mem _ _ (ih _)))
  have hmem : δ a ∈ (⨅ k : ℕ, (Ideal.span {(p : B)}) ^ k • (⊤ : Submodule B M)) :=
    Submodule.mem_iInf _ |>.2 fun k => key k a
  rw [hsep] at hmem
  exact (Submodule.mem_bot _).1 hmem

theorem exists_sum_pow_mul_monomial_add_mul_of_isPAdicPBasisPair (p : ℕ) {d : ℕ} (c : Fin d → R0) (hF : NilpotentLifting.IsPAdicPBasisPair p c) (a : R0) :
    ∃ (co : (Fin d → Fin p) → R0) (b : R0), a = ∑ α, co α ^ p * NilpotentLifting.monomial c α + (p : R0) * b := by
  obtain ⟨cq, hcq, -⟩ := hF.2.2 (Ideal.Quotient.mk _ a)
  let lift : R0 ⧸ Ideal.span {(p : R0)} → R0 := Function.surjInv Ideal.Quotient.mk_surjective
  have hl : ∀ x, Ideal.Quotient.mk _ (lift x) = x := Function.surjInv_eq Ideal.Quotient.mk_surjective
  have hmem : a - ∑ α, lift (cq α) ^ p * NilpotentLifting.monomial c α ∈ Ideal.span {(p : R0)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, hcq, sub_eq_zero]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_pow, hl]
    congr 1
    simp [NilpotentLifting.monomial, map_prod, map_pow]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hmem
  exact ⟨fun α => lift (cq α), b, by rw [mul_comm, hb]; ring⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound
