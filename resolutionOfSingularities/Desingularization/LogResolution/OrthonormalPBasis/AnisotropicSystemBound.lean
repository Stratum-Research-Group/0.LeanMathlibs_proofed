import Desingularization.LogResolution.OrthonormalPBasis.DescentComponentRoot
open Finset Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

theorem pow_pow_le_of_isAnisotropicSystem {p : ℕ} [Fact p.Prime] {κ E : Type u} [Field κ] [Field E] [CharP κ p] [CharP E p]
    (φ : κ →+* E) {N : E → ℝ} (hN : IsUltrametricAbsValue N) (hφ : ∀ c, N (φ c) ≤ 1) {j e : ℕ} {u : Fin j → κ}
    (hu : IsPBasis p u) (v : Fin e → E)
    (hexp : ∀ x : E, ∃ a : (Fin j ⊕ Fin e → Fin p) → E,
      x = ∑ Q, pBasisMonomial (Sum.elim (fun s => φ (u s)) v) Q * a Q ^ p)
    (hon : ∀ (a : (Fin j ⊕ Fin e → Fin p) → E) Q,
      N (a Q) ^ p ≤ N (∑ Q', pBasisMonomial (Sum.elim (fun s => φ (u s)) v) Q' * a Q' ^ p))
    (hw : ∀ s, N (Sum.elim (fun s => φ (u s)) v s) ≤ 1) :
    ∀ (n : ℕ) (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] (d : ι → ℕ)
      (α : ι → β → κ), (∀ l, d l ≤ n) → IsAnisotropicSystem p d α → ∀ (y : ι → E) (M : ℝ), 0 ≤ M →
      (∀ b, N (∑ l, φ (α l b) * y l ^ p ^ d l) ≤ M) → ∀ l₀, N (y l₀) ^ p ^ d l₀ ≤ M := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  intro n
  induction n with
  | zero =>
    intro ι β _ _ _ _ d α hd ha y M hM hb l₀
    have hd0 : ∀ l, d l = 0 := fun l => Nat.le_zero.mp (hd l)
    simp only [hd0, pow_zero, pow_one] at hb ⊢
    refine apply_le_of_injective_of_linear_combination_le φ hN hφ α (fun x hx => ha x ?_) y M hM hb l₀
    intro b
    simpa [hd0] using hx b
  | succ n ih =>
    intro ι β _ _ _ _ d α hd ha y M hM hb l₀
    set M' := M ^ ((p : ℝ)⁻¹) with hM'def
    have hM' : 0 ≤ M' := Real.rpow_nonneg hM _
    have hM'p : M' ^ p = M := Real.rpow_inv_natCast_pow hM hp
    choose z hz using fun l => hexp (y l)
    have key : ∀ (J : Fin e → Fin p) (kb : (Fin j → Fin p) × β),
        N (descentComponentRoot φ hu d α y z kb.1 J kb.2) ≤ M' := by
      intro J kb
      have h1 := hon (fun Q => descentComponentRoot φ hu d α y z (Q ∘ Sum.inl) (Q ∘ Sum.inr) kb.2) (Sum.elim kb.1 J)
      rw [← sum_mul_pow_pow_eq_sum_descentComponentRoot φ hu d α v y z hz kb.2] at h1
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h1
      rw [← pow_le_pow_iff_left₀ (hN.nonneg _) hM' hp, hM'p]
      exact h1.trans (hb kb.2)
    have hdn : ∀ q, descentDegrees (j := j) (p := p) d q ≤ n := by
      intro q
      cases q with
      | inl _ => simp [descentDegrees]
      | inr l =>
        simp only [descentDegrees, Sum.elim_inr]
        have := hd l.1
        omega
    have ih' : ∀ J q, N (descentUnknowns d y z J q) ^ p ^ descentDegrees d q ≤ M' := fun J =>
      ih (DescentVars ι d j p) ((Fin j → Fin p) × β) (descentDegrees d) (descentCoeffs d hu α) hdn (isAnisotropicSystem_descent d hu α ha)
        (descentUnknowns d y z J) M' hM' (key J)
    by_cases h0 : d l₀ = 0
    · rw [h0, pow_zero, pow_one, hz l₀]
      refine hN.sum_le_of_forall_le _ _ M hM fun Q _ => ?_
      have h2 := ih' (Q ∘ Sum.inr) (Sum.inl (⟨l₀, h0⟩, Q ∘ Sum.inl))
      simp only [descentUnknowns, descentDegrees, Sum.elim_inl, Sum.elim_comp_inl_inr, pow_zero, pow_one] at h2
      rw [hN.mul, hN.map_pow, ← hM'p]
      calc N (pBasisMonomial _ Q) * N (z l₀ Q) ^ p ≤ 1 * M' ^ p :=
            mul_le_mul (hN.pBasisMonomial_le_one _ hw Q) (pow_le_pow_left₀ (hN.nonneg _) h2 p)
              (pow_nonneg (hN.nonneg _) _) zero_le_one
        _ = M' ^ p := one_mul _
    · have h2 := ih' 0 (Sum.inr ⟨l₀, h0⟩)
      simp only [descentUnknowns, descentDegrees, Sum.elim_inr, if_pos rfl] at h2
      have hd : p ^ (d l₀ - 1) * p = p ^ d l₀ := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)]
      rw [← hd, pow_mul, ← hM'p]
      exact pow_le_pow_left₀ (pow_nonneg (hN.nonneg _) _) h2 p

end Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent
