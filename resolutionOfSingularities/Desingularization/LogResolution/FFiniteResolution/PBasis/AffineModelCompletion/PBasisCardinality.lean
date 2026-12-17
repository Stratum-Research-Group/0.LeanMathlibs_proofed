import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.RegularParametersPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.PBasisOfClosure
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization

universe u

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_sum_pMonomial_mul_pow_eq {Ω : Type u} [Field Ω] {κ : Subfield Ω} (S : Subalgebra κ Ω) {ι : Type} [Fintype ι]
    [DecidableEq ι] (t : ι → S) (ht : IsPBasis p t) (a b : (ι → Fin p) → Ω) (ha : ∀ I, a I ∈ S)
    (hb : ∀ I, b I ∈ S)
    (hab : ∑ I, pMonomial p (fun i => ((t i : S) : Ω)) I * a I ^ p = ∑ I, pMonomial p (fun i => ((t i : S) : Ω)) I * b I ^ p) :
    a = b := by
  classical
  have hcoe : ∀ z : (ι → Fin p) → S,
      ((∑ I, pMonomial p t I * z I ^ p : S) : Ω) = ∑ I, pMonomial p (fun i => ((t i : S) : Ω)) I * (z I : Ω) ^ p := by
    intro z; push_cast; simp [pMonomial]
  let a' : (ι → Fin p) → S := fun I => ⟨a I, ha I⟩
  let b' : (ι → Fin p) → S := fun I => ⟨b I, hb I⟩
  obtain ⟨cc, -, hcc⟩ := ht (∑ I, pMonomial p t I * a' I ^ p)
  have h1 := hcc a' rfl
  have h2 := hcc b' (by apply Subtype.ext; rw [hcoe, hcoe]; exact hab)
  funext I
  have := congrArg (fun f => ((f I : S) : Ω)) (h1.trans h2.symm)
  simpa [a', b'] using this

theorem card_eq_of_isPBasis_of_subset_valuationClosure {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (hcw : IsCompleteValuation w) {κ : Subfield Ω}
    (L : IntermediateField κ Ω) (hL : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L)) (hth : IsThick p (Desingularization.restrict w L)) (S : Subalgebra κ Ω)
    (hSCl : (S : Set Ω) ⊆ valuationClosure w (L : Set Ω)) {n N : ℕ} (t : Fin n → S) (ht : IsPBasis p t) (τ : Fin N → L)
    (hτ : IsPBasis p τ) (hτS : ∀ i, ((τ i : L) : Ω) ∈ S) (h : Ω) (hhS : h ∈ S) (h0 : h ≠ 0)
    (hh : ∀ s ∈ S, ∃ c : (Fin N → Fin p) → Ω, (∀ I, c I ∈ S) ∧
      h ^ p * s = ∑ I, pMonomial p (fun i => ((τ i : L) : Ω)) I * c I ^ p) : n = N := by
  classical
  have hTS : ∀ J, pMonomial p (fun i => ((t i : S) : Ω)) J ∈ S := fun J => S.prod_mem (fun i _ => S.pow_mem (t i).2 _)
  have hUS : ∀ I, pMonomial p (fun i => ((τ i : L) : Ω)) I ∈ S := fun I => S.prod_mem (fun i _ => S.pow_mem (hτS i) _)
  have hcoe : ∀ z : (Fin n → Fin p) → S,
      ((∑ J, pMonomial p t J * z J ^ p : S) : Ω) = ∑ J, pMonomial p (fun i => ((t i : S) : Ω)) J * (z J : Ω) ^ p := by
    intro z; push_cast; simp [pMonomial]
  have hCex : ∀ I, ∃ C : (Fin n → Fin p) → Ω, (∀ J, C J ∈ S) ∧ pMonomial p (fun i => ((τ i : L) : Ω)) I = ∑ J, pMonomial p (fun i => ((t i : S) : Ω)) J * C J ^ p := by
    intro I
    obtain ⟨z, hz, -⟩ := ht ⟨pMonomial p (fun i => ((τ i : L) : Ω)) I, hUS I⟩
    refine ⟨fun J => (z J : Ω), fun J => (z J).2, ?_⟩
    have := congrArg Subtype.val hz
    rw [hcoe] at this
    exact this
  choose C hCS hC using hCex
  choose c hcS hc using fun J => hh (pMonomial p (fun i => ((t i : S) : Ω)) J) (hTS J)
  let Cm : Matrix (Fin N → Fin p) (Fin n → Fin p) Ω := Matrix.of fun I J => C I J
  let cm : Matrix (Fin n → Fin p) (Fin N → Fin p) Ω := Matrix.of fun J I => c J I
  have hU' : ∀ a b : (Fin N → Fin p) → Ω, (∀ I, a I ∈ S) → (∀ I, b I ∈ S) →
      ∑ I, pMonomial p (fun i => ((τ i : L) : Ω)) I * a I ^ p = ∑ I, pMonomial p (fun i => ((τ i : L) : Ω)) I * b I ^ p → a = b := by
    intro a b ha hb hab
    have hsub := eq_zero_of_sum_pMonomial_mul_pow_eq_zero w L hth τ hτ (fun I => a I - b I) (fun I => hSCl (S.sub_mem (ha I) (hb I))) (by
      have e : ∀ I, (a I - b I) ^ p = a I ^ p - b I ^ p := fun I => sub_pow_char _ _
      simp_rw [e, mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 hab)
    funext I
    exact sub_eq_zero.1 (hsub I)
  have key1 : cm * Cm = Matrix.diagonal (fun _ => h) := by
    ext J K
    have e1 : h ^ p * pMonomial p (fun i => ((t i : S) : Ω)) J = ∑ K, pMonomial p (fun i => ((t i : S) : Ω)) K * ((cm * Cm) J K) ^ p := by
      rw [hc J, Finset.sum_congr rfl (fun I _ => by rw [hC I])]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro K _
      rw [Matrix.mul_apply, sum_pow_char, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      simp only [cm, Cm, Matrix.of_apply]
      ring
    have e2 : h ^ p * pMonomial p (fun i => ((t i : S) : Ω)) J = ∑ K, pMonomial p (fun i => ((t i : S) : Ω)) K * (Matrix.diagonal (fun _ => h) J K) ^ p := by
      rw [Finset.sum_eq_single J]
      · simp only [Matrix.diagonal_apply_eq]; ring
      · intro K _ hK
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hK), zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
      · intro hJ; exact absurd (Finset.mem_univ J) hJ
    have m1 : ∀ K, (cm * Cm) J K ∈ S := fun K => by
      rw [Matrix.mul_apply]
      exact S.sum_mem (fun I _ => S.mul_mem (hcS J I) (hCS I K))
    have m2 : ∀ K, Matrix.diagonal (fun _ => h) J K ∈ S := fun K => by
      by_cases hJK : J = K
      · subst hJK; rw [Matrix.diagonal_apply_eq]; exact hhS
      · rw [Matrix.diagonal_apply_ne _ hJK]; exact S.zero_mem
    have := eq_of_sum_pMonomial_mul_pow_eq S t ht _ _ m1 m2 (e1.symm.trans e2)
    exact congrFun this K
  have key2 : Cm * cm = Matrix.diagonal (fun _ => h) := by
    ext I K
    have e1 : h ^ p * pMonomial p (fun i => ((τ i : L) : Ω)) I = ∑ K, pMonomial p (fun i => ((τ i : L) : Ω)) K * ((Cm * cm) I K) ^ p := by
      rw [hC I, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun J _ => by
        rw [show h ^ p * (pMonomial p (fun i => ((t i : S) : Ω)) J * C I J ^ p) = C I J ^ p * (h ^ p * pMonomial p (fun i => ((t i : S) : Ω)) J) by ring, hc J, Finset.mul_sum])]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro K _
      rw [Matrix.mul_apply, sum_pow_char, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      simp only [cm, Cm, Matrix.of_apply]
      ring
    have e2 : h ^ p * pMonomial p (fun i => ((τ i : L) : Ω)) I = ∑ K, pMonomial p (fun i => ((τ i : L) : Ω)) K * (Matrix.diagonal (fun _ => h) I K) ^ p := by
      rw [Finset.sum_eq_single I]
      · simp only [Matrix.diagonal_apply_eq]; ring
      · intro K _ hK
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hK), zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
      · intro hI; exact absurd (Finset.mem_univ I) hI
    have m1 : ∀ K, (Cm * cm) I K ∈ S := fun K => by
      rw [Matrix.mul_apply]
      exact S.sum_mem (fun J _ => S.mul_mem (hCS I J) (hcS J K))
    have m2 : ∀ K, Matrix.diagonal (fun _ => h) I K ∈ S := fun K => by
      by_cases hIK : I = K
      · subst hIK; rw [Matrix.diagonal_apply_eq]; exact hhS
      · rw [Matrix.diagonal_apply_ne _ hIK]; exact S.zero_mem
    have := hU' _ _ m1 m2 (e1.symm.trans e2)
    exact congrFun this K
  have hcard := card_eq_of_mul_eq_diagonal cm Cm h h0 key1 key2
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
