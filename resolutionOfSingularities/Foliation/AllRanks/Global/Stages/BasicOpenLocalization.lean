import Mathlib
import Foliation.AllRanks.Global.Stages.ChartPointBasicOpenProof

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

open Statement.RationalCharts Compat.Torification Resolution Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem ChartLocalization.exists_eq_div_pow_of_mem_awayE (A : Subalgebra k E) {g : E} (hg : g ∈ A) (hg0 : g ≠ 0) {x : E} (hx : x ∈ awayE A g) :
    ∃ a ∈ A, ∃ n : ℕ, x = a / g ^ n := by
  let T : Subalgebra k E :=
    { carrier := {z | ∃ a ∈ A, ∃ n : ℕ, z = a / g ^ n}
      mul_mem' := by
        rintro _ _ ⟨a, ha, m, rfl⟩ ⟨b, hb, n, rfl⟩
        exact ⟨a * b, A.mul_mem ha hb, m + n, by rw [pow_add, div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, m, rfl⟩ ⟨b, hb, n, rfl⟩
        refine ⟨a * g ^ n + b * g ^ m, A.add_mem (A.mul_mem ha (A.pow_mem hg n)) (A.mul_mem hb (A.pow_mem hg m)),
          m + n, ?_⟩
        have h1 : g ^ m ≠ 0 := pow_ne_zero _ hg0
        have h2 : g ^ n ≠ 0 := pow_ne_zero _ hg0
        rw [pow_add]; field_simp
      algebraMap_mem' := fun c => ⟨algebraMap k E c, A.algebraMap_mem c, 0, by simp⟩ }
  have hle : awayE A g ≤ T := by
    show Algebra.adjoin k _ ≤ T
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | rfl)
    · exact ⟨z, hz, 0, by simp⟩
    · exact ⟨1, A.one_mem, 1, by simp⟩
  exact hle hx

theorem ChartLocalization.fg_le_iff_exists_generators_mem {S T : Subalgebra k E} (hS : S.FG) : S ≤ T ↔ ∃ s : Finset E, Algebra.adjoin k (s : Set E) = S ∧ ∀ x ∈ s, x ∈ T := by
  constructor
  · intro h; obtain ⟨s, hs⟩ := hS; exact ⟨s, hs, fun x hx => h (hs ▸ Algebra.subset_adjoin hx)⟩
  · rintro ⟨s, hs, hsT⟩; rw [← hs]; exact Algebra.adjoin_le hsT

theorem ChartLocalization.awayE_le_of_inv_mem {A T : Subalgebra k E} {g : E} (hAT : A ≤ T) (hg : g⁻¹ ∈ T) : awayE A g ≤ T := by
  show Algebra.adjoin k _ ≤ T
  refine Algebra.adjoin_le ?_
  rintro z (hz | rfl)
  · exact hAT hz
  · exact hg

open Polynomial in
theorem ChartLocalization.exists_mul_isIntegral_of_denominators {S T : Subalgebra k E} (Mo : Submonoid E) (hMoS : ∀ u ∈ Mo, u ∈ S)
    (hST : ∀ c ∈ T, ∃ u ∈ Mo, u * c ∈ S) {x : E} (hx : IsIntegral T x) :
    ∃ u ∈ Mo, IsIntegral S (u * x) := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  set n := p.natDegree with hn
  have hc : ∀ i, ∃ u ∈ Mo, u * ((p.coeff i : T) : E) ∈ S := fun i => hST _ (p.coeff i).2
  choose uf huf hufc using hc
  let u : E := ∏ i ∈ Finset.range n, uf i
  have huMo : u ∈ Mo := Mo.prod_mem fun i _ => huf i
  refine ⟨u, huMo, ?_⟩
  have hpow : ∀ i < n, u ^ (n - i) * ((p.coeff i : T) : E) ∈ S := by
    intro i hi
    have h1 : u = uf i * ∏ i' ∈ (Finset.range n).erase i, uf i' := (Finset.mul_prod_erase _ _ (Finset.mem_range.2 hi)).symm
    have e : u ^ (n - i) * ((p.coeff i : T) : E) =
        u ^ (n - i - 1) * (∏ i' ∈ (Finset.range n).erase i, uf i') * (uf i * ((p.coeff i : T) : E)) := by
      have h2 : n - i = (n - i - 1) + 1 := by omega
      have h3 : u * ((p.coeff i : T) : E) = (∏ i' ∈ (Finset.range n).erase i, uf i') * (uf i * ((p.coeff i : T) : E)) := by
        rw [h1]; ring
      conv_lhs => rw [h2, pow_succ, mul_assoc, h3, ← mul_assoc]
    rw [e]
    exact S.mul_mem (S.mul_mem (S.pow_mem (hMoS u huMo) _) (S.prod_mem fun i' _ => hMoS _ (huf i'))) (hufc i)
  let b : ℕ → S := fun i => if h : i < n then ⟨u ^ (n - i) * ((p.coeff i : T) : E), hpow i h⟩ else 0
  let q : S[X] := X ^ n + ∑ i ∈ Finset.range n, C (b i) * X ^ i
  have hdeg : (∑ i ∈ Finset.range n, C (b i) * X ^ i).degree < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (α := WithBot ℕ) (WithBot.bot_lt_coe n)).mpr fun i hi =>
      lt_of_le_of_lt (degree_C_mul_X_pow_le i _) (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi))
  refine ⟨q, monic_X_pow_add hdeg, ?_⟩
  have hpx' := hpx
  rw [hp.as_sum, eval₂_add, eval₂_X_pow, eval₂_finsetSum] at hpx'
  simp only [q, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  have e2 : ∀ i ∈ Finset.range n, algebraMap S E (b i) * (u * x) ^ i =
      u ^ n * (algebraMap T E (p.coeff i) * x ^ i) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    simp only [b, dif_pos hi']
    show u ^ (n - i) * ((p.coeff i : T) : E) * (u * x) ^ i = u ^ n * (((p.coeff i : T) : E) * x ^ i)
    rw [mul_pow]
    have : u ^ n = u ^ (n - i) * u ^ i := by rw [← pow_add, Nat.sub_add_cancel hi'.le]
    rw [this]; ring
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, mul_pow, ← mul_add]
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow] at hpx'
  rw [hpx', mul_zero]
