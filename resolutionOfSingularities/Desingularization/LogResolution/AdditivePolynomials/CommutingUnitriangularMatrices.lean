import Desingularization.LogResolution.AdditivePolynomials.ExponentialBasisPolynomial
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {M : ℕ}

lemma diag_mul_of_hasLevel_zero {x y : Matrix (Fin M) (Fin M) κ} (hx : HasLevel 0 x) (hy : HasLevel 0 y) (a : Fin M) :
    (x * y) a a = x a a * y a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hy j a (by simp; exact h), mul_zero]
    · rw [hx a j (by simp; exact h), zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma hasLevel_zero_and_pow_eq_of_mem_adjoin [NeZero M] (S : Set (Matrix (Fin M) (Fin M) κ)) (hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hSut : ∀ x ∈ S, IsLowerUnitriangular x) (hSp : ∀ x ∈ S, x ^ p = 1) {y : Matrix (Fin M) (Fin M) κ}
    (hy : y ∈ Algebra.adjoin κ S) : HasLevel 0 y ∧ ∃ c : κ, (∀ a, y a a = c) ∧ y ^ p = c ^ p • 1 := by
  have hcomm : ∀ y ∈ Algebra.adjoin κ S, ∀ z ∈ Algebra.adjoin κ S, Commute y z := by
    intro y hy z hz
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hz fun b hb => ?_
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun b' hb' => hSc b hb b' hb').symm
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact ⟨hasLevel_zero_of_isLowerUnitriangular (hSut x hx), 1, (hSut x hx).1, by rw [hSp x hx]; simp⟩
  | algebraMap r =>
    refine ⟨?_, r, fun a => by simp [Algebra.algebraMap_eq_smul_one], ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one]; exact one_hasLevel_zero.smul r
    · rw [Algebra.algebraMap_eq_smul_one, smul_pow, one_pow]
  | add x z hx hz ihx ihz =>
    obtain ⟨hx0, c, hc, hcp⟩ := ihx
    obtain ⟨hz0, d, hd, hdp⟩ := ihz
    refine ⟨hx0.add hz0, c + d, fun a => by simp [hc a, hd a], ?_⟩
    rw [add_pow_char_of_commute p (hcomm x hx z hz), hcp, hdp, add_pow_char, add_smul]
  | mul x z hx hz ihx ihz =>
    obtain ⟨hx0, c, hc, hcp⟩ := ihx
    obtain ⟨hz0, d, hd, hdp⟩ := ihz
    refine ⟨by simpa using hx0.mul hz0, c * d, fun a => by rw [diag_mul_of_hasLevel_zero hx0 hz0, hc a, hd a], ?_⟩
    rw [(hcomm x hx z hz).mul_pow, hcp, hdp, smul_mul_smul, one_mul, mul_pow]

def subalgebraLevel (A : Subalgebra κ (Matrix (Fin M) (Fin M) κ)) (k : ℕ) : Submodule κ A where
  carrier := {x | HasLevel k (x : Matrix (Fin M) (Fin M) κ)}
  add_mem' := fun hx hy => by simpa using hx.add hy
  zero_mem' := by simpa using zero_hasLevel (κ := κ) (M := M) k
  smul_mem' := fun c x hx => by simpa using hx.smul c

open scoped IsMulCommutative in
theorem exists_injective_polynomial_hom_of_commute_unitriangular [NeZero M] (S : Set (Matrix (Fin M) (Fin M) κ)) (hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hSut : ∀ x ∈ S, IsLowerUnitriangular x) (hSp : ∀ x ∈ S, x ^ p = 1) :
    ∃ (N : ℕ) (E : (Fin N → κ) → Matrix (Fin M) (Fin M) κ) (P : Fin M → Fin M → MvPolynomial (Fin N) κ),
      (∀ t t', E (t + t') = E t * E t') ∧ E 0 = 1 ∧ Function.Injective E ∧ (∀ g ∈ S, ∃ t, E t = g) ∧
      ∀ t a l, E t a l = eval t (P a l) := by
  classical
  have : IsMulCommutative (Algebra.adjoin κ S) :=
    Algebra.isMulCommutative_adjoin κ (fun x hx y hy _ ↦ hSc x hx y hy)
  set L := subalgebraLevel (Algebra.adjoin κ S)
  have hL : IsNilpotentFiltration p L M := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · ext x; simp only [Submodule.mem_top, iff_true]
      exact (hasLevel_zero_and_pow_eq_of_mem_adjoin (p := p) S hSc hSut hSp x.2).1
    · intro k x hx; exact HasLevel.mono (Nat.le_succ k) hx
    · intro i j x y hx hy; exact HasLevel.mul hx hy
    · ext x; simp only [Submodule.mem_bot]
      constructor
      · intro hx; exact Subtype.ext (HasLevel.eq_zero_of_le le_rfl hx)
      · rintro rfl; exact zero_hasLevel M
    · intro x hx
      obtain ⟨-, c, hc, hcp⟩ := hasLevel_zero_and_pow_eq_of_mem_adjoin (p := p) S hSc hSut hSp x.2
      have a0 : Fin M := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
      have : c = 0 := by rw [← hc a0]; exact hx a0 a0 (by omega)
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow, hcp, this, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul]; rfl
  obtain ⟨P₀, hP₀⟩ := exists_mvPolynomial_prodExpBasis_eq_eval (p := p) (L := L) (K := M)
  let σ := Fintype.equivFin (GradedBasisIndex L M)
  let ent : Fin M → Fin M → (Algebra.adjoin κ S) →ₗ[κ] κ := fun a l =>
    { toFun := fun y => (y : Matrix (Fin M) (Fin M) κ) a l
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  refine ⟨Fintype.card (GradedBasisIndex L M), fun t => ((prodExpBasis p L M (t ∘ ⇑σ) : Algebra.adjoin κ S) : Matrix (Fin M) (Fin M) κ),
    fun a l => rename σ (∑ u ∈ P₀.support, monomial u (ent a l (P₀.coeff u))), ?_, ?_, ?_, ?_, ?_⟩
  · intro t t'
    beta_reduce
    rw [show (t + t') ∘ ⇑σ = t ∘ ⇑σ + t' ∘ ⇑σ from rfl, prodExpBasis_add hL]; rfl
  · beta_reduce
    rw [show (0 : Fin (Fintype.card (GradedBasisIndex L M)) → κ) ∘ ⇑σ = 0 from rfl, prodExpBasis_zero]; rfl
  · intro t t' h
    beta_reduce at h
    have h1 := prodExpBasis_injective hL (Subtype.ext h)
    funext i
    have := congrFun h1 (σ.symm i)
    simpa using this
  · intro g hg
    have hgA : g ∈ Algebra.adjoin κ S := Algebra.subset_adjoin hg
    have hx : (⟨g, hgA⟩ : Algebra.adjoin κ S) - 1 ∈ L 1 := by
      show HasLevel 1 (g - 1); exact sub_one_hasLevel_one_of_isLowerUnitriangular (hSut g hg)
    obtain ⟨t, ht⟩ := exists_prodExpBasis_eq_one_add hL _ hx
    refine ⟨t ∘ ⇑σ.symm, ?_⟩
    have : (t ∘ ⇑σ.symm) ∘ ⇑σ = t := by funext i; simp
    beta_reduce
    rw [this, ht, add_sub_cancel]
  · intro t a l
    beta_reduce
    rw [eval_rename, eval_sum_monomial_map_coeff, ← hP₀]; rfl

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
