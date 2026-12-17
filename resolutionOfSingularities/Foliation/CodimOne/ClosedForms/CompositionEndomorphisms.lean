import Mathlib

open Polynomial

namespace Foliation.CodimOne.ClosedForms

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def compLeftEnd (a : Module.End K W) : Module.End K (V →ₗ[K] W) where
  toFun φ := a ∘ₗ φ
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' _ _ := LinearMap.comp_smul _ _ _

def compRightEnd (b : Module.End K V) : Module.End K (V →ₗ[K] W) where
  toFun φ := φ ∘ₗ b
  map_add' _ _ := LinearMap.add_comp _ _ _
  map_smul' _ _ := LinearMap.smul_comp _ _ _

@[simp] theorem compLeftEnd_apply (a : Module.End K W) (φ : V →ₗ[K] W) : compLeftEnd a φ = a ∘ₗ φ := rfl
@[simp] theorem compRightEnd_apply (b : Module.End K V) (φ : V →ₗ[K] W) : compRightEnd (W := W) b φ = φ ∘ₗ b := rfl

theorem compLeftEnd_commute_compRightEnd (a : Module.End K W) (b : Module.End K V) :
    Commute (compLeftEnd (V := V) a) (compRightEnd (W := W) b) := by
  ext φ v; rfl

theorem compLeftEnd_pow (a : Module.End K W) (n : ℕ) : (compLeftEnd (V := V) a) ^ n = compLeftEnd (a ^ n) := by
  induction n with
  | zero => ext φ v; rfl
  | succ n ih => rw [pow_succ', ih, pow_succ']; ext φ v; rfl

theorem compRightEnd_pow (b : Module.End K V) (n : ℕ) : (compRightEnd (W := W) b) ^ n = compRightEnd (b ^ n) := by
  induction n with
  | zero => ext φ v; rfl
  | succ n ih => rw [pow_succ', ih, pow_succ]; ext φ v; rfl

theorem aeval_compLeftEnd (a : Module.End K W) (p : K[X]) : aeval (compLeftEnd (V := V) a) p = compLeftEnd (aeval a p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [_root_.map_add, _root_.map_add, hp, hq]; ext φ v; rfl
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, compLeftEnd_pow]
    ext φ v
    simp [Algebra.algebraMap_eq_smul_one]

theorem aeval_compRightEnd (b : Module.End K V) (p : K[X]) : aeval (compRightEnd (W := W) b) p = compRightEnd (aeval b p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [_root_.map_add, _root_.map_add, hp, hq]; ext φ v; simp
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, compRightEnd_pow]
    ext φ v
    simp [Algebra.algebraMap_eq_smul_one]

theorem compLeftEnd_isSemisimple [FiniteDimensional K W] {a : Module.End K W} (ha : a.IsSemisimple) :
    (compLeftEnd (V := V) a).IsSemisimple :=
  Module.End.isSemisimple_of_squarefree_aeval_eq_zero ha.minpoly_squarefree
    (by rw [aeval_compLeftEnd, minpoly.aeval]; ext φ v; simp)

theorem compRightEnd_isSemisimple [FiniteDimensional K V] {b : Module.End K V} (hb : b.IsSemisimple) :
    (compRightEnd (W := W) b).IsSemisimple :=
  Module.End.isSemisimple_of_squarefree_aeval_eq_zero hb.minpoly_squarefree
    (by rw [aeval_compRightEnd, minpoly.aeval]; ext φ v; simp)

theorem compLeftEnd_isNilpotent {a : Module.End K W} (ha : IsNilpotent a) : IsNilpotent (compLeftEnd (V := V) a) := by
  obtain ⟨k, hk⟩ := ha
  exact ⟨k, by rw [compLeftEnd_pow, hk]; ext φ v; simp⟩

theorem compRightEnd_isNilpotent {b : Module.End K V} (hb : IsNilpotent b) : IsNilpotent (compRightEnd (W := W) b) := by
  obtain ⟨k, hk⟩ := hb
  exact ⟨k, by rw [compRightEnd_pow, hk]; ext φ v; simp⟩

section Transfer

variable {Q H : Type*} [AddCommGroup Q] [Module K Q] [AddCommGroup H] [Module K H]

theorem comp_pow_eq_pow_comp_of_comp_eq (ι : Q →ₗ[K] H) (A : Module.End K Q) (Λ : Module.End K H) (hc : ι ∘ₗ A = Λ ∘ₗ ι)
    (n : ℕ) : ι ∘ₗ (A ^ n) = (Λ ^ n) ∘ₗ ι := by
  induction n with
  | zero => ext; simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih,
      LinearMap.comp_assoc, hc, LinearMap.comp_assoc]

theorem comp_aeval_eq_aeval_comp_of_comp_eq (ι : Q →ₗ[K] H) (A : Module.End K Q) (Λ : Module.End K H) (hc : ι ∘ₗ A = Λ ∘ₗ ι)
    (p : K[X]) : ι ∘ₗ aeval A p = aeval Λ p ∘ₗ ι := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [_root_.map_add, _root_.map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, LinearMap.comp_smul, LinearMap.smul_comp,
      comp_pow_eq_pow_comp_of_comp_eq ι A Λ hc]

theorem isSemisimple_of_injective_of_comp_eq [FiniteDimensional K H] (ι : Q →ₗ[K] H) (hι : Function.Injective ι)
    (A : Module.End K Q) (Λ : Module.End K H) (hc : ι ∘ₗ A = Λ ∘ₗ ι) (hΛ : Λ.IsSemisimple) :
    A.IsSemisimple := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hΛ.minpoly_squarefree ?_
  ext q
  apply hι
  have := congrArg (fun f => f q) (comp_aeval_eq_aeval_comp_of_comp_eq ι A Λ hc (minpoly K Λ))
  simp only [LinearMap.coe_comp, Function.comp_apply, minpoly.aeval, LinearMap.zero_apply] at this
  simpa using this

theorem isNilpotent_of_injective_of_comp_eq (ι : Q →ₗ[K] H) (hι : Function.Injective ι)
    (A : Module.End K Q) (Λ : Module.End K H) (hc : ι ∘ₗ A = Λ ∘ₗ ι) (hΛ : IsNilpotent Λ) :
    IsNilpotent A := by
  obtain ⟨k, hk⟩ := hΛ
  refine ⟨k, ?_⟩
  ext q
  apply hι
  have := congrArg (fun f => f q) (comp_pow_eq_pow_comp_of_comp_eq ι A Λ hc k)
  simp only [LinearMap.coe_comp, Function.comp_apply, hk, LinearMap.zero_apply] at this
  simpa using this

end Transfer

theorem apply_mem_of_mem_adjoin_singleton_of_stable {E : Type*} [AddCommGroup E] [Module K E] (T s : Module.End K E)
    (hs : s ∈ Algebra.adjoin K {T}) (U : Submodule K E) (hU : ∀ x ∈ U, T x ∈ U) : ∀ x ∈ U, s x ∈ U := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff] at hx; subst hx; exact hU
  | algebraMap r => intro x hx; simpa [Algebra.algebraMap_eq_smul_one] using U.smul_mem r hx
  | add x y _ _ hx hy => intro z hz; exact U.add_mem (hx z hz) (hy z hz)
  | mul x y _ _ hx hy => intro z hz; exact hx _ (hy z hz)

end Foliation.CodimOne.ClosedForms
