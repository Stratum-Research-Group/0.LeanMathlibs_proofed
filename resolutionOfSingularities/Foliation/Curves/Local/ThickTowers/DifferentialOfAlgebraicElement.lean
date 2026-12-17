import Foliation.Curves.Local.ThickTowers.DifferentialForms
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

open Foliation.Curves.Local.Derivations Polynomial

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

section

theorem boundedDifferential_map_add (N : IntermediateField k Ω) (x y : Ω) : boundedDifferential N (x + y) = boundedDifferential N x + boundedDifferential N y := by
  ext θ; show (θ : Derivation k Ω Ω) (x + y) = (θ : Derivation k Ω Ω) x + (θ : Derivation k Ω Ω) y
  exact _root_.map_add _ x y

theorem boundedDifferential_map_zero (N : IntermediateField k Ω) : boundedDifferential N (0 : Ω) = 0 := by
  ext θ; show (θ : Derivation k Ω Ω) 0 = 0; exact _root_.map_zero _

theorem boundedDifferential_map_mul (N : IntermediateField k Ω) (x y : Ω) : boundedDifferential N (x * y) = x • boundedDifferential N y + y • boundedDifferential N x := by
  ext θ
  show (θ : Derivation k Ω Ω) (x * y) = x * (θ : Derivation k Ω Ω) y + y * (θ : Derivation k Ω Ω) x
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem boundedDifferential_map_pow (N : IntermediateField k Ω) (x : Ω) (n : ℕ) :
    boundedDifferential N (x ^ n) = ((n : Ω) * x ^ (n - 1)) • boundedDifferential N x := by
  ext θ
  show (θ : Derivation k Ω Ω) (x ^ n) = ((n : Ω) * x ^ (n - 1)) * (θ : Derivation k Ω Ω) x
  rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]; ring

theorem boundedDifferential_map_inv (N : IntermediateField k Ω) (x : Ω) : boundedDifferential N x⁻¹ = (-x⁻¹ ^ 2) • boundedDifferential N x := by
  ext θ
  show (θ : Derivation k Ω Ω) x⁻¹ = (-x⁻¹ ^ 2) * (θ : Derivation k Ω Ω) x
  rw [Derivation.leibniz_inv, smul_eq_mul]

theorem boundedDifferential_algebraMap_eq_zero (N : IntermediateField k Ω) (c : k) : boundedDifferential N (algebraMap k Ω c) = 0 := by
  ext θ; show (θ : Derivation k Ω Ω) (algebraMap k Ω c) = 0; exact Derivation.map_algebraMap _ c

end

theorem boundedDifferential_mem_span_boundedDifferential_of_mem_relAlgClosureAdjoin [CharZero k] (N M : IntermediateField k Ω) (S : Set Ω) (h : Ω)
    (hh : h ∈ relAlgClosureAdjoin M S) : boundedDifferential N h ∈ Submodule.span Ω (boundedDifferential N '' ((M : Set Ω) ∪ S)) := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  set V := Submodule.span Ω (boundedDifferential N '' ((M : Set Ω) ∪ S)) with hV
  let Fd : IntermediateField k Ω :=
    { carrier := {a | boundedDifferential N a ∈ V}
      mul_mem' := fun {a b} ha hb => by
        show boundedDifferential N (a * b) ∈ V
        rw [boundedDifferential_map_mul]; exact add_mem (V.smul_mem a hb) (V.smul_mem b ha)
      one_mem' := by
        show boundedDifferential N 1 ∈ V
        rw [← _root_.map_one (algebraMap k Ω), boundedDifferential_algebraMap_eq_zero]; exact zero_mem _
      add_mem' := fun {a b} ha hb => by
        show boundedDifferential N (a + b) ∈ V
        rw [boundedDifferential_map_add]; exact add_mem ha hb
      zero_mem' := by show boundedDifferential N 0 ∈ V; rw [boundedDifferential_map_zero]; exact zero_mem _
      algebraMap_mem' := fun c => by
        show boundedDifferential N (algebraMap k Ω c) ∈ V; rw [boundedDifferential_algebraMap_eq_zero]; exact zero_mem _
      inv_mem' := fun a ha => by
        show boundedDifferential N a⁻¹ ∈ V
        rw [boundedDifferential_map_inv]; exact V.smul_mem _ ha }
  set A : IntermediateField k Ω := IntermediateField.adjoin k ((M : Set Ω) ∪ S) with hA
  have hAF : A ≤ Fd := IntermediateField.adjoin_le_iff.mpr fun x hx =>
    (Submodule.subset_span ⟨x, hx, rfl⟩ : boundedDifferential N x ∈ V)
  have hAV : ∀ a : A, boundedDifferential N (a : Ω) ∈ V := fun a => hAF a.2
  have hint : IsIntegral A h := (mem_relAlgClosure_iff A h).mp hh
  have key : ∀ q : A[X], boundedDifferential N (aeval h q) - aeval h (derivative q) • boundedDifferential N h ∈ V := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      have e : boundedDifferential N (aeval h (p + q)) - aeval h (derivative (p + q)) • boundedDifferential N h =
          (boundedDifferential N (aeval h p) - aeval h (derivative p) • boundedDifferential N h) +
            (boundedDifferential N (aeval h q) - aeval h (derivative q) • boundedDifferential N h) := by
        rw [_root_.map_add, derivative_add, _root_.map_add, boundedDifferential_map_add, add_smul]; abel
      rw [e]; exact add_mem hp hq
    | monomial n a =>
      rw [aeval_monomial, derivative_monomial, aeval_monomial, boundedDifferential_map_mul, boundedDifferential_map_pow]
      have e : (algebraMap A Ω a) • (((n : Ω) * h ^ (n - 1)) • boundedDifferential N h) +
          h ^ n • boundedDifferential N (algebraMap A Ω a) - (algebraMap A Ω (a * (n : A)) * h ^ (n - 1)) • boundedDifferential N h =
          h ^ n • boundedDifferential N (algebraMap A Ω a) := by
        rw [_root_.map_mul, _root_.map_natCast, smul_smul, mul_assoc]; abel
      rw [e]; exact V.smul_mem _ (hAV a)
  have h1 := key (minpoly A h)
  rw [minpoly.aeval, boundedDifferential_map_zero, zero_sub, neg_mem_iff] at h1
  have hsep : (minpoly A h).Separable := (minpoly.irreducible hint).separable
  have hne : aeval h (derivative (minpoly A h)) ≠ 0 :=
    hsep.aeval_derivative_ne_zero (minpoly.aeval A h)
  exact (Submodule.smul_mem_iff V hne).mp h1

end Foliation.Curves.Local.ThickTowers
