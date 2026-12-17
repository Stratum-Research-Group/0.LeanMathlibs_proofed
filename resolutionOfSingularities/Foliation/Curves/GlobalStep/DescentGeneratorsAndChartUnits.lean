import Foliation.Curves.GlobalStep.LocalMembershipAtSpecPoints
import Foliation.Algebra.DerivationAlgebraicExtension

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.CompleteModels GlobalStep

universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem iteratedDerivationIdeal_eq_span_range_iterate (A : Subalgebra k L) (θ : Derivation k L L) (hA : ∀ a ∈ A, θ a ∈ A) {r : ℕ} (f : Fin r → L)
    (hf : ∀ i, f i ∈ A) (n : ℕ) :
    iteratedDerivationIdeal A θ f n = Ideal.span (Set.range (fun p : Fin (n + 1) × Fin r =>
      (⟨(⇑θ)^[p.1] (f p.2), derivation_iterate_mem A θ hA p.1 (hf p.2)⟩ : A))) := by
  unfold iteratedDerivationIdeal
  congr 1
  ext x
  constructor
  · rintro ⟨j, hj, i, hx⟩
    exact ⟨(⟨j, by omega⟩, i), Subtype.ext hx.symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, by have := p.1.2; omega, p.2, rfl⟩

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem isUnitIn_mul_of_isUnitIn {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_natCast_of_ne_zero (R : Subalgebra k K) {n : ℕ} (hn : n ≠ 0) : IsUnitIn R (n : K) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine ⟨natCast_mem R n, by exact_mod_cast hn, ?_⟩
  have : ((n : K))⁻¹ = algebraMap k K ((n : k)⁻¹) := by rw [map_inv₀, map_natCast]
  rw [this]; exact R.algebraMap_mem _

theorem isUnitIn_finsetProd_of_isUnitIn (R : Subalgebra k K) {ι : Type*} (s : Finset ι) (b : ι → K) (h : ∀ i ∈ s, IsUnitIn R (b i)) :
    IsUnitIn R (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul_of_isUnitIn (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {D : Derivation k K K} {X W V : Model k K}

theorem kummerChart_field_finiteDimensional {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (ch : KummerChart D X W V L) : FiniteDimensional K L := by
  have hint : ∀ x ∈ insert ch.g (Set.range ch.t), IsIntegral K x := by
    rintro x (rfl | ⟨i, rfl⟩)
    · exact IsIntegral.of_pow ch.m_pos (by rw [ch.g_pow]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow ch.m_pos (by rw [ch.t_pow]; exact isIntegral_algebraMap)
  have : Finite (insert ch.g (Set.range ch.t) : Set L) := ((Set.finite_range _).insert _).to_subtype
  have h := IntermediateField.finiteDimensional_adjoin hint
  rw [ch.adjoin_eq_top] at h
  exact (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv.finiteDimensional

end

end Foliation.Curves.GlobalStep
