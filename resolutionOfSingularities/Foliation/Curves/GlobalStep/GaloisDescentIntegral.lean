import Foliation.Curves.GlobalStep.BlowupGaloisDescentComponents
import Foliation.Curves.GlobalStep.KummerGaloisTransitive
import Foliation.Compat.Algebra.NormalizedBlowupChart

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra GlobalStep Compat.Patching

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem integralClosureInField_eq_Ocl (B : Subalgebra k K) : (integralClosureInField B : Set L) = integralClosureSet B := rfl

theorem mem_contraction_iff_algebraMap_mem {R : Subalgebra k L} {x : K} : x ∈ contraction (K := K) R ↔ algebraMap K L x ∈ R := by
  simp [contraction, Subalgebra.mem_comap]

theorem isUnitIn_contraction_iff {R : Subalgebra k L} {x : K} : IsUnitIn (contraction (K := K) R) x ↔ IsUnitIn R (algebraMap K L x) := by
  simp only [IsUnitIn, mem_contraction_iff_algebraMap_mem, map_inv₀, ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]

theorem mem_integralClosureInField_iff_isIntegral (B : Subalgebra k K) (x : L) : x ∈ (integralClosureInField B : Set L) ↔ IsIntegral B x := by
  constructor
  · rintro ⟨p, hp, hc, he⟩
    have hl : p ∈ Polynomial.lifts (algebraMap B K) :=
      (Polynomial.lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
    refine ⟨q, hqm, ?_⟩
    rw [← hq, Polynomial.eval₂_map] at he
    exact he
  · rintro ⟨q, hqm, he⟩
    refine ⟨q.map (algebraMap B K), hqm.map _, fun j => ?_, ?_⟩
    · rw [Polynomial.coeff_map]; exact (q.coeff j).2
    · rw [Polynomial.eval₂_map]; exact he

theorem mem_of_algebraMap_mem_integralClosureInField' (B : Subalgebra k K) (hB : ∀ x : K, IsIntegral B x → x ∈ B) {x : K}
    (hx : algebraMap K L x ∈ (integralClosureInField B : Set L)) : x ∈ B := by
  obtain ⟨p, hp, hc, he⟩ := hx
  rw [Polynomial.eval₂_at_apply, map_eq_zero_iff _ (algebraMap K L).injective] at he
  have hl : p ∈ Polynomial.lifts (algebraMap B K) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
  exact hB x ⟨q, hqm, by rw [← Polynomial.eval_map, hq]; exact he⟩

section Gal
variable [FiniteDimensional K L] [IsGalois K L]

theorem exists_algebraMap_eq_of_galois_fixed {x : L} (h : ∀ σ : L ≃ₐ[K] L, σ x = x) : ∃ y : K, algebraMap K L y = x :=
  (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x).2 h

theorem algEquiv_apply_prod_conjugates (x : L) (τ : L ≃ₐ[K] L) : τ (∏ σ : L ≃ₐ[K] L, σ x) = ∏ σ : L ≃ₐ[K] L, σ x := by
  rw [map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => rfl)

theorem exists_mem_algebraMap_eq_prod_conjugates (B : Subalgebra k K) (hB : ∀ x : K, IsIntegral B x → x ∈ B) {x : L}
    (hx : x ∈ (integralClosureInField B : Set L)) : ∃ n ∈ B, algebraMap K L n = ∏ σ : L ≃ₐ[K] L, σ x := by
  obtain ⟨n, hn⟩ := exists_algebraMap_eq_of_galois_fixed (K := K) (algEquiv_apply_prod_conjugates (K := K) x)
  refine ⟨n, mem_of_algebraMap_mem_integralClosureInField' (L := L) B hB ?_, hn⟩
  rw [hn, integralClosureInField_eq_Ocl]
  have hB' : ∀ σ : L ≃ₐ[K] L, σ x ∈ integralClosureSet (L := L) B := fun σ => algEquiv_mem_integralClosureSet B σ hx

  have hint : ∀ σ : L ≃ₐ[K] L, IsIntegral B (σ x) := fun σ => (mem_integralClosureInField_iff_isIntegral B _).1 (hB' σ)
  have : IsIntegral B (∏ σ : L ≃ₐ[K] L, σ x) := by
    classical
    refine Finset.prod_induction _ (fun y => IsIntegral B y) (fun a b ha hb => ha.mul hb) isIntegral_one ?_
    intro σ _; exact hint σ
  exact (mem_integralClosureInField_iff_isIntegral B _).2 this

end Gal

end Foliation.Curves.GlobalStep
