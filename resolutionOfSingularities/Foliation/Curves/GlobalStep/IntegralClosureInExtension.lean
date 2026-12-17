import Foliation.Curves.GlobalStep.BlowupGaloisDescentComponents

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Polynomial

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem integralClosureInField_eq_setOf_isIntegral (A : Subalgebra k K) : (integralClosureInField A : Set L) = {x : L | IsIntegral A x} := by
  ext x
  constructor
  · rintro ⟨p, hp, hc, he⟩
    have hl : p ∈ Polynomial.lifts (algebraMap A K) :=
      (Polynomial.lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
    refine ⟨q, hqm, ?_⟩
    rw [← hq, Polynomial.eval₂_map] at he
    exact he
  · rintro ⟨q, hqm, he⟩
    refine ⟨q.map (algebraMap A K), hqm.map _, fun j => ?_, ?_⟩
    · rw [Polynomial.coeff_map]; exact (q.coeff j).2
    · rw [Polynomial.eval₂_map]; exact he

theorem algebraMap_mem_integralClosureInField' (A : Subalgebra k K) {a : K} (ha : a ∈ A) : algebraMap K L a ∈ (integralClosureInField A : Set L) := by
  rw [integralClosureInField_eq_setOf_isIntegral]
  exact isIntegral_algebraMap (R := A) (x := (⟨a, ha⟩ : A))

theorem mem_of_algebraMap_mem_integralClosureInField_of_isChart {A : Subalgebra k K} (hA : IsAffineChart A) {x : K} (hx : algebraMap K L x ∈ (integralClosureInField A : Set L)) :
    x ∈ A := by
  obtain ⟨p, hp, hc, he⟩ := hx
  rw [Polynomial.eval₂_at_apply, _root_.map_eq_zero_iff _ (algebraMap K L).injective] at he
  have hl : p ∈ Polynomial.lifts (algebraMap A K) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
  exact hA.2.2 x ⟨q, hqm, by rw [← Polynomial.eval_map, hq]; exact he⟩

theorem algEquiv_apply_mem_integralClosureInField'' (A : Subalgebra k K) (σ : L ≃ₐ[K] L) {x : L} (hx : x ∈ (integralClosureInField A : Set L)) :
    σ x ∈ (integralClosureInField A : Set L) := by
  obtain ⟨p, hp, hc, he⟩ := hx
  refine ⟨p, hp, hc, ?_⟩
  rw [← Polynomial.aeval_def] at he ⊢
  have := Polynomial.aeval_algHom_apply σ.toAlgHom x p
  rw [show σ x = σ.toAlgHom x from rfl, this, he, _root_.map_zero]

theorem isChart_of_coe_eq_integralClosureInField [CharZero k] [FiniteDimensional K L] {A : Subalgebra k K} (hA : IsAffineChart A)
    (At : Subalgebra k L) (hAt : (At : Set L) = integralClosureInField A) : IsAffineChart At := by
  let b := Module.finBasis K L
  refine isChart_integralClosure_of_finite A hA (Set.range b) (Set.finite_range _)
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic z)) ?_ At (by rw [hAt, integralClosureInField_eq_setOf_isIntegral])
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
  have hle : Submodule.span K (Set.range b) ≤ (IntermediateField.adjoin K (Set.range b)).toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]; intro z hz; exact IntermediateField.subset_adjoin K _ hz
  exact hle hx

end Foliation.Curves.GlobalStep
