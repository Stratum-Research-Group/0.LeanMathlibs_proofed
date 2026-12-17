import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryEquation
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule Classical
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

section
variable {π : IdealSheaf k K} {R R' : Subalgebra k K} (C : LogCoordinates R (π R)) (C' : LogCoordinates R' (π R'))
  (hs : IsPositiveOrthant C) (hs' : IsPositiveOrthant C') (hπR : π R ⊆ R) (hπR' : π R' ⊆ R') (hπ' : π R' = spanIn R' (π R))
  (hle : R ≤ R') (hloc : ∀ z ∈ R', ∃ a ∈ R, ∃ b ∈ R, IsUnitIn R' b ∧ z = a / b)
  (hspan : ∀ {z : K} {T : Set K}, z ∈ spanIn R' T → ∃ b ∈ R, IsUnitIn R' b ∧ b * z ∈ spanIn R T)
  (hnonU : ∀ T : Set K, T ⊆ nonUnitsIn R' → spanIn R' T ⊆ nonUnitsIn R')
  (hp : ∀ i : Fin C.r, (1 : K) ∉ boundaryStratumIdeal R C.boundaryEquation {i} ∧
    ∀ f ∈ R, ∀ g ∈ R, f * g ∈ boundaryStratumIdeal R C.boundaryEquation {i} → f ∈ boundaryStratumIdeal R C.boundaryEquation {i} ∨ g ∈ boundaryStratumIdeal R C.boundaryEquation {i})
  (hp' : ∀ j : Fin C'.r, (1 : K) ∉ boundaryStratumIdeal R' C'.boundaryEquation {j} ∧
    ∀ f ∈ R', ∀ g ∈ R', f * g ∈ boundaryStratumIdeal R' C'.boundaryEquation {j} → f ∈ boundaryStratumIdeal R' C'.boundaryEquation {j} ∨ g ∈ boundaryStratumIdeal R' C'.boundaryEquation {j})
include hs hs' hπR hπR' hπ' hle hloc hspan hnonU hp hp'

theorem exists_eq_unit_mul_monomial_of_mem_boundaryMonoid : ∀ m ∈ boundaryMonoid π R', ∃ b : Fin C.r → ℕ, ∃ u, IsUnitIn R' u ∧ m = u * monomial C.boundaryEquation b := by
  choose σ v hv he using exists_boundaryEquation_eq_unit_mul C C' hs hs' hπR hπR' hπ' hle hloc hspan hnonU hp hp'
  intro m hm
  obtain ⟨b, u, hu, rfl⟩ := exists_eq_mul_monomial_of_mem_boundaryMonoid C' hs' hm
  refine ⟨fun i => ∑ j ∈ Finset.univ.filter (fun j => σ j = i), b j, u * ∏ j, v j ^ b j,
    isUnitIn_mul hu (Finset.prod_induction _ (IsUnitIn R') (fun _ _ => isUnitIn_mul) (isUnitIn_one R')
      fun j _ => isUnitIn_pow (hv j) _), ?_⟩
  have e1 : monomial C'.boundaryEquation b = (∏ j, v j ^ b j) * ∏ j, C.boundaryEquation (σ j) ^ b j := by
    unfold monomial
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [he j, mul_pow]
  have e2 : ∏ j, C.boundaryEquation (σ j) ^ b j =
      monomial C.boundaryEquation (fun i => ∑ j ∈ Finset.univ.filter (fun j => σ j = i), b j) := by
    unfold monomial
    rw [← Finset.prod_fiberwise Finset.univ σ (fun j => C.boundaryEquation (σ j) ^ b j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  rw [e1, e2, mul_assoc]

theorem contraction_eq_spanIn_boundaryMonoid
    (hcolon : ∀ E a, IsUpperSet E → {f | f ∈ R ∧ monomial C.boundaryEquation a * f ∈ monomialIdeal R C.boundaryEquation E} = monomialIdeal R C.boundaryEquation {b | b + a ∈ E})
    (hprime : ∀ S : Set (Fin C.r), ∀ f ∈ R, ∀ g ∈ R, f * g ∈ boundaryStratumIdeal R C.boundaryEquation S → f ∈ boundaryStratumIdeal R C.boundaryEquation S ∨ g ∈ boundaryStratumIdeal R C.boundaryEquation S)
    (h1 : ∀ f ∈ R, f ≠ 0 → IsUpperSet (exponentUpperSet R C.boundaryEquation f) ∧ f ∈ monomialIdeal R C.boundaryEquation (exponentUpperSet R C.boundaryEquation f) ∧
      (minimalElements (exponentUpperSet R C.boundaryEquation f)).Finite ∧
      ∀ (s : Finset (Fin C.r → ℕ)) (c : (Fin C.r → ℕ) → K), (s : Set (Fin C.r → ℕ)) = minimalElements (exponentUpperSet R C.boundaryEquation f) →
        (∀ a ∈ s, c a ∈ R) → f = ∑ a ∈ s, monomial C.boundaryEquation a * c a → ∀ a ∈ s, c a ∉ boundaryStratumIdeal R C.boundaryEquation Set.univ)
    {N : Set K} (hN : N = spanIn R' (N ∩ boundaryMonoid π R')) :
    {f | f ∈ R ∧ f ∈ N} = spanIn R ({f | f ∈ R ∧ f ∈ N} ∩ boundaryMonoid π R) := by
  have hform := exists_eq_unit_mul_monomial_of_mem_boundaryMonoid C C' hs hs' hπR hπR' hπ' hle hloc hspan hnonU hp hp'
  apply subset_antisymm
  · rintro f ⟨hfR, hfN⟩
    by_cases h0 : f = 0
    · rw [h0]
      exact zero_mem_spanIn _ _
    obtain ⟨-, hfE, hfin, hcl⟩ := h1 f hfR h0
    have hall := monomial_mem_of_mem_exponentUpperSet (boundaryEquation_mem C hs) hle hspan hnonU hcolon hprime hform hN hfN hfE hfin.toFinset
      (Set.Finite.coe_toFinset hfin) (fun c hc hf => hcl _ c (Set.Finite.coe_toFinset hfin) hc hf)
    exact monomialIdeal_subset_spanIn (fun a ha => subset_spanIn R ({f | f ∈ R ∧ f ∈ N} ∩ boundaryMonoid π R)
      ⟨⟨monomial_mem C hs a, hall a ha⟩, monomial_mem_boundaryMonoid C hs hπR a⟩) hfE
  · exact spanIn_subset_of_closed (fun _ h => h.1) ⟨R.zero_mem, zero_mem_of_eq_spanIn_boundaryMonoid hN⟩
      (fun _ hx _ hy => ⟨R.add_mem hx.1 hy.1, add_mem_of_eq_spanIn_boundaryMonoid hN hx.2 hy.2⟩)
      (fun _ hr _ hx => ⟨R.mul_mem hr hx.1, mul_mem_of_eq_spanIn_boundaryMonoid hN (hle hr) hx.2⟩)

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
