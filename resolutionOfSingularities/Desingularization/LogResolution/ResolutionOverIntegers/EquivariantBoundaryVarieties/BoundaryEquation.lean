import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UnitMonomials
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule Classical
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem boundaryEquation_ne_zero {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (i : Fin C.r) : C.boundaryEquation i ≠ 0 := Units.ne_zero _

theorem monomial_zero {r : ℕ} (x : Fin r → K) : monomial x 0 = 1 := by simp [monomial]

theorem not_isUnitIn_boundaryEquation {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) (hs : IsPositiveOrthant C) (j : Fin C.r) :
    ¬ IsUnitIn R (C.boundaryEquation j) := by
  intro hu
  have h := C.inj _ (natCast_mem_monoid C hs (Pi.single j 1)) _ (natCast_mem_monoid C hs 0) (C.boundaryEquation j) hu
  have e1 := monomial_eq_monomialUnit C (Pi.single j 1)
  have e0 := monomial_eq_monomialUnit C 0
  rw [monomial_single] at e1
  rw [monomial_zero] at e0
  have := congrFun (h (by
    show ((monomialUnit C _ : Kˣ) : K) = C.boundaryEquation j * ((monomialUnit C _ : Kˣ) : K)
    rw [← e1, ← e0, mul_one])) j
  simp at this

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

theorem exists_boundaryEquation_eq_unit_mul (j : Fin C'.r) : ∃ i : Fin C.r, ∃ u, IsUnitIn R' u ∧ C'.boundaryEquation j = u * C.boundaryEquation i := by
  have hej : C'.boundaryEquation j ∈ R' := boundaryEquation_mem C' hs' j
  have hjn := not_isUnitIn_boundaryEquation C' hs' j
  obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
  set a₀' : Fin C.r → ℕ := fun i => (a₀ i).toNat
  have ha₀' : (fun i => ((a₀' i : ℕ) : ℤ)) = a₀ := funext fun i => Int.toNat_of_nonneg ((hs a₀).1 ha₀ i)
  have hxa : monomial C.boundaryEquation a₀' = ((∏ i, C.e i ^ a₀ i : Kˣ) : K) := by rw [monomial_eq_monomialUnit, ha₀']; rfl
  have h1 : monomial C.boundaryEquation a₀' ∈ radicalIn R (π R) := by
    rw [hrad, ← hxa]; exact ⟨monomial_mem C hs _, 1, by simpa using subset_spanIn R {monomial C.boundaryEquation a₀'} rfl⟩
  obtain ⟨-, M, hM⟩ := h1
  have hejM : C'.boundaryEquation j ∈ boundaryMonoid π R' := by rw [← monomial_single C'.boundaryEquation j]; exact monomial_mem_boundaryMonoid C' hs' hπR' _
  have h2 : monomial C.boundaryEquation a₀' ^ M ∈ π R' := by rw [hπ']; exact spanIn_subset_of_le hle _ hM
  obtain ⟨-, N, hN⟩ := hejM.2.2 h2
  have hprod : ∏ i, C.boundaryEquation i ^ (a₀' i * (M * N)) ∈ spanIn R' {C'.boundaryEquation j} := by
    have e : (monomial C.boundaryEquation a₀' ^ M) ^ N = ∏ i, C.boundaryEquation i ^ (a₀' i * (M * N)) := by
      simp only [monomial, ← Finset.prod_pow, ← pow_mul, mul_assoc]
    rw [← e]; exact hN
  have hsing : boundaryStratumIdeal R' C'.boundaryEquation {j} = spanIn R' {C'.boundaryEquation j} := by unfold boundaryStratumIdeal; rw [Set.image_singleton]
  obtain ⟨i, hi⟩ := exists_mem_of_prod_pow_mem (R := R') (by rw [← hsing]; exact (hp' j).1)
    (by rw [← hsing]; exact (hp' j).2) (fun i => hle (boundaryEquation_mem C hs i)) _ hprod
  obtain ⟨c, hc, hic⟩ := mem_spanIn_singleton_iff.1 hi
  have hin : ¬ IsUnitIn R' (C.boundaryEquation i) := by
    intro hu
    apply hjn
    refine ⟨hej, boundaryEquation_ne_zero C' j, ?_⟩
    have e : (C'.boundaryEquation j)⁻¹ = c * (C.boundaryEquation i)⁻¹ := by
      rw [hic, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by rintro rfl; simp at hic; exact boundaryEquation_ne_zero C i hic), one_mul]
    rw [e]; exact R'.mul_mem hc hu.2.2
  have hTn : ∀ b, IsUnitIn R' b → b ∉ spanIn R (C.boundaryEquation '' {i}) := by
    intro b hb hbin
    have hsub : C.boundaryEquation '' {i} ⊆ nonUnitsIn R' := by
      rintro _ ⟨i', hi', rfl⟩; rw [Set.mem_singleton_iff.1 hi']; exact ⟨hle (boundaryEquation_mem C hs i), hin⟩
    exact (hnonU _ hsub (spanIn_subset_of_le hle _ hbin)).2 hb
  have hprime' := spanIn_prime_of_localization hle hloc hspan (hp i).2 hTn
  have hxi : C.boundaryEquation i ∈ spanIn R' (C.boundaryEquation '' {i}) := subset_spanIn R' _ ⟨i, rfl, rfl⟩
  have hsing' : spanIn R' (C.boundaryEquation '' {i}) = spanIn R' {C.boundaryEquation i} := by rw [Set.image_singleton]
  have hce : c * C'.boundaryEquation j ∈ spanIn R' (C.boundaryEquation '' {i}) := by rw [← hic]; exact hxi
  rcases hprime' c hc (C'.boundaryEquation j) hej hce with h | h
  · rw [hsing'] at h
    obtain ⟨d, hd, rfl⟩ := mem_spanIn_singleton_iff.1 h
    exfalso; apply hjn
    have hx0 := boundaryEquation_ne_zero C i
    have e : d * C'.boundaryEquation j = 1 := by
      have : C.boundaryEquation i * (d * C'.boundaryEquation j) = C.boundaryEquation i * 1 := by rw [mul_one]; nth_rewrite 2 [hic]; ring
      exact mul_left_cancel₀ hx0 this
    refine ⟨hej, boundaryEquation_ne_zero C' j, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left e]; exact hd
  · rw [hsing'] at h
    obtain ⟨d, hd, hde⟩ := mem_spanIn_singleton_iff.1 h
    have hx0 := boundaryEquation_ne_zero C i
    have e : c * d = 1 := by
      have : C.boundaryEquation i * (c * d) = C.boundaryEquation i * 1 := by rw [mul_one]; nth_rewrite 2 [hic]; rw [hde]; ring
      exact mul_left_cancel₀ hx0 this
    refine ⟨i, d, ⟨hd, right_ne_zero_of_mul_eq_one e, ?_⟩, hde⟩
    rw [← eq_inv_of_mul_eq_one_left e]; exact hc

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
