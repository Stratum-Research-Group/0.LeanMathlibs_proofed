import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.TorusVarietyWithBoundary
import Mathlib

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations IsLocalRing MvPolynomial
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_coe_iff (R : Subalgebra k K) (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact IsUnit.of_mul_eq_one (b := (⟨_, hi⟩ : R)) (Subtype.ext (by simp [h0]))
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Rˣ) : R).2

theorem isUnitIn_coe_iff_residue_ne_zero (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    IsUnitIn R (x : K) ↔ residue R x ≠ 0 := by
  rw [isUnitIn_coe_iff, Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem coe_mem_nonUnitsIn_iff (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    (x : K) ∈ nonUnitsIn R ↔ x ∈ maximalIdeal R := by
  simp only [nonUnitsIn, Set.mem_ofPred_eq, isUnitIn_coe_iff, SetLike.coe_mem, true_and, mem_maximalIdeal,
    mem_nonunits_iff]

theorem coe_mem_nonUnitsIn_iff_residue_eq_zero (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    (x : K) ∈ nonUnitsIn R ↔ residue R x = 0 := by
  rw [coe_mem_nonUnitsIn_iff, residue_eq_zero_iff]

theorem nonUnitsIn_eq_image_maximalIdeal (R : Subalgebra k K) [IsLocalRing R] :
    nonUnitsIn R = ((↑) : R → K) '' (maximalIdeal R : Set R) := by
  ext f; constructor
  · rintro ⟨hf, h⟩; exact ⟨⟨f, hf⟩, (coe_mem_nonUnitsIn_iff R ⟨f, hf⟩).1 ⟨hf, h⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact (coe_mem_nonUnitsIn_iff R x).2 hx

theorem spanIn_image_eq_image_span (R : Subalgebra k K) (T : Set R) :
    spanIn R (((↑) : R → K) '' T) = ((↑) : R → K) '' (Ideal.span T : Set R) := by
  unfold spanIn
  have h : (((↑) : R → K)) = (Algebra.linearMap R K : R → K) := rfl
  rw [h, Submodule.span_image, Submodule.map_coe]

theorem mem_spanIn_singleton (R : Subalgebra k K) (a x : K) :
    x ∈ spanIn R {a} ↔ ∃ r ∈ R, x = r * a := by
  unfold spanIn; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) [IsLocalRing R]

noncomputable def residueAlgHom : R →ₐ[k] ResidueField R := IsScalarTower.toAlgHom k R (ResidueField R)

theorem residueAlgHom_apply (x : R) : residueAlgHom R x = residue R x := by
  simp [residueAlgHom, ResidueField.algebraMap_eq]

theorem adjoin_residue_generators_eq_top (T : Finset K) (hTA : Algebra.adjoin k (T : Set K) ≤ R)
    (hloc : ∀ x ∈ R, ∃ a ∈ Algebra.adjoin k (T : Set K), ∃ b ∈ Algebra.adjoin k (T : Set K), IsUnitIn R b ∧ x = a / b) :
    IntermediateField.adjoin k (Set.range fun t : {x // x ∈ T} =>
      residue R ⟨t.1, hTA (Algebra.subset_adjoin t.2)⟩) = ⊤ := by
  set L := IntermediateField.adjoin k (Set.range fun t : {x // x ∈ T} =>
      residue R ⟨t.1, hTA (Algebra.subset_adjoin t.2)⟩)
  have hA : ∀ y (hy : y ∈ Algebra.adjoin k (T : Set K)), residue R ⟨y, hTA hy⟩ ∈ L := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨⟨x, hx⟩, rfl⟩
    | algebraMap c =>
      have : (⟨algebraMap k K c, hTA (Subalgebra.algebraMap_mem _ c)⟩ : R) = algebraMap k R c := rfl
      rw [this, ← residueAlgHom_apply, AlgHom.commutes]
      exact L.algebraMap_mem c
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hTA (add_mem hx hy)⟩ : R) = ⟨x, hTA hx⟩ + ⟨y, hTA hy⟩ := rfl
      rw [this, map_add]; exact L.add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, hTA (mul_mem hx hy)⟩ : R) = ⟨x, hTA hx⟩ * ⟨y, hTA hy⟩ := rfl
      rw [this, map_mul]; exact L.mul_mem ihx ihy
  rw [eq_top_iff]
  intro x _
  obtain ⟨g, rfl⟩ := residue_surjective x
  obtain ⟨a, ha, b, hb, hbu, hg⟩ := hloc g g.2
  have hb0 : residue R ⟨b, hTA hb⟩ ≠ 0 := (isUnitIn_coe_iff_residue_ne_zero R ⟨b, hTA hb⟩).1 hbu
  have hgb : g * ⟨b, hTA hb⟩ = ⟨a, hTA ha⟩ := by
    apply Subtype.ext
    change (g : K) * b = a
    rw [hg, div_mul_cancel₀ _ hbu.2.1]
  have : residue R g = residue R ⟨a, hTA ha⟩ / residue R ⟨b, hTA hb⟩ := by
    rw [← hgb, map_mul, mul_div_cancel_right₀ _ hb0]
  rw [this]
  exact L.div_mem (hA a ha) (hA b hb)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord
