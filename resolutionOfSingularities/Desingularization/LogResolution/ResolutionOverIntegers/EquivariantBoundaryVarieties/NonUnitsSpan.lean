import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularQuotientNeighborhood
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
universe u

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem nonUnitsIn_eq_spanIn_iff {R : Subalgebra k K} [IsLocalRing R] (S : Set R) :
    nonUnitsIn R = spanIn R (Subtype.val '' S) ↔ maximalIdeal R = Ideal.span S := by
  have hsp : spanIn R (Subtype.val '' S) =
      (Submodule.map (Algebra.linearMap R K) (Submodule.span R S) : Set K) := by
    show ((Submodule.span R (Subtype.val '' S) : Submodule R K) : Set K) = _
    rw [← Submodule.span_image]
    rfl
  have key : ∀ a : R, (a : K) ∈ spanIn R (Subtype.val '' S) ↔ a ∈ Ideal.span S := by
    intro a
    rw [hsp, SetLike.mem_coe, Submodule.mem_map]
    constructor
    · rintro ⟨b, hb, e⟩
      rwa [show b = a from Subtype.ext e] at hb
    · intro h
      exact ⟨a, h, rfl⟩
  have hsub : spanIn R (Subtype.val '' S) ⊆ R := by
    intro x hx
    rw [hsp, SetLike.mem_coe, Submodule.mem_map] at hx
    obtain ⟨b, -, rfl⟩ := hx
    exact b.2
  have hnon : ∀ a : R, (a : K) ∈ nonUnitsIn R ↔ a ∈ maximalIdeal R := by
    intro a
    rw [mem_maximalIdeal, mem_nonunits_iff, ← NormalAffineChart.isUnitIn_iff_isUnit]
    exact ⟨fun h => h.2, fun h => ⟨a.2, h⟩⟩
  constructor
  · intro h
    ext a
    rw [← hnon, h, key]
  · intro h
    ext x
    constructor
    · intro hx
      have h1 := (hnon ⟨x, hx.1⟩).1 hx
      rw [h] at h1
      exact (key ⟨x, hx.1⟩).2 h1
    · intro hx
      have hxR := hsub hx
      have h1 := (key ⟨x, hxR⟩).1 hx
      rw [← h] at h1
      exact (hnon ⟨x, hxR⟩).2 h1

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => simpa using B.isU_one R
  | succ n ih =>
    rw [pow_succ]
    exact NormalAffineChart.IsUnitIn.mul ih h

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
