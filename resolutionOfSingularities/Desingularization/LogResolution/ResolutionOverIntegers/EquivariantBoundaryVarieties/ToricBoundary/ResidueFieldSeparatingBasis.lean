import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AugmentationIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

@[instance_reducible] noncomputable def residueFieldAlgebra (R : Subalgebra k K) [IsLocalRing R] (p : ℕ) (hpR : (p : K) ∈ nonUnitsIn R) :
    Algebra (k ⧸ Ideal.span {(p : k)}) (IsLocalRing.ResidueField R) :=
  (Ideal.Quotient.lift (Ideal.span {(p : k)}) ((IsLocalRing.residue R).comp (algebraMap k R)) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [RingHom.comp_apply, map_mul, map_mul, map_natCast]
    have : (IsLocalRing.residue R) (p : R) = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have : IsUnitIn R ((p : R) : K) := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit (p : R)).2 hu
      exact hpR.2 (by simpa using this)
    rw [this, mul_zero])).toAlgebra

theorem residueFieldAlgebra_algebraMap_mk (R : Subalgebra k K) [IsLocalRing R] (p : ℕ) (hpR : (p : K) ∈ nonUnitsIn R) (a : k) :
    @algebraMap _ _ _ _ (residueFieldAlgebra R p hpR) (Ideal.Quotient.mk _ a) = IsLocalRing.residue R (algebraMap k R a) := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
