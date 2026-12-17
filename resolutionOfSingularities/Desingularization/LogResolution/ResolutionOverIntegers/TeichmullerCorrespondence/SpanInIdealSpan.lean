import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RegularSystemComplement
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
open scoped BigOperators
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton {R : Subalgebra k K} {g f : K} : f ∈ spanIn R {g} ↔ ∃ t : R, f = (t : K) * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, Subalgebra.smul_def t g⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, Subalgebra.smul_def t g⟩

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add _ _ _ _ h1 h2 => exact R.add_mem h1 h2
  | smul a x _ h =>
    rw [Subalgebra.smul_def]
    exact R.mul_mem a.2 h

theorem mem_ideal_span_iff_mem_spanIn {R : Subalgebra k K} (s : Set R) (t : R) :
    t ∈ Ideal.span s ↔ (t : K) ∈ spanIn R (Subtype.val '' s) := by
  have h : Submodule.span R (Subtype.val '' s) =
      Submodule.map (Algebra.linearMap R K) (Ideal.span s) := by
    rw [Ideal.span, Submodule.map_span]
    rfl
  show _ ↔ (t : K) ∈ Submodule.span R _
  rw [h, Submodule.mem_map]
  constructor
  · intro ht
    exact ⟨t, ht, rfl⟩
  · rintro ⟨y, hy, hyt⟩
    have hyt' : y = t := Subtype.ext hyt
    rwa [← hyt']

variable [FaithfulSMul k K]

theorem spanIn_singleton_unit_mul {R : Subalgebra k K} {u g : K} (hu : IsUnitIn R u) : spanIn R {u * g} = spanIn R {g} := by
  let uR : R := ⟨u, hu.1⟩
  have hU : IsUnit uR := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit uR).1 hu
  have e : u * g = uR • g := (Subalgebra.smul_def uR g).symm
  unfold spanIn
  rw [e, Submodule.span_singleton_smul_eq hU]

theorem mem_maximalIdeal_iff_mem_nonUnitsIn {R : Subalgebra k K} [IsLocalRing R] (t : R) : t ∈ maximalIdeal R ↔ (t : K) ∈ nonUnitsIn R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit]
  exact ⟨fun h => ⟨t.2, h⟩, fun h => h.2⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial
