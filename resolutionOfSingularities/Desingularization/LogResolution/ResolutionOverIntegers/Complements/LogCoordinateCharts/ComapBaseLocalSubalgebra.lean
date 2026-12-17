import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LocalizedSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem isUnitIn_comapBase {R' : Subalgebra k K'} {x : K} (h : IsUnitIn R' (algebraMap K K' x)) : IsUnitIn (comapBase (K := K) R') x := by
  refine ⟨h.1, fun h0 => h.2.1 (by simp [h0]), ?_⟩
  show algebraMap K K' x⁻¹ ∈ R'
  rw [map_inv₀]
  exact h.2.2

theorem isLocalSubalgebra_comapBase {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (comapBase (K := K) R') := by
  intro x hx
  rcases h _ hx with h1 | h1
  · exact Or.inl (isUnitIn_comapBase h1)
  · right
    apply isUnitIn_comapBase
    simpa using h1
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem idealSheaf_apply_subset (hV : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ (R : Set K) := by
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨S, _, hSA, _, hS⟩ := hJ A hA hAW
  rw [hS R hRA]
  exact spanIn_subset (fun x hx => le_of_mem_spec hRA (hSA hx))

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
