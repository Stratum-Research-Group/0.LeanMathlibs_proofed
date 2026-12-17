import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionComapBase
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
universe u

namespace CubeExtension
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem faithfulSMul_extensionField [FaithfulSMul k K] : FaithfulSMul k K' :=
  (faithfulSMul_iff_algebraMap_injective k K').2 (by
    rw [IsScalarTower.algebraMap_eq k K K']
    exact (algebraMap K K').injective.comp (FaithfulSMul.algebraMap_injective k K))

theorem isUnitIn_comapBase {R' : Subalgebra k K'} {x : K} (h : IsUnitIn R' (algebraMap K K' x)) : IsUnitIn (comapBase R') x := by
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
end CubeExtension

theorem toricExtensionDominatesUnique (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) : ToricExtensionDominatesUnique k := by
  intro K _ _ _ j F c₀ _ K' _ _ _ _ μ _ _ R' hR'
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨⟨R'', hR'', _, _, _, _, _, hspec, hdom⟩, _⟩ := hR'
  have hloc : IsLocalSubalgebra R' := (hB.spec_iff.1 hspec).1
  obtain ⟨A, _, hAX, hA⟩ := hR''
  have hle : A ≤ comapBase R' := fun a ha =>
    hdom.1 (le_of_mem_spec hA (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
  obtain ⟨R, ⟨hRA, hd⟩, _⟩ := hB.centre (isLocalSubalgebra_comapBase hloc) hle
  exact ⟨hloc, R, hAX hRA, hd, fun R₁ hR₁ hd₁ => hV.dom_eq F.var hR₁ (hAX hRA) (isLocalSubalgebra_comapBase hloc) hd₁ hd⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
