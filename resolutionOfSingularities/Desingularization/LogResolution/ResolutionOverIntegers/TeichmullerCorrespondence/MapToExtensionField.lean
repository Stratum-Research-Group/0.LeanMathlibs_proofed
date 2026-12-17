import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AffineTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionComapBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

section
variable {Λ K K₁ : Type u} [CommRing Λ] [Field K] [Field K₁] [Algebra Λ K] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁]

theorem mem_mapToExtensionField {A : Subalgebra Λ K} {y : K₁} : y ∈ mapToExtensionField (K' := K₁) A ↔ ∃ x ∈ A, algebraMap K K₁ x = y := by
  show y ∈ A.map (IsScalarTower.toAlgHom Λ K K₁) ↔ _
  rw [Subalgebra.mem_map]; rfl

theorem le_comapBase_iff {A : Subalgebra Λ K} {R₁ : Subalgebra Λ K₁} :
    A ≤ comapBase R₁ ↔ ∀ x ∈ A, algebraMap K K₁ x ∈ R₁ := Iff.rfl

theorem isLocalSubalgebra_comapBase {R₁ : Subalgebra Λ K₁} (h : IsLocalSubalgebra R₁) : IsLocalSubalgebra (comapBase (K := K) R₁) := by
  have hU : ∀ y : K, IsUnitIn R₁ (algebraMap K K₁ y) → IsUnitIn (comapBase (K := K) R₁) y := by
    intro y ⟨h1, h2, h3⟩
    refine ⟨h1, fun h0 => h2 (by simp [h0]), ?_⟩
    show algebraMap K K₁ y⁻¹ ∈ R₁
    rw [map_inv₀]; exact h3
  intro x hx
  rcases h _ hx with h' | h'
  · exact Or.inl (hU x h')
  · right; apply hU; simpa using h'
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem eq_of_spec_eq (hB : ChartAxioms Λ) {A B : Subalgebra Λ K} (h : spec A = spec B) : A = B := by
  ext x; rw [hB.mem_local, hB.mem_local, h]

theorem isStrictNormalCrossingsPrincipal_congr {π π' : IdealSheaf Λ K} {R : Subalgebra Λ K} (h : π R = π' R) (hs : IsStrictNormalCrossingsPrincipal π R) : IsStrictNormalCrossingsPrincipal π' R := by
  unfold IsStrictNormalCrossingsPrincipal IsSncAt at *
  rw [← h]; exact hs
end

section
variable {Λ K K₁ : Type u} [CommRing Λ] [Field K] [Field K₁] [Algebra Λ K] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁] [FaithfulSMul Λ K] [FaithfulSMul Λ K₁]

theorem mem_spec_of_dominates (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) {A R : Subalgebra Λ K}
    {R₁ : Subalgebra Λ K₁} (hAX : spec A ⊆ X) (hR : R ∈ X) (hR₁ : IsLocalSubalgebra R₁) (hd : Dominates (comapBase R₁) R)
    (hA : ∀ x ∈ A, algebraMap K K₁ x ∈ R₁) : R ∈ spec A := by
  obtain ⟨R₀, ⟨hR₀, hd₀⟩, _⟩ := hB.centre (isLocalSubalgebra_comapBase hR₁) (le_comapBase_iff.2 hA)
  rw [hV.dom_eq hX hR (hAX hR₀) (isLocalSubalgebra_comapBase hR₁) hd hd₀]; exact hR₀

theorem pullToExtension_pullback (hI : IdealSheafProperties Λ) {X : PointSpace Λ K} {π : IdealSheaf Λ K} (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π)
    (R₁ : Subalgebra Λ K₁) : pullToExtension X (pullback X π) R₁ = pullToExtension X π R₁ := by
  unfold pullToExtension
  congr 2
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rwa [hI.pull_self hX hπ hR] at hf⟩
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rwa [hI.pull_self hX hπ hR]⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick
