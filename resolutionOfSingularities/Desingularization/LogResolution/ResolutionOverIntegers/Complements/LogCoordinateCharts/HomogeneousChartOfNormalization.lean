import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ImagePointHomogeneity
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem imagePoint_mono {A B : Subalgebra Λ L} (h : A ≤ B) : imagePoint ξ ρ A ≤ imagePoint ξ ρ B := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

theorem imagePoint_le_of_le_comap {A : Subalgebra Λ L} {R : Subalgebra Λ M} (h : A ≤ preimageSubalgebra ρ R) : imagePoint ξ ρ A ≤ R := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨_, h'⟩ := mem_comap.1 (h hy)
  exact h'

variable [FaithfulSMul Λ L]

theorem exists_mem_apply_ne_zero_of_one_mem_spanIn (hb : ChartAxioms Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {S : Set L} (hSξ : S ⊆ ξ)
    (hloc : IsLocalSubalgebra ξ) (h1 : (1 : L) ∈ spanIn ξ S) : ∃ s ∈ S, ∃ h : s ∈ ξ, ρ ⟨s, h⟩ ≠ 0 := by
  by_contra hc
  push Not at hc
  have hsub : S ⊆ nonUnitsIn ξ := fun s hs => ⟨hSξ hs, (hker ⟨s, hSξ hs⟩).1 (hc s hs (hSξ hs))⟩
  have hsp : spanIn ξ S ⊆ nonUnitsIn ξ := by
    rw [← hb.nonU_add hloc]
    exact fun x hx => Submodule.span_mono hsub hx
  exact (hsp h1).2 ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
