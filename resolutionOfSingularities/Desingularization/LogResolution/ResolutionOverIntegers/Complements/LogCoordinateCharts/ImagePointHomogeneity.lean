import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PullbackAlongDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem imagePoint_eq_range {A : Subalgebra Λ L} (hAξ : A ≤ ξ) :
    imagePoint ξ ρ A = (ρ.comp (Subalgebra.inclusion hAξ)).range := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, hAξ a.2⟩, a.2, rfl⟩

theorem imagePoint_fg {A : Subalgebra Λ L} (hAξ : A ≤ ξ) (hA : A.FG) : (imagePoint ξ ρ A).FG := by
  rw [imagePoint_eq_range hAξ, ← Algebra.map_top]
  exact ((Subalgebra.fg_top A).2 hA).map _

theorem apply_mem_imagePoint {A : Subalgebra Λ L} (hAξ : A ≤ ξ) {a : L} (ha : a ∈ A) : ρ ⟨a, hAξ ha⟩ ∈ imagePoint ξ ρ A :=
  ⟨⟨a, hAξ ha⟩, ha, rfl⟩

variable [FaithfulSMul Λ L]

theorem isFractionRing_imagePoint (hb : ChartAxioms Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) (hsurj : Function.Surjective ρ)
    {A : Subalgebra Λ L} (hAξ : A ≤ ξ) (hξA : ξ ∈ spec A) : IsFractionField (imagePoint ξ ρ A) := by
  intro z
  obtain ⟨x, rfl⟩ := hsurj z
  obtain ⟨-, hloc⟩ := hb.spec_iff.1 hξA
  obtain ⟨a, ha, b, hb', hU, hx⟩ := hloc.2 x x.2
  have hρb : ρ ⟨b, hAξ hb'⟩ ≠ 0 := fun h0 => ((hker _).1 h0) hU
  refine ⟨ρ ⟨a, hAξ ha⟩, apply_mem_imagePoint hAξ ha, ρ ⟨b, hAξ hb'⟩, apply_mem_imagePoint hAξ hb', hρb, ?_⟩
  rw [eq_div_iff hρb, ← map_mul]
  congr 1
  ext
  show (x : L) * b = a
  rw [hx, div_mul_cancel₀ _ hU.2.1]

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
