import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ImagePointLocality
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ValuationSubalgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebraImage
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
universe u

section
variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']
  (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L')

def compositeSubalgebra (O : Subalgebra Λ L') : Subalgebra Λ L := (O.comap ρ).map η.val

theorem mem_compositeSubalgebra {O : Subalgebra Λ L'} {z : L} : z ∈ compositeSubalgebra η ρ O ↔ ∃ x : η, ρ x ∈ O ∧ (x : L) = z := by
  simp [compositeSubalgebra, Subalgebra.mem_map, Subalgebra.mem_comap]

theorem isUnitIn_compositeSubalgebra (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {O : Subalgebra Λ L'} {x : η}
    (h : IsUnitIn O (ρ x)) : IsUnitIn (compositeSubalgebra η ρ O) (x : L) := by
  have hxu : IsUnitIn η (x : L) := by
    by_contra hc
    exact h.2.1 ((hker x).2 hc)
  let y : η := ⟨(x : L)⁻¹, hxu.2.2⟩
  have hxy : x * y = 1 := Subtype.ext (by simp [y, mul_inv_cancel₀ hxu.2.1])
  have hρ : ρ x * ρ y = 1 := by rw [← map_mul, hxy, map_one]
  refine ⟨(mem_compositeSubalgebra η ρ).2 ⟨x, h.1, rfl⟩, hxu.2.1, (mem_compositeSubalgebra η ρ).2 ⟨y, ?_, rfl⟩⟩
  rw [eq_inv_of_mul_eq_one_right hρ]
  exact h.2.2

theorem isLocalSubalgebra_compositeSubalgebra (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {O : Subalgebra Λ L'} (hO : IsValuationSubalgebra O) :
    IsLocalSubalgebra (compositeSubalgebra η ρ O) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (mem_compositeSubalgebra η ρ).1 hz
  rcases Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isLocalSubalgebra_of_isValuationSubalgebra hO _ hx with h | h
  · exact Or.inl (isUnitIn_compositeSubalgebra η ρ hker h)
  · right
    have := isUnitIn_compositeSubalgebra η ρ hker (x := 1 - x) (by simpa using h)
    simpa using this

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebraImage
