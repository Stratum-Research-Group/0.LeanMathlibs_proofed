import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isSimplicial_of_minNonSimplicialStrata_eq_empty {V : PointSpace k K} {π : IdealSheaf k K} (hfin : (strata V π).Finite)
    (h0 : minNonSimplicialStrata V π = ∅) : ∀ η ∈ strata V π, IsSimplicial V π η := by
  by_contra hne
  push Not at hne
  have hNf : {η | η ∈ strata V π ∧ ¬ IsSimplicial V π η}.Finite := hfin.subset (fun η h => h.1)
  obtain ⟨η, hη⟩ := hNf.exists_maximal (by obtain ⟨η, h1, h2⟩ := hne; exact ⟨η, h1, h2⟩)
  have hmem : η ∈ minNonSimplicialStrata V π := ⟨hη.prop.1, hη.prop.2, fun ρ hρ hle hne' => by
    by_contra hs
    exact hne' (le_antisymm (hη.2 ⟨hρ, hs⟩ hle) hle)⟩
  rw [h0] at hmem
  exact hmem

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction
