import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadicalOfMonomial
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem radicalIn_pullback_radicalIdeal_eq (hI : IdealSheafProperties k) {X V : PointSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π₀)
    (hV : IsNormalVariety V) (hVX : LiesOver V X) {S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : ∃ R ∈ V, Dominates S R) :
    radicalIn S (pullback V (radicalIdeal (pullback X π₀)) S) = radicalIn S (pullback X π₀ S) := by
  obtain ⟨R, hR, hdom⟩ := hd
  have e1 : pullback V (radicalIdeal (pullback X π₀)) S = spanIn S (radicalIn R (pullback X π₀ R)) :=
    hI.pull_at hV hR hS hdom
  have e2 : pullback X π₀ S = spanIn S (pullback X π₀ R) := by
    rw [← hI.pull_pull hX hV hVX hS ⟨R, hR, hdom⟩, hI.pull_at hV hR hS hdom]
  rw [e1, e2]
  exact radicalIn_spanIn_radicalIn_of_le hdom.1 (pullback_apply_subset hX hπ R)

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization
