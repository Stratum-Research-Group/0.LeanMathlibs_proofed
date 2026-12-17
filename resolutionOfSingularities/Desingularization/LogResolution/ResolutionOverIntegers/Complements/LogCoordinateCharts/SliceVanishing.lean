import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientCharts
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SpanInMonotone
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart
universe u

lemma spanIn_subset_of_subset {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {R η : Subalgebra Λ K} (hle : R ≤ η) {T : Set K}
    {M : Submodule η K} (hT : T ⊆ M) : spanIn R T ⊆ M := by
  intro z hz
  have hz' : z ∈ Submodule.span R T := hz
  clear hz
  induction hz' using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact M.zero_mem
  | add x y _ _ hx hy => exact M.add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : K), hle r.2⟩ : η) • x := rfl
    rw [e]
    exact M.smul_mem _ hx

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SpanInMonotone
