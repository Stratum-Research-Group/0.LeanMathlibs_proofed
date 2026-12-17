import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientQuasiProjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.OpenSubspaceTransport
universe u

namespace OpenSubspaceTransport
variable {Λ : Type u} [CommRing Λ]

theorem spanIn_subset_of_subset {K : Type u} [Field K] [Algebra Λ K] {R : Subalgebra Λ K} {T : Set K} (h : T ⊆ R) :
    spanIn R T ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x h' => exact h h'
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => exact R.mul_mem r.2 hx

theorem pullback_subset (hI : IdealSheafProperties Λ) {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {W : PointSpace Λ K}
    {J : IdealSheaf Λ K} (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J) (R : Subalgebra Λ K) : pullback W J R ⊆ R := by
  apply spanIn_subset_of_subset
  rintro f ⟨R0, hR0, hd, hf⟩
  exact hd.1 ((hI.at_pt (isOpenIn_self hW) hJ hR0).1 hf)

end OpenSubspaceTransport

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
