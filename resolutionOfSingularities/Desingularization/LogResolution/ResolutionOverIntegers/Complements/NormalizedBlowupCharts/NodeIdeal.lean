import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.BlowupChartPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularSpecialFiberFrame
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace NodeIdeal
section
variable {Λ : Type u} [CommRing Λ] {KY : Type u} [Field KY] [Algebra Λ KY]

theorem div_mem_projectiveChart {N : ℕ} (s : Fin (N + 1) → KY) (a i : Fin (N + 1)) : s i / s a ∈ projectiveChart (k := Λ) s a :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem prime_natCast_ne_zero [IsDomain Λ] [CharZero Λ] [FaithfulSMul Λ KY] (p : ℕ) [Fact p.Prime] : (p : KY) ≠ 0 := by
  have h : (p : Λ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← map_natCast (algebraMap Λ KY)]
  exact fun h' => h ((FaithfulSMul.algebraMap_injective Λ KY) (h'.trans (map_zero _).symm))
end
end NodeIdeal

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
