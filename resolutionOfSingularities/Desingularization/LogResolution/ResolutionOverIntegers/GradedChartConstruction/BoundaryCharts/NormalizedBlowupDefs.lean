import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallPointCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators NNReal

universe u

variable (k : Type u) [CommRing k]

def NormalizedBlowupChartLocalization : Prop := ∀ (L : Type u) [Field L] [Algebra k L] (baseAlgebra T R1 : Subalgebra k L) {r : ℕ} (f : Fin (r + 1) → L)
  (J : Set L) (j : L), baseAlgebra ≤ T → (T : Set L) ⊆ fractionsWithDenominatorIn (baseAlgebra : Set L) {x | IsUnitIn T x} → IsLocalSubalgebra R1 → Dominates R1 T →
  (∀ i, f i ∈ baseAlgebra) → f 0 ≠ 0 → J = spanIn T (Set.range f) → j ∈ J → j ≠ 0 → (∀ i, f i / f 0 ∈ R1) →
  R1 ∈ spec (normalization (Algebra.adjoin k ((T : Set L) ∪ (fun x => x / j) '' J))) →
  Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart baseAlgebra f ≤ R1 ∧ ∀ h ∈ R1, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart baseAlgebra f, ∃ w ∈ Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart baseAlgebra f, IsUnitIn R1 w ∧ h = b / w

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts
