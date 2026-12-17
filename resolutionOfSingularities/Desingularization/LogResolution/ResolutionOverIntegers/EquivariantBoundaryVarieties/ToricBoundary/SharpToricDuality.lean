import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

def SharpToricDuality : Prop := ∀ {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)), IsToric Q → IsSharp Q → ∀ x : Fin r → ℤ,
  (∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) → (∀ q ∈ Q, q ≠ 0 → 0 < lam q) → 0 ≤ lam x) → x ∈ Q

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
