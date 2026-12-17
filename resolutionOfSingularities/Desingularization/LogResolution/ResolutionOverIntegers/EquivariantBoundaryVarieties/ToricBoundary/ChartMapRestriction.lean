import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentIntegrallyClosed
open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
universe u

theorem append_zero {r : ℕ} (q : Fin r → ℤ) : (Fin.append q (0 : Fin 0 → ℤ) : Fin (r + 0) → ℤ) = q := by
  funext i
  rw [Fin.append_right_nil q 0 rfl]
  rfl

theorem append_zero_mem_of_le {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin r → ℤ)} (hQQ' : Q ≤ Q') :
    ∀ q ∈ Q, (Fin.append q (0 : Fin 0 → ℤ) : Fin (r + 0) → ℤ) ∈ Q' := by
  intro q hq
  rw [append_zero]
  exact hQQ' hq

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {A : Subalgebra k K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : ToroidalChart p A Q e α)

noncomputable def chartMapRestrict : T.S →+* A :=
  T.σ.codRestrict A (fun s => by
    have h : T.σ s ∈ Set.range T.σ := ⟨s, rfl⟩
    rw [T.range] at h; exact h)

theorem coe_chartMapRestrict (s : T.S) : ((chartMapRestrict T s : A) : K) = T.σ s := rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
