import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StrataComplexMembership
import Desingularization.SemistableReduction.LevelModels.RationalCones.ConeComplexIndexing

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.KnudsenMumfordWaterman Desingularization.SemistableReduction.LevelSubrings
universe u

section

def evalOnStratum {h : ℕ} {K : Fin h → Type u} {n : Fin h → ℕ} {r : (i : Fin h) → Fin (n i) → ℕ}
    (ev : (i : Fin h) → (j : Fin (n i)) → K i → ((Fin (r i j) → ℤ) →+ ℤ)) (i : Fin h) :
    (b : Σ i, Fin (n i)) → K i → ((Fin (sigmaHeight r b) → ℤ) →+ ℤ)
  | ⟨i', j⟩ => if hh : i' = i then (by subst hh; exact ev i' j) else fun _ => 0

theorem eval_mk {h : ℕ} {K : Fin h → Type u} {n : Fin h → ℕ} {r : (i : Fin h) → Fin (n i) → ℕ}
    (ev : (i : Fin h) → (j : Fin (n i)) → K i → ((Fin (r i j) → ℤ) →+ ℤ)) (i : Fin h) (j : Fin (n i)) :
    evalOnStratum ev i ⟨i, j⟩ = ev i j := by
  unfold evalOnStratum
  exact dif_pos rfl

end

end Desingularization.SemistableReduction.LevelIdeals
