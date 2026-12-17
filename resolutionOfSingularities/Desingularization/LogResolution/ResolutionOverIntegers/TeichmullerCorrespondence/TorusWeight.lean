import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {jj r : ℕ}

theorem extendWeight_rank_zero (l : Fin jj → ℤ) : (extendWeight jj 0 l : Fin jj → ℤ) = l := by
  funext i
  simp [extendWeight]

theorem init_extendWeight (l : Fin jj → ℤ) : Fin.init (extendWeight jj (r + 1) l) = extendWeight jj r l := by
  funext i
  simp [Fin.init, extendWeight]

theorem extendWeight_apply_last (l : Fin jj → ℤ) : extendWeight jj (r + 1) l (Fin.last (jj + r)) = 0 := by
  simp [extendWeight]

theorem init_torusWeight_last : Fin.init (torusWeight jj (r + 1) (Fin.last r)) = 0 := by
  funext i
  simp only [Fin.init, torusWeight, Fin.val_castSucc, Fin.val_last, Pi.zero_apply]
  have : (i : ℕ) < jj + r := i.isLt
  split_ifs with h <;> omega

theorem torusWeight_last_apply_last : torusWeight jj (r + 1) (Fin.last r) (Fin.last (jj + r)) = 1 := by
  simp [torusWeight]

theorem init_torusWeight_castSucc (i : Fin r) : Fin.init (torusWeight jj (r + 1) i.castSucc) = torusWeight jj r i := by
  funext l
  simp [Fin.init, torusWeight]

theorem torusWeight_castSucc_apply_last (i : Fin r) : torusWeight jj (r + 1) i.castSucc (Fin.last (jj + r)) = 0 := by
  simp only [torusWeight, Fin.val_last, Fin.val_castSucc]
  have : (i : ℕ) < r := i.isLt
  split_ifs with h <;> omega

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
