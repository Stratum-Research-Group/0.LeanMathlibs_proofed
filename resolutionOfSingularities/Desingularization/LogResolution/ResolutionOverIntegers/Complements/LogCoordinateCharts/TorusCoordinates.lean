import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SpanInNonUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra

theorem snoc_single_castSucc {j : ℕ} (i : Fin j) :
    (Fin.snoc (α := fun _ => ℤ) (Pi.single i (1 : ℤ)) (0 : ℤ) : Fin (j + 1) → ℤ) = Pi.single i.castSucc 1 := by
  funext m
  refine Fin.lastCases ?_ (fun m => ?_) m
  · simp [Fin.castSucc_ne_last]
  · simp only [Fin.snoc_castSucc, Pi.single_apply, Fin.castSucc_inj]

theorem snoc_zero_one {j : ℕ} :
    (Fin.snoc (α := fun _ => ℤ) (0 : Fin j → ℤ) (1 : ℤ) : Fin (j + 1) → ℤ) = Pi.single (Fin.last j) 1 := by
  funext m
  refine Fin.lastCases ?_ (fun m => ?_) m
  · simp
  · simp [Fin.castSucc_ne_last]

theorem snoc_zero_zero {j : ℕ} :
    (Fin.snoc (α := fun _ => ℤ) (0 : Fin j → ℤ) (0 : ℤ) : Fin (j + 1) → ℤ) = 0 := by
  funext m
  refine Fin.lastCases ?_ (fun m => ?_) m
  · simp
  · simp

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
