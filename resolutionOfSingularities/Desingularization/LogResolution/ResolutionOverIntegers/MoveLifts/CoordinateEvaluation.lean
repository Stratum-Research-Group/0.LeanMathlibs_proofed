import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ProductFrames
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxiomsOfCharts
import Desingularization.LogResolution.LogChartAlgebra.GradedCharts
import Desingularization.LogResolution.LogChartAlgebra.NormalVarieties
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.LocalPrincipalization.MonomialSubmodules
import Desingularization.LogResolution.LogChartAlgebra.ChartGrading
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LocalizedFrames.LogBlowupWallIdeals
import Desingularization.LogResolution.TorusFamilies.PowerSeriesDeformations
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.PresentationChains.BallPresentationsTorification
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HomogeneousPolynomialFrame
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra MvPolynomial

universe u

variable {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N : ℕ}

noncomputable def evalCoords (ι : Kb →ₐ[k] K) (β : Fin N → K) : MvPolynomial (Fin N) Kb →+* K :=
  eval₂Hom ι.toRingHom β

@[simp] theorem evalCoords_C (ι : Kb →ₐ[k] K) (β : Fin N → K) (a : Kb) : evalCoords ι β (C a) = ι a := by
  simp [evalCoords]

@[simp] theorem evalCoords_X (ι : Kb →ₐ[k] K) (β : Fin N → K) (b : Fin N) : evalCoords ι β (X b) = β b := by
  simp [evalCoords]

noncomputable def evalCoordsSubalgebra (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) : MvPolynomial (Fin N) A →+* K :=
  (evalCoords ι β).comp (MvPolynomial.map A.val.toRingHom)

@[simp] theorem evalCoordsSubalgebra_C (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) (a : A) : evalCoordsSubalgebra ι β A (C a) = ι a := by
  simp [evalCoordsSubalgebra]

@[simp] theorem evalCoordsSubalgebra_X (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) (b : Fin N) :
    evalCoordsSubalgebra ι β A (X b) = β b := by
  simp [evalCoordsSubalgebra]

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HomogeneousPolynomialFrame
