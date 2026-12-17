import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.QuasiCompactness
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.ClosedSubschemeSquare
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.closed_subscheme_pullback_square {X X' : Scheme.{u}} (f : X' ⟶ X) (I : X.IdealSheafData) (I' : X'.IdealSheafData)
    (hI : I' = I.comap f) : ∃ fF : I'.subscheme ⟶ I.subscheme, IsPullback fF I'.subschemeι I.subschemeι f := by
  have hle : I ≤ I'.map f := by
    rw [hI]
    exact Scheme.IdealSheafData.le_map_comap _ _
  refine ⟨Scheme.IdealSheafData.subschemeMap I' I f hle, ?_⟩
  have hpb := isPullback_of_isClosedImmersion I'.subschemeι I.subschemeι
    (Scheme.IdealSheafData.subschemeMap I' I f hle) f (by simp)
    (by rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι, hI])
  exact hpb.flip

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.ClosedSubschemeSquare
