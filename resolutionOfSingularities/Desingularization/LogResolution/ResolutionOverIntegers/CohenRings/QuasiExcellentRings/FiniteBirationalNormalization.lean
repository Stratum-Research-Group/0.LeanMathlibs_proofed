import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.NormalIntegralModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.FiniteGenericIsoBirational
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjIsProper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteNormalization

open Desingularization.LogResolution.ExistenceOfResolution

theorem ker_le_ker_of_lift_genericPoint {X Y P : Scheme.{u}} [IsIntegral X] (k : Y ⟶ P) (Φ : X ⟶ P) [QuasiCompact Φ]
    (g : Spec X.functionField ⟶ Y) (h : g ≫ k = X.fromSpecStalk (genericPoint X) ≫ Φ) :
    k.ker ≤ Φ.ker := by
  haveI : IsDominant (X.fromSpecStalk (genericPoint X)) := ⟨by
    rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    have hx : genericPoint X ∈ Set.range (X.fromSpecStalk (genericPoint X)) :=
      ⟨closedPoint _, Scheme.fromSpecStalk_closedPoint⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hx)
      (by rw [(genericPoint_spec X).def]; exact Set.mem_univ x)⟩
  haveI := IsSchemeTheoreticallyDominant.of_isDominant (X.fromSpecStalk (genericPoint X))
  calc k.ker ≤ (g ≫ k).ker := g.le_ker_comp k
    _ = (X.fromSpecStalk (genericPoint X) ≫ Φ).ker := by rw [h]
    _ = Φ.ker := by
      rw [Scheme.Hom.ker_comp, Scheme.Hom.ker_eq_bot, Scheme.IdealSheafData.map_bot]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteNormalization
