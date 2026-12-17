import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrictTransformCharts.BlowupFlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.StrictNormalCrossingsSmoothBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.SupportFlatPullback
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReductionProperties
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.IdealBlowupSequence
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.MarkedSequenceOfBlowups
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Desingularization.LogResolution.CharZeroEmbeddedResolution

namespace MarkedIdealWithBoundary

theorem isAdmissible_pullbackAlong_of_smooth (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q]
    (hq : h ≫ T.structMap = q) :
    (T.pullbackAlong Y q h).IsAdmissible := by
  have := hV.charZero
  have := hV.smooth
  have := hV.locallyOfFiniteType
  have hqc : AlgebraicGeometry.QuasiCompact q := inferInstance
  subst hq
  have : AlgebraicGeometry.Smooth (h ≫ T.structMap) := inferInstance
  have : AlgebraicGeometry.Flat h := inferInstance
  refine ⟨hV.charZero, ?_, ?_, hV.one_le_mult, hqc, ?_, ?_⟩
  · show AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.structMap)
    infer_instance
  · exact hV.nonzeroOnComponents.comap_of_flat h
  · show AlgebraicGeometry.Smooth (h ≫ T.structMap)
    infer_instance
  · exact inStrictNormalCrossingPosition_comap T.structMap h T.boundary hV.snc

end MarkedIdealWithBoundary

end Desingularization.LogResolution.CharZeroEmbeddedResolution
