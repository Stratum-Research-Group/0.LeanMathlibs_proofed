import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.LocalModelGluing
import Desingularization.HironakaResolution.Schemes.IdealSheafData
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

theorem idealSheafComapAffineEqMap : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IdealSheafComapAffineEqMap.{u} := by
  intro X Y f I U U' e
  exact Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f U U' e

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
