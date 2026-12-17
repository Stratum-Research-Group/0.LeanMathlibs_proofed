import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.IdealSheafPullback
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.BlowupModelSpace
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.Normalization.FiniteNormalization
open AlgebraicGeometry CategoryTheory
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]

def ofSeparatedOverSpec (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K) {O' : Type u} [CommRing O'] (κ : k →+* O') (pz : S ⟶ Spec (CommRingCat.of O')) [IsSeparated pz]
    (hkc : ∀ c : k, M.baseFunction pz (κ c) = algebraMap k K c) : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K :=
  { M with
    sep := by
      rw [show Limits.terminal.from S = pz ≫ Limits.terminal.from _ from Limits.terminal.hom_ext _ _]
      infer_instance
    kinG := fun c => ⟨pz.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom (κ c)), hkc c⟩ }

end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
