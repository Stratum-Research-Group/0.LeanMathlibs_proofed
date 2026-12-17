import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SchemeModels.ResolutionOfFunctionFieldModel
import Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.BaseFieldToSections
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.SchemeModels.DominationPredicates
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.StatementDefinitionsSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

theorem resolutionOfSeparatedFiniteTypeSchemes_of_modelProperties (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.SemistableReduction.SchemeModels.InitialFrameTrivialChainProperty k n)
    (hRO : Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen k) (hRI : Desingularization.SemistableReduction.SchemeModels.StalkRegularIntegrallyClosedIff k) (hBM : Desingularization.SemistableReduction.SchemeModels.ExistsBlowupModelIsoOffCenter k) (hNM : Desingularization.SemistableReduction.SchemeModels.ExistsNormalizationModelIsoOverNormalLocus k)
    (hNE : Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup k) (hVM : Desingularization.SemistableReduction.SchemeModels.IsVarietySpaceOfIntegrallyClosed k) (hIM : Desingularization.SemistableReduction.SchemeModels.IdealOfIdealSheafCoherent k) (hSI : Desingularization.SemistableReduction.SchemeModels.IdealSheafOfCoherentIdeal k) (hPS : Desingularization.SemistableReduction.SchemeModels.ExistsIdealSheafOfPullback k)
    (hMF : Desingularization.SemistableReduction.SchemeModels.ExistsInitialFrameOfModel k) (hS6 : Desingularization.SemistableReduction.SchemeModels.RegularModelOfInitialFrame k) (hRN : Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular k) (hCC : Desingularization.SemistableReduction.SchemeModels.CompatibilityClosedUnderComp k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k)
    (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hIO : Desingularization.SemistableReduction.SchemeModels.NotMemSupportOfOneMemIdeal k) : Desingularization.ResolutionOfSeparatedFiniteTypeSchemes k n := by
  intro X f hX hsep hlft hqc hdim
  let _ : Algebra k X.functionField :=
    (Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.baseFieldToFunctionField f).toAlgebra
  let M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X k X.functionField :=
    { s := f, ft := hlft, qc := hqc, sep := hsep, φ := RingHom.id _,
      bij := Function.bijective_id, kcomp := fun _ => rfl }
  exact exists_resolution_of_functionFieldModel k n hE hRO hRI hBM hNM hNE hVM hIM hSI hPS hMF hS6 hRN hCC hPL
    hDU hIO X X.functionField M
    (Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.trdeg_functionField_le_of_topologicalKrullDim_le f n hdim)

end Desingularization.SemistableReduction.SchemeModels
