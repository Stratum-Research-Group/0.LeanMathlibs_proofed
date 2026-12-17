import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizedBlowupAffineCharts
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizedBlowupSeparated
noncomputable section

namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra

open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupSeparated

universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem normalizedBlowupCharts_of_normalizationFinite {K : Type u} [Field K] [Algebra k K] (hb : SpecLocalizationProperties vk) (hg : GradedSubalgebraProperties vk)
    (hi : IdealSheafProperties vk) (hnf : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) (hni : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationGradingInvariant vk K) :
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K :=
  have hv : VarietyProperties vk := varietyProperties vk hb hg
  { blc_chart := fun hA hS => isAffineChart_normalizedBlowupChart hnf hni hg hA hS
    charts := fun hW hA hS => mem_normalizedBlowup_le_iff_of_isGeneratedOn hb hv hW hA hS
    at_pt := fun hW hJ hR hS => mem_normalizedBlowup_le_iff_of_eq_span hb hv hi hW hJ hR hS
    var := fun hW hJ => isSeparatedVariety_normalizedBlowup hb hv hi hnf hni hg hW hJ
    up := fun hW hJ hR hS hn hd hp => exists_dominated_mem_normalizedBlowup_of_span_singleton hb hv hi hW hJ hR hS hn hd hp
    of_princ := fun hW hJ hR => mem_normalizedBlowup_iff_isPrincipalAt hb hv hi hW hJ hR
    res := fun hW hJ hV => Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupSeparated.normalizedBlowup_of_isOpenSubspace hb hv hnf hni hg hW hJ hV
    congr := fun h => normalizedBlowup_eq_of_forall_mem_eq h }

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
