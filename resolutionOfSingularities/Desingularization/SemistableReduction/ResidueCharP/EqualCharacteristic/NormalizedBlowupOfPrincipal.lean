import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealProductsAndPowers
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
noncomputable section

namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IteratedNormalizedBlowup

open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupCompEq
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
open scoped Pointwise

universe u

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem normalizedBlowup_eq_self_of_isPrincipalAt (hV : VarietyProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) {V : ModelSpace vk K} {Q : IdealSheaf vk K} (hVv : IsSeparatedVariety V)
    (hQ : IsCoherentIdealSheaf V Q) (hP : ∀ R ∈ V, IsPrincipalAt Q R) : normalizedBlowup V Q = V := by
  obtain ⟨hv, hm, -, -⟩ := hN.var hVv hQ
  refine hV.eq_of_over hv hVv hm.1 fun R hR => ⟨R, ?_, dominates_refl R⟩
  exact (hN.of_princ hVv hQ hR).2 (hP R hR)

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IteratedNormalizedBlowup
