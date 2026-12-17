import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Modifications
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem subset_integralClosureIdeal (hC : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) {R : Subalgebra vk.integer K} {I : Set K} : I ⊆ GlobalPrincipalization.integralClosureIdeal R I :=
  fun _ hx => (hC.span (R := R) (I := I)).2.2.1 (subset_span hx)

theorem mem_integralClosureIdeal_iff_of_isModification (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hC : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) {W W' : ModelSpace vk K} {R} {I : Set K} {f : K}
    (hW : IsSeparatedVariety W) (hM : IsModification W' W) (hL : ∀ R' ∈ W', IsLocalSubalgebra R') (hR : R ∈ W) :
    f ∈ GlobalPrincipalization.integralClosureIdeal R I ↔ ∀ R' ∈ W', Dominates R' R → f ∈ GlobalPrincipalization.integralClosureIdeal R' I := by
  constructor
  · intro hf R' _ d
    exact hC.mono d.1 (subset_integralClosureIdeal hC) hf
  · intro h
    refine (hC.val_dom (isLocalSubalgebra_of_isSeparatedVariety hB hV hW hR)).2 fun O hO dO => ?_
    obtain ⟨R', hR', d'⟩ := hM.2 O hO ⟨R, hR, dO⟩
    exact (hC.val_dom (hL R' hR')).1 (h R' hR' (dominates_of_isModification hW hM hR hR' hO dO d')) O hO d'

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal
