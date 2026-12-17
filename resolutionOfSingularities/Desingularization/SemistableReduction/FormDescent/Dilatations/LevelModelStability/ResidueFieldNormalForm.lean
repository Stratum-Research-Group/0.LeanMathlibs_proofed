import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FunctionFieldResidueMap
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueFieldLift
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NormalizedBlowupFunctionField
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ResidueQuotientFieldForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormExistence
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

noncomputable def residueFieldForm {K K' : Type u} [Field K] [Algebra g.Eb K] [Field K'] [Algebra g.Eb K'] {ξ : Subalgebra g.vE.integer K}
    {ρ : ξ →ₐ[g.vE.integer] K'} (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ) (L : FunctionFieldForm g K) {ResField : Type u} [Field ResField] [Algebra L.E ResField]
    {ρs : L.restrictSubalgebra ξ →ₐ[L.valuation.integer] ResField} (hρs : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap (L.restrictSubalgebra ξ) ρs) (LT : FunctionFieldForm g K') (hE : LT.E = L.E)
    (hr : ∀ z : K', z ∈ Set.range LT.incl ↔ ∃ y : L.restrictSubalgebra ξ, ρ (L.restrictSubalgebraHom ξ y) = z) : FunctionFieldForm g K' :=
  { L.toDiscreteSubfieldOver with FormField := ResField, incl := residueFieldLift hρ L hρs, compat := residueFieldLift_algebraMap hρ L hρs, fg := (residueFieldLift_isForm_of_range_eq hρ L hρs LT hE hr).1, ld := (residueFieldLift_isForm_of_range_eq hρ L hρs LT hE hr).2.1, gen := (residueFieldLift_isForm_of_range_eq hρ L hρs LT hE hr).2.2 }

theorem residueFieldNormalForm_of_levelPropertiesOfDiscrete (h : LevelPropertiesOfDiscrete g) : EventuallyResidueFieldNormalizationFinite g := by
  intro A ξ hξ _ hπ
  obtain ⟨K', _, _, ρ, hρ, -⟩ := existsFunctionFieldResidueMap g A ξ hξ hπ
  obtain ⟨L₀, hL₀⟩ := eventually_exists_residueFieldForm g fieldFormOfResidueQuotient (nonempty_functionFieldForm fieldFormExists (isFunctionField_of_equivariantVariety A.F)) A.F.var hξ hρ
  refine ⟨L₀, fun L hL Rd => ?_⟩
  obtain ⟨LT, hE, hr⟩ := hL₀ L hL
  exact ⟨h.nf K' (residueFieldForm hρ L Rd.res LT hE hr), h.nft K' (residueFieldForm hρ L Rd.res LT hE hr)⟩

end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
