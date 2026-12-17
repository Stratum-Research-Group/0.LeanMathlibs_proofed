import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.HIdealDivision
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueGenerator
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.VerticalToricStructure.VerticalLocalToricProperties
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ComplementOfOpenZeroLocus
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoefficientSpanFiniteness
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.EtaleFlatnessRelation
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.VerticalDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.SpecialFiberDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ValuedFieldFoundations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartMinimalPrimes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FiniteLevelMoves
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOfForm
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.RankOneValuationDomination
import Mathlib
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.DilatationGenerators
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
open Desingularization.SemistableReduction.LevelIdeals.Dilatation
variable {kk : Type u} [Field kk]

theorem hIdealDivMemBelow (g : RankOneBase kk) : HIdealDivMemBelow g := by
  intro A L 𝔰 G Y ξ φ hV x hx R hR hRξ H hH
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hK : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.KrullDomainProperty L.valuation := krullDomainProperty_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hD : IsDiscretelyValued L.valuation := isDiscretelyValued_discreteSubfieldOver L.toDiscreteSubfieldOver
  obtain ⟨A', hA', hξA', -⟩ := hV.op.2 ξ hV.memY
  have hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint ξ := ⟨A', hA', hξA'⟩
  obtain ⟨hxξ, hx0, hxr⟩ := hx
  obtain ⟨n, hn⟩ := (hxr (Submodule.subset_span (Set.mem_singleton _) : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ {L.uniformizerForm})).2
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hn
  refine (mem_iff_forall_isDiscreteValuationRing_mem hB hK hD hpt).2 fun ν hν hdvr => ?_
  have hloc := hB.spec_iff.1 hν
  have hle : ξ ≤ ν := hloc.2.1
  by_cases hv : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ν
  · have hNu : IsVerticalHeightOneLocalization L ξ ν := ⟨hle, hloc.2, hv, hdvr⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hH.2 ν hNu (hRξ.trans hle))
    have ha' : (a : L.FormField) * x = H := by rw [← ha]; rfl
    have hq : H / x = (a : L.FormField) := by
      rw [← ha', mul_div_assoc, div_self hx0, mul_one]
    rw [hq]; exact a.2
  · have hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ν L.uniformizerForm := by
      by_contra hn'; exact hv ⟨uniformizerForm_mem_subalgebra L ν, hn'⟩
    have hbx : L.uniformizerForm ^ n = (b : L.FormField) * x := by rw [← hb]; rfl
    have hxi : x⁻¹ = (b : L.FormField) * (L.uniformizerForm⁻¹) ^ n := by
      have hp0 : L.uniformizerForm ≠ 0 := hu.2.1
      rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hp0), hbx]
      field_simp
    rw [div_eq_mul_inv, hxi]
    exact ν.mul_mem (hle (hRξ hH.1)) (ν.mul_mem (hle b.2) (ν.pow_mem hu.2.2 n))
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
