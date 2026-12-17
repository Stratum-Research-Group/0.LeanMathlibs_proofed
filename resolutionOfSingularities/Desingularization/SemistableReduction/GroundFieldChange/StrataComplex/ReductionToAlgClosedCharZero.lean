import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.SemistableModelOfFormModel
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.LogCoordinateLevels

open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

theorem semistableReduction_of_forall_algClosed_charZero (hL : ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], PropertiesAtAllLevels g) : SemistableChartSpecialFiberReduced.{u} := by
  intro kk _ _ _ g _ K _ _ L S hS hSS y m hy hym _
  obtain ⟨C, -⟩ := hSS
  have h := hL kk g
  have hO := h.openE L.toDiscreteSubfieldOver
  have hΛ := h.inf L.toDiscreteSubfieldOver
  have hp0 : L.subfieldUniformizer ≠ 0 := fun h0 => L.ne (congrArg Subtype.val h0)
  have hun : ∀ c : L.E, L.valuation c < 1 → L.valuation (c / L.subfieldUniformizer) ≤ 1 := by
    intro c hc
    obtain ⟨z, hz, hz1, e⟩ := L.unif c.1 c.2 hc
    have e' : c / L.subfieldUniformizer = ⟨z, hz⟩ := by
      rw [div_eq_iff hp0]
      exact Subtype.ext (by rw [e, mul_comm]; rfl)
    rw [e']
    exact hz1
  exact isReduced_restrictSubalgebra (LogChartAxioms.specLocalizationProperties L.valuation hO hΛ) (LogChartAxioms.krullDomainProperty L.valuation hO hΛ)
    (LogChartAxioms.logChartNearGoodPoint L.valuation hO hΛ) (LogChartAxioms.pointsOfLogChartGood L.valuation hO hΛ)
    (LogChartAxioms.dimensionFormulaPoint L.valuation hO hΛ) (ϖ := L.subfieldUniformizer) hp0 L.lt hun hS C hy hym

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
