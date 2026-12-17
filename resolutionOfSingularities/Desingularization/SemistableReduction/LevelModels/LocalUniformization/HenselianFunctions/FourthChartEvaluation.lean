import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingExtensionality
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AtlasPoints
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra
namespace BallDynamics
namespace BallPointCompatibility
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

namespace FourthChartEvaluation

abbrev evalPointChartFour (Y : PushedValuationData X) : MvPolynomial (Fin X.e) (chartSubring X.C₄) →+* Ω :=
  evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)

theorem isAdmissiblePoint_evalPointChartFour : IsAdmissiblePoint (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₄) X.e) (evalPointChartFour Y) := by
  refine ExtensionTransfer.isAdmissiblePoint_evalPoint_of_norm_le_one (v := restrictValuation (normValuation Ω) K) (chartSubring X.C₄) _ (fun r => ⟨?_, fun h => ?_⟩) _ (fun i => ?_)
  · have h0 : ‖((r : K) : Ω)‖₊ ≤ 1 := UnitBallMonomials.valuation_le_one X.C₄ ⟨_, coe_chartSubring_mem_ring r⟩
    exact_mod_cast h0
  · have h' : ‖((r : K) : Ω)‖₊ < 1 := h
    exact_mod_cast h'
  · have h1 := nnnorm_baseParam_le_radius (Y := Y) i
    have h2 := X.ν_le.2.2
    have h3 : ‖((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)‖₊ ≤ 1 := by
      rw [nnnorm_mul]
      calc ‖((X.ν₄ : K) : Ω)‖₊ * ‖Y.s' i / Y.u‖₊ ≤ ‖((X.ν₄ : K) : Ω)‖₊ * X.ρ := by
            gcongr; exact h1
        _ = X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ := mul_comm _ _
        _ ≤ 1 := h2
    exact_mod_cast h3

def liftChartThreeToFour (b : chartSubring X.C₃) : chartSubring X.C₄ := ⟨(b : K), X.h₄.le.1.1 (coe_chartSubring_mem_ring b)⟩

theorem embedding_eq_fourthExtension (b : chartSubring X.C₃) : Y.Q (inclusion le_sup_left (b : K)) = X.T₄ (evalPointChartFour Y) b :=
  Y.Q_eq b _ (by rw [IntermediateField.coe_inclusion])

theorem evalPointChartFour_C (b : chartSubring X.C₃) : evalPointChartFour Y (MvPolynomial.C (liftChartThreeToFour b)) = ((b : K) : Ω) := by
  rw [evalPointChartFour, evalPoint, eval₂Hom_C]; rfl

end FourthChartEvaluation

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.FourthChartEvaluation in
theorem norm_embedding_sub_lt_one [CompleteSpace Ω] [IsAlgClosed Ω] (b : chartSubring X.C₃) :
    ‖Y.Q (inclusion le_sup_left (b : K)) - ((b : K) : Ω)‖ < 1 := by
  have hf := X.h₄.hf b (liftChartThreeToFour b) rfl
  have hR := (henselianFunction_properties.{u}.2.1 (MvPolynomial (Fin X.e) (chartSubring X.C₄)) Ω (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₄) X.e))
  have := (hR.2.2.2.2.1 _ _ hf (evalPointChartFour Y) isAdmissiblePoint_evalPointChartFour).1
  rw [evalPointChartFour_C] at this
  rw [embedding_eq_fourthExtension]
  exact this

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.FourthChartEvaluation in
theorem norm_embedding_eq_of_isMonomial [CompleteSpace Ω] [IsAlgClosed Ω] (b : chartSubring X.C₃) (hb : X.C₃.IsMonomial ((b : K) : Ω)) :
    ‖Y.Q (inclusion le_sup_left (b : K))‖ = ‖((b : K) : Ω)‖ := by
  obtain ⟨y, hy, hT⟩ := X.h₄.unit b (liftChartThreeToFour b) rfl hb
  have hR := (henselianFunction_properties.{u}.2.1 (MvPolynomial (Fin X.e) (chartSubring X.C₄)) Ω (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₄) X.e))
  have h1 := (hR.2.2.2.2.1 _ _ hy (evalPointChartFour Y) isAdmissiblePoint_evalPointChartFour).1
  rw [map_one] at h1
  have hy1 : ‖y (evalPointChartFour Y)‖ = 1 := by
    have e1 : y (evalPointChartFour Y) = (y (evalPointChartFour Y) - 1) + 1 := by ring
    have e2 : (1 : Ω) = (1 - y (evalPointChartFour Y)) + y (evalPointChartFour Y) := by ring
    have a1 := IsUltrametricDist.norm_add_le_max (y (evalPointChartFour Y) - 1) (1 : Ω)
    have a2 := IsUltrametricDist.norm_add_le_max (1 - y (evalPointChartFour Y)) (y (evalPointChartFour Y))
    rw [← e1, norm_one] at a1
    rw [← e2, norm_one, norm_sub_rev] at a2
    apply le_antisymm
    · exact a1.trans (max_le h1.le le_rfl)
    · rcases le_max_iff.1 a2 with h | h
      · exact absurd h (not_le.2 h1)
      · exact h
  rw [embedding_eq_fourthExtension, hT (evalPointChartFour Y) isAdmissiblePoint_evalPointChartFour, evalPointChartFour_C, norm_mul, hy1, mul_one]

end
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
