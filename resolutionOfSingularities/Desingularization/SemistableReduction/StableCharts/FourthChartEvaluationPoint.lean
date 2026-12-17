import Desingularization.SemistableReduction.StableCharts.BaseParameter
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.SemistableReduction.StableCharts.CenteredPoints
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement
namespace TowerExtensions
namespace UnitBallLifting
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

namespace FourthExtensionEvaluation

abbrev evalPoint (Y : PushedValuation X) : MvPolynomial (Fin X.e) (chartSubring X.C₄) →+* Ω :=
  Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)

theorem isAdmissible_evalPoint : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₄) X.e) (evalPoint Y) := by
  refine HenselianExtensionMap.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₄) _ (fun r => ⟨?_, fun h => ?_⟩) _ (fun i => ?_)
  · have h0 : ‖((r : K) : Ω)‖₊ ≤ 1 := UnitBallMonomials.valuation_le_one X.C₄ ⟨_, coe_chartSubring_mem_localRing r⟩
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

def toFourth (b : chartSubring X.C₃) : chartSubring X.C₄ := ⟨(b : K), X.h₄.le.1.1 (coe_chartSubring_mem_localRing b)⟩

theorem embedding_eq_fourthExtensionMap (b : chartSubring X.C₃) : Y.Q (inclusion le_sup_left (b : K)) = X.T₄ (evalPoint Y) b :=
  Y.Q_eq b _ (by rw [IntermediateField.coe_inclusion])

theorem evalPoint_C_toFourth (b : chartSubring X.C₃) : evalPoint Y (MvPolynomial.C (toFourth b)) = ((b : K) : Ω) := by
  rw [evalPoint, Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]; rfl

end FourthExtensionEvaluation

open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting.FourthExtensionEvaluation in
theorem norm_embedding_sub_lt_one [CompleteSpace Ω] [IsAlgClosed Ω] (b : chartSubring X.C₃) :
    ‖Y.Q (inclusion le_sup_left (b : K)) - ((b : K) : Ω)‖ < 1 := by
  have hf := X.h₄.hf b (toFourth b) rfl
  have hR := (Desingularization.HenselianFunctions.henselian_function_axioms.{u}.2.1 (MvPolynomial (Fin X.e) (chartSubring X.C₄)) Ω (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₄) X.e))
  have := (hR.2.2.2.2.1 _ _ hf (evalPoint Y) isAdmissible_evalPoint).1
  rw [evalPoint_C_toFourth] at this
  rw [embedding_eq_fourthExtensionMap]
  exact this

open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting.FourthExtensionEvaluation in
theorem norm_embedding_eq_of_isMonomial [CompleteSpace Ω] [IsAlgClosed Ω] (b : chartSubring X.C₃) (hb : X.C₃.IsMonomial ((b : K) : Ω)) :
    ‖Y.Q (inclusion le_sup_left (b : K))‖ = ‖((b : K) : Ω)‖ := by
  obtain ⟨y, hy, hT⟩ := X.h₄.unit b (toFourth b) rfl hb
  have hR := (Desingularization.HenselianFunctions.henselian_function_axioms.{u}.2.1 (MvPolynomial (Fin X.e) (chartSubring X.C₄)) Ω (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₄) X.e))
  have h1 := (hR.2.2.2.2.1 _ _ hy (evalPoint Y) isAdmissible_evalPoint).1
  rw [map_one] at h1
  have hy1 : ‖y (evalPoint Y)‖ = 1 := by
    have e1 : y (evalPoint Y) = (y (evalPoint Y) - 1) + 1 := by ring
    have e2 : (1 : Ω) = (1 - y (evalPoint Y)) + y (evalPoint Y) := by ring
    have a1 := IsUltrametricDist.norm_add_le_max (y (evalPoint Y) - 1) (1 : Ω)
    have a2 := IsUltrametricDist.norm_add_le_max (1 - y (evalPoint Y)) (y (evalPoint Y))
    rw [← e1, norm_one] at a1
    rw [← e2, norm_one, norm_sub_rev] at a2
    apply le_antisymm
    · exact a1.trans (max_le h1.le le_rfl)
    · rcases le_max_iff.1 a2 with h | h
      · exact absurd h (not_le.2 h1)
      · exact h
  rw [embedding_eq_fourthExtensionMap, hT (evalPoint Y) isAdmissible_evalPoint, evalPoint_C_toFourth, norm_mul, hy1, mul_one]

end
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
