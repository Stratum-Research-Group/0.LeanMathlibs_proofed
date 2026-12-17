import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PowerSeriesCoeffBound
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

variable {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)

theorem exists_eq_mul_unit_mul_laurentMonomial_of_isMonomial {d : Ω} (hd : C.IsMonomial d) :
    ∃ (γ : k) (u : Ω) (a : Fin C.r → ℤ), γ ≠ 0 ∧ u ∈ C.R ∧ u⁻¹ ∈ C.R ∧ ‖u‖ = 1 ∧
      d = algebraMap k Ω γ * u * laurentMonomial C.x a := by
  obtain ⟨γ, hγ, u, hu, hw, a, rfl⟩ := hd
  refine ⟨γ, u, a, hγ, hu, ?_, ?_, rfl⟩
  · refine (ValuationChart.isMonomial_of_valuation_eq_one C hu hw).inv.mem_ring_of_valuation_eq_one ?_
    rw [map_inv₀, hw, inv_one]
  · have h1 : ‖u‖₊ = 1 := hw
    rw [← coe_nnnorm, h1, NNReal.coe_one]

theorem laurentMonomial_add (a b : Fin C.r → ℤ) : laurentMonomial C.x (a + b) = laurentMonomial C.x a * laurentMonomial C.x b := by
  unfold laurentMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Pi.add_apply, zpow_add₀ (C.valIndep.1 i)]

theorem laurentMonomial_ne_zero (a : Fin C.r → ℤ) : laurentMonomial C.x a ≠ 0 := by
  unfold laurentMonomial
  exact Finset.prod_ne_zero_iff.2 (fun i _ => zpow_ne_zero _ (C.valIndep.1 i))

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
