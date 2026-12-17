import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ScaledCoeffsMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricHenselizationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L)

theorem scaledCoeffsMem_of_mem_adjoin (z : Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (s : Set Ω) (hs : ∀ y ∈ s, ScaledCoeffsMem A z S y ∧ y ∈ L) :
    ∀ y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) s, ScaledCoeffsMem A z S y ∧ y ∈ L := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r => exact ⟨scaledCoeffsMem_algebraMap A z S r, L.algebraMap_mem r⟩
  | add x y _ _ hx hy => exact ⟨scaledCoeffsMem_add A z hx.1 hy.1 hx.2 hy.2, L.add_mem hx.2 hy.2⟩
  | mul x y _ _ hx hy => exact ⟨scaledCoeffsMem_mul A z hx.1 hy.1 hx.2 hy.2, L.mul_mem hx.2 hy.2⟩

theorem scaledCoeffsMem_of_mem_centerSubalgebra (z : Ω) (C' : ValuationChart (normValuation Ω) L) (T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hT : ∀ y ∈ T, ScaledCoeffsMem A z C'.R y ∧ y ∈ L)
    (hTR : T ≤ C'.R) : ∀ y ∈ localizationAtCenterSubalgebra (normValuation Ω) T, ScaledCoeffsMem A z C'.R y := by
  rintro _ ⟨g, hg, h, hh, hw, rfl⟩
  have hh0 : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hw
    exact zero_ne_one hw
  have hhi : h⁻¹ ∈ C'.R := by
    refine (ValuationChart.isMonomial_of_valuation_eq_one C' (hTR hh) hw).inv.mem_ring_of_valuation_eq_one ?_
    rw [map_inv₀, hw, inv_one]
  have h1 := scaledCoeffsMem_inv A z C' (hT h hh).1 (hT h hh).2 hhi hh0
  rw [div_eq_mul_inv]
  exact scaledCoeffsMem_mul A z (hT g hg).1 h1 (hT g hg).2 (L.inv_mem (hT h hh).2)

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
