import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.WitnessFiniteObstruction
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
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

theorem exists_finset_not_exists_isFlowTranslate [IsAlgClosed Ω] (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R) (hz1 : ‖(z : Ω)‖ < 1)
    (hzM : C.IsMonomial (z : Ω)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hA₀ : (A₀ : Set Ω) ⊆ A.Sg) (hDen : C.HasMonomialDenominatorsOver A₀)
    (hα : FlowCoeffsIntegral A C (z : Ω)) (hβ : HasUnitFlowCoeff A C (z : Ω)) :
    ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ = 1 →
      (∀ s ∈ S, ‖c - s‖ = 1) → ¬ ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π' := by
  obtain ⟨f, e, he, hcase⟩ := hβ
  have den : ∀ y : Ω, y ∈ C.R → ∃ b : L, (b : Ω) ∈ A.Sg ∧ C.IsMonomial (b : Ω) ∧ y * b ∈ A₀ := by
    intro y hy
    obtain ⟨b, hbA, hbM, hyb⟩ := hDen.2 y hy
    exact ⟨⟨b, mem_of_mem_ring C (hDen.1 hbA)⟩, hA₀ hbA, hbM, hyb⟩
  rcases hcase with ⟨hfR, hf1⟩ | ⟨i, hfx, hf1⟩
  · obtain ⟨b, hbSg, hbM, hfb⟩ := den f hfR
    let D : BallWitnessData A C z :=
      { hSg := hSg, hα := hα, g := f, gR := ⟨f, hfR⟩, hg := rfl, μ := 1, hμ := ValuationChart.isMonomial_one C,
        hu := fun e => by rw [Subalgebra.coe_one, div_one]; exact hα.1 f hfR e,
        b := b, hbSg := hbSg, hbM := hbM, hnSg := by rw [IntermediateField.coe_mul]; exact hA₀ hfb }
    have hE : ∃ E, 0 < E ∧ ‖(D.normalizedWitnessCoeff E : Ω)‖ = 1 := ⟨e, he, by
      show ‖(z : Ω) ^ e * A.coeff e f / ((1 : C.R) : Ω)‖ = 1
      rw [Subalgebra.coe_one, div_one]; exact hf1⟩
    obtain ⟨S, hS1, hS⟩ := D.exists_finset_not_norm_sub_witnessInRing_lt hzM hz1 hE
    refine ⟨S, hS1, fun π hπ c hc hcS ⟨π', hπ', hmv⟩ => hS π hπ c hc hcS Z π' hmv ?_⟩
    show ‖π' ⟨f, hfR⟩ - π ⟨f, hfR⟩‖ < ‖((1 : C.R) : Ω)‖
    rw [Subalgebra.coe_one, norm_one]
    have h1 := (normValuation_lt_one_iff _).1 (hπ'.1 ⟨f, hfR⟩)
    have h2 := (normValuation_lt_one_iff _).1 (hπ.1 ⟨f, hfR⟩)
    have : π' ⟨f, hfR⟩ - π ⟨f, hfR⟩ = (π' ⟨f, hfR⟩ - f) + -(π ⟨f, hfR⟩ - f) := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 (by rw [norm_neg]; exact h2))
  · have hxR : C.x i ∈ C.R := (C.x_mem i).1
    obtain ⟨b, hbSg, hbM, hfb⟩ := den (C.x i) hxR
    let xR : C.R := ⟨C.x i, hxR⟩
    let D : BallWitnessData A C z :=
      { hSg := hSg, hα := hα, g := f, gR := xR, hg := hfx.symm, μ := xR, hμ := ValuationChart.isMonomial_boundaryCoord C i,
        hu := fun e => hα.2 i f hfx e,
        b := b, hbSg := hbSg, hbM := hbM, hnSg := by rw [IntermediateField.coe_mul, hfx]; exact hA₀ hfb }
    have hE : ∃ E, 0 < E ∧ ‖(D.normalizedWitnessCoeff E : Ω)‖ = 1 := ⟨e, he, hf1⟩
    obtain ⟨S, hS1, hS⟩ := D.exists_finset_not_norm_sub_witnessInRing_lt hzM hz1 hE
    refine ⟨S, hS1, fun π hπ c hc hcS ⟨π', hπ', hmv⟩ => hS π hπ c hc hcS Z π' hmv ?_⟩
    show ‖π' xR - π xR‖ < ‖C.x i‖
    have h1 := (normValuation_lt_iff _ _).1 (hπ'.2 i xR rfl)
    have h2 := (normValuation_lt_iff _ _).1 (hπ.2 i xR rfl)
    have : π' xR - π xR = (π' xR - xR) + -(π xR - xR) := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 (by rw [norm_neg]; exact h2))

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
