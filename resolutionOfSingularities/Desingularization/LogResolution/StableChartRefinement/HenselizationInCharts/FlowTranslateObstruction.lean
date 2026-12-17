import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.WitnessApproximation
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

theorem exists_finset_not_isFlowTranslate_of_existsScaledCoeff [IsAlgClosed Ω] (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R) (hz1 : ‖(z : Ω)‖ < 1)
    (hzM : C.IsMonomial (z : Ω)) (A₀ : Subalgebra k Ω) (hA₀ : (A₀ : Set Ω) ⊆ A.Sg) (hDen : C.HasMonomialDenominators A₀)
    (hα : ScaledCoeffsMemCenterRing A C (z : Ω)) (hβ : ExistsScaledCoeffNormOne A C (z : Ω)) :
    ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ π, IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ = 1 →
      (∀ s ∈ S, ‖c - s‖ = 1) → ¬ ∃ π', IsInUnitBall C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π' := by
  obtain ⟨f, e, he, hcase⟩ := hβ
  have den : ∀ y : Ω, y ∈ C.R → ∃ b : L, (b : Ω) ∈ A.Sg ∧ C.IsMonomial (b : Ω) ∧ y * b ∈ A₀ := by
    intro y hy
    obtain ⟨b, hbA, hbM, hyb⟩ := hDen.2 y hy
    exact ⟨⟨b, mem_of_mem_centerRing C (hDen.1 hbA)⟩, hA₀ hbA, hbM, hyb⟩
  rcases hcase with ⟨hfR, hf1⟩ | ⟨i, hfx, hf1⟩
  · obtain ⟨b, hbSg, hbM, hfb⟩ := den f hfR
    let D : NormalizedBetaWitness A C z :=
      { hSg := hSg, hα := hα, g := f, gR := ⟨f, hfR⟩, hg := rfl, μ := 1, hμ := ValuationChart.isMonomial_one C,
        hu := fun e => by rw [Subalgebra.coe_one, div_one]; exact hα.1 f hfR e,
        b := b, hbSg := hbSg, hbM := hbM, hnSg := by rw [IntermediateField.coe_mul]; exact hA₀ hfb }
    have hE : ∃ E, 0 < E ∧ ‖(D.witnessCoeffDivNormalizer E : Ω)‖ = 1 := ⟨e, he, by
      show ‖(z : Ω) ^ e * A.coeff e f / ((1 : C.R) : Ω)‖ = 1
      rw [Subalgebra.coe_one, div_one]; exact hf1⟩
    obtain ⟨S, hS1, hS⟩ := D.exists_finset_normalizer_le_norm_sub_witnessInChart hzM hz1 hE
    refine ⟨S, hS1, fun π hπ c hc hcS ⟨π', hπ', hmv⟩ => hS π hπ c hc hcS Z π' hmv ?_⟩
    show ‖π' ⟨f, hfR⟩ - π ⟨f, hfR⟩‖ < ‖((1 : C.R) : Ω)‖
    rw [Subalgebra.coe_one, norm_one]
    have h1 := norm_sub_lt_one_of_isInUnitBall hπ' ⟨f, hfR⟩
    have h2 := norm_sub_lt_one_of_isInUnitBall hπ ⟨f, hfR⟩
    have : π' ⟨f, hfR⟩ - π ⟨f, hfR⟩ = (π' ⟨f, hfR⟩ - f) + -(π ⟨f, hfR⟩ - f) := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 (by rw [norm_neg]; exact h2))
  · have hxR : C.x i ∈ C.R := (C.x_mem i).1
    obtain ⟨b, hbSg, hbM, hfb⟩ := den (C.x i) hxR
    let xR : C.R := ⟨C.x i, hxR⟩
    let D : NormalizedBetaWitness A C z :=
      { hSg := hSg, hα := hα, g := f, gR := xR, hg := hfx.symm, μ := xR, hμ := ValuationChart.isMonomial_monomialCoords C i,
        hu := fun e => hα.2 i f hfx e,
        b := b, hbSg := hbSg, hbM := hbM, hnSg := by rw [IntermediateField.coe_mul, hfx]; exact hA₀ hfb }
    have hE : ∃ E, 0 < E ∧ ‖(D.witnessCoeffDivNormalizer E : Ω)‖ = 1 := ⟨e, he, hf1⟩
    obtain ⟨S, hS1, hS⟩ := D.exists_finset_normalizer_le_norm_sub_witnessInChart hzM hz1 hE
    refine ⟨S, hS1, fun π hπ c hc hcS ⟨π', hπ', hmv⟩ => hS π hπ c hc hcS Z π' hmv ?_⟩
    show ‖π' xR - π xR‖ < ‖C.x i‖
    have h1 := hπ'.2 i xR rfl
    have h2 := hπ.2 i xR rfl
    have : π' xR - π xR = (π' xR - xR) + -(π xR - xR) := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 (by rw [norm_neg]; exact h2))

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
