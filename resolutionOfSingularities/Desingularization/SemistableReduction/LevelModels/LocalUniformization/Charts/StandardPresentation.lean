import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartStandardPresentationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonogenicPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.LocalUniformizationReductions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.StandardEtaleForm.ChartStandardForm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.StandardEtaleForm.MinimalStandardForm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.WeightedGaussValuation.IntegrallyClosedCoordSubalgebras
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.WeightedGaussValuation.ChartCoordIndependence
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.SimpleRoots
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem exists_monic_irreducible_factor {σ : Type} (φ : (MvPolynomial σ k)[X] →+* Ω)
    {G : (MvPolynomial σ k)[X]} (hG : G.Monic) (h0 : φ G = 0) :
    ∃ g : (MvPolynomial σ k)[X], g.Monic ∧ Irreducible g ∧ g ∣ G ∧ φ g = 0 := by
  classical
  have hG0 : G ≠ 0 := hG.ne_zero
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hG0
  have hprod : φ (UniqueFactorizationMonoid.factors G).prod = 0 := by
    have h1 : φ ((UniqueFactorizationMonoid.factors G).prod * (u : (MvPolynomial σ k)[X])) = 0 := by
      rw [hu]; exact h0
    rw [map_mul] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h (u.isUnit.map φ).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
  obtain ⟨p, hp, hp0⟩ := hprod
  have hirr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp
  have hdvd : p ∣ G := UniqueFactorizationMonoid.dvd_of_mem_factors hp
  obtain ⟨q, hq⟩ := hdvd
  have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hq]; exact hG
  have hunit : IsUnit p.leadingCoeff := ⟨⟨_, _, hlc, by rw [mul_comm]; exact hlc⟩, rfl⟩
  obtain ⟨v, hv⟩ := hunit
  refine ⟨C (↑v⁻¹ : MvPolynomial σ k) * p, ?_, ?_, ?_, ?_⟩
  · apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [← hv]; simp
  · have : Associated p (C (↑v⁻¹ : MvPolynomial σ k) * p) :=
      ⟨(Units.map (C : MvPolynomial σ k →+* (MvPolynomial σ k)[X]).toMonoidHom v⁻¹), by
        simp [mul_comm]⟩
    exact this.irreducible hirr
  · refine ⟨C (↑v : MvPolynomial σ k) * q, ?_⟩
    rw [hq]
    calc p * q = C ((↑v⁻¹ : MvPolynomial σ k) * ↑v) * p * q := by simp
      _ = C (↑v⁻¹ : MvPolynomial σ k) * p * (C (↑v : MvPolynomial σ k) * q) := by
        rw [C_mul]; ring
  · rw [map_mul, hp0, mul_zero]

theorem coordSubalgebra_eq_baseAlgebra {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω} (C : ValuationChart w K) : Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ChartDescent.coordSubalgebra C = C.baseAlgebra := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ChartDescent.coordSubalgebra ValuationChart.baseAlgebra
  congr 1
  ext f
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_range, ValuationChart.coord, Sum.exists,
    Sum.elim_inl, Sum.elim_inr, or_assoc]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.SimpleRoots

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.SimpleRoots

theorem chartHasStandardPresentation_of_existsMonogenicPresentation {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [IsAlgClosed Ω] (hw : HenselianValuations.IsAdmissibleBase k Ω w) (hP : ExistsMonogenicPresentation k Ω w) :
    ChartHasStandardPresentation k Ω w := by
  have hI : Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation.AlgebraicIndependentChartCoord k Ω w := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation.algebraicIndependentChartCoord_of_allChartsHaveStandardForm (Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter.allChartsHaveStandardForm k Ω w)
  intro K C
  obtain ⟨θ, G, ⟨hGm, hGc, hG0, hG1, hR⟩, hker⟩ := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter.hasMinimalStandardFormOfNormal k Ω w K C
    (Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation.allCoordSubalgebrasIntegrallyClosed_of_algebraicIndependent hI K C) (Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter.allChartsHaveStandardForm k Ω w K C)
  rw [coordSubalgebra_eq_baseAlgebra] at hGc hR hker
  refine ⟨hI K C, θ, G, hGm, hGc, hker, hG0, hG1, SetLike.coe_injective ?_⟩
  rw [hR]; rfl

theorem standardEtaleForm_of_existsMonogenicPresentation {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [IsAlgClosed Ω] (hw : HenselianValuations.IsAdmissibleBase k Ω w) (hP : ExistsMonogenicPresentation k Ω w) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.StandardEtaleForm k Ω w := by
  intro K C
  obtain ⟨hind, θ, G, hGm, hGc, hker, hG0, hG1, hR⟩ := chartHasStandardPresentation_of_existsMonogenicPresentation hw hP K C
  exact ⟨hind, θ, G, hGm, hGc, hG0, hG1, hker, by rw [hR]; rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
