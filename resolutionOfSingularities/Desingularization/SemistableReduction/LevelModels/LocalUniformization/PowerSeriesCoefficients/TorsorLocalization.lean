import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdjoinComapUnit
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem wallPointIsTorsorLocalization (hBase : SpecLocalizationProperties vk) (hGrad : GradedSubalgebraProperties vk) (hMu : ExistsGradingByPowers vk) (hWO : WallIsOpenInvariant vk) : WallPointIsTorsorLocalization vk := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ R' hR' f g _ _ hu
  obtain ⟨-, hinv⟩ := hWO A B i μ N M a b Ξ hc hM ha hb hΞ
  obtain ⟨E, hEc, hEi, hRE, -⟩ := hinv R' hR'
  obtain ⟨_, -, hwt⟩ := hMu A B i μ N hc
  obtain ⟨hloc, hnorm, -⟩ := hBase.pt (⟨E, hEc, hRE⟩ : IsPoint R')
  obtain ⟨-, hEle, hfrac⟩ := hBase.spec_iff.mp hRE
  have hv : μ ^ M * i g / i f = μ ^ M * i (g / f) := by rw [map_div₀, mul_div_assoc]
  have hTle : AdjoinedComapUnits.adjoinComapUnit i R' (μ ^ M * i g / i f) ≤ R' := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨z, hz, rfl⟩ | rfl | rfl)
    · exact hz
    · exact hu.1
    · exact hu.2.2
  have hNle : GlobalPrincipalization.normalization (AdjoinedComapUnits.adjoinComapUnit i R' (μ ^ M * i g / i f)) ≤ R' := by
    refine Algebra.adjoin_le ?_
    intro x hx
    have hx' : IsIntegral (AdjoinedComapUnits.adjoinComapUnit i R' (μ ^ M * i g / i f)) x := hx
    apply hnorm
    rw [hBase.normal_val] at hx' ⊢
    exact fun O hO hRO => hx' O hO (hTle.trans hRO)
  have hEN : E ≤ GlobalPrincipalization.normalization (AdjoinedComapUnits.adjoinComapUnit i R' (μ ^ M * i g / i f)) := by
    intro x hx
    obtain ⟨s, c, hc', rfl⟩ := hGrad.decomp hEi hx
    refine Subalgebra.sum_mem _ fun l _ => ?_
    obtain ⟨e, he⟩ := hwt _ _ (hc' l).1
    exact Algebra.subset_adjoin (AdjoinedComapUnits.isIntegral_adjoinComapUnit_of_hasWeight i μ M hM (g / f) R' _ hv hu _ (hEle (hc' l).2) e he)
  rw [hBase.spec_iff]
  refine ⟨hloc, hNle, fun x hx => ?_⟩
  obtain ⟨a', ha', b', hb', hU, rfl⟩ := hfrac x hx
  exact ⟨a', hEN ha', b', hEN hb', hU, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
