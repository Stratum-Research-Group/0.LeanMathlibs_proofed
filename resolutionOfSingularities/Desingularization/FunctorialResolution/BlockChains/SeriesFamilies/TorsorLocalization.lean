import Desingularization.SemistableReduction.SeriesFamilies.TorsorLocalization
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WallQuotientDefs
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallPointIsTorsorLocalization_of_existsMuPowerGrading (hBase : SubalgebraSpectrumProperties k) (hGrad : GradingProperties k) (hMu : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsMuPowerGrading k) (hWO : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIsInvariantOpen k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallPointIsTorsorLocalization k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ R' hR' f g _ _ hu
  obtain ⟨-, hinv⟩ := hWO A B i μ N M a b Ξ hc hM ha hb hΞ
  obtain ⟨E, hEc, hEi, hRE, -⟩ := hinv R' hR'
  obtain ⟨_, -, hwt⟩ := hMu A B i μ N hc
  obtain ⟨hloc, hnorm, -⟩ := hBase.pt (⟨E, hEc, hRE⟩ : IsPoint R')
  obtain ⟨-, hEle, hfrac⟩ := hBase.spec_iff.mp hRE
  have hv : μ ^ M * i g / i f = μ ^ M * i (g / f) := by rw [map_div₀, mul_div_assoc]
  have hTle : AdjoinComapUnit.adjoinComapUnit i R' (μ ^ M * i g / i f) ≤ R' := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨z, hz, rfl⟩ | rfl | rfl)
    · exact hz
    · exact hu.1
    · exact hu.2.2
  have hNle : Desingularization.LogRegularModels.normalization (AdjoinComapUnit.adjoinComapUnit i R' (μ ^ M * i g / i f)) ≤ R' := by
    refine Algebra.adjoin_le ?_
    intro x hx
    have hx' : IsIntegral (AdjoinComapUnit.adjoinComapUnit i R' (μ ^ M * i g / i f)) x := hx
    apply hnorm
    rw [hBase.normal_val] at hx' ⊢
    exact fun O hO hRO => hx' O hO (hTle.trans hRO)
  have hEN : E ≤ Desingularization.LogRegularModels.normalization (AdjoinComapUnit.adjoinComapUnit i R' (μ ^ M * i g / i f)) := by
    intro x hx
    obtain ⟨s, c, hc', rfl⟩ := hGrad.decomp hEi hx
    refine Subalgebra.sum_mem _ fun l _ => ?_
    obtain ⟨e, he⟩ := hwt _ _ (hc' l).1
    exact Algebra.subset_adjoin (AdjoinComapUnit.isIntegral_adjoinComapUnit_of_hasMuWeight i μ M hM (g / f) R' _ hv hu _ (hEle (hc' l).2) e he)
  rw [hBase.spec_iff]
  refine ⟨hloc, hNle, fun x hx => ?_⟩
  obtain ⟨a', ha', b', hb', hU, rfl⟩ := hfrac x hx
  exact ⟨a', hEN ha', b', hEN hb', hU, rfl⟩

end Desingularization.SemistableReduction.BallFamilies
