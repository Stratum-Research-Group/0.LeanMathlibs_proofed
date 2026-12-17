import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AdjoinRangeOfUnit
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem wallPointIsTorsorLocalization (hBase : SubalgebraSpecProperties k) (hGrad : GradedSubalgebraProperties k) (hMu : WeightGradingExists k) (hWO : WallIsOpenInvariant k) : WallPointIsTorsorLocalization k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ R' hR' f g _ _ hu
  obtain ⟨-, hinv⟩ := hWO A B i μ N M a b Ξ hc hM ha hb hΞ
  obtain ⟨E, hEc, hEi, hRE, -⟩ := hinv R' hR'
  obtain ⟨_, -, hwt⟩ := hMu A B i μ N hc
  obtain ⟨hloc, hnorm, -⟩ := hBase.pt (⟨E, hEc, hRE⟩ : IsPoint R')
  obtain ⟨-, hEle, hfrac⟩ := hBase.spec_iff.mp hRE
  have hv : μ ^ M * i g / i f = μ ^ M * i (g / f) := by
    rw [map_div₀, mul_div_assoc]
  have hTle : AdjoinUnit.adjoinRangeUnit i R' (μ ^ M * i g / i f) ≤ R' := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨z, hz, rfl⟩ | rfl | rfl)
    · exact hz
    · exact hu.1
    · exact hu.2.2
  have hNle : GlobalPresentations.normalization (AdjoinUnit.adjoinRangeUnit i R' (μ ^ M * i g / i f)) ≤ R' := by
    refine Algebra.adjoin_le ?_
    intro x hx
    have hx' : IsIntegral (AdjoinUnit.adjoinRangeUnit i R' (μ ^ M * i g / i f)) x := hx
    apply hnorm
    rw [hBase.normal_val] at hx' ⊢
    exact fun O hO hRO => hx' O hO (hTle.trans hRO)
  have hEN : E ≤ GlobalPresentations.normalization (AdjoinUnit.adjoinRangeUnit i R' (μ ^ M * i g / i f)) := by
    intro x hx
    obtain ⟨s, c, hc', rfl⟩ := hGrad.decomp hEi hx
    refine Subalgebra.sum_mem _ fun l _ => ?_
    obtain ⟨e, he⟩ := hwt _ _ (hc' l).1
    exact Algebra.subset_adjoin
      (AdjoinUnit.isIntegral_adjoinRangeUnit_of_hasWeight i μ M hM (g / f) R' _ hv hu _ (hEle (hc' l).2) e he)
  rw [hBase.spec_iff]
  refine ⟨hloc, hNle, fun x hx => ?_⟩
  obtain ⟨a', ha', b', hb', hU, rfl⟩ := hfrac x hx
  exact ⟨a', hEN ha', b', hEN hb', hU, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
