import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LaurentMonomialLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem eq_of_isRestriction {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPresentations.SeminormPoint k K'} {w w' : GlobalPresentations.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  cases w; cases w'
  simp only at h1 h2 h1' h2'
  have hR := h1.trans h1'.symm
  have hv := funext fun f => (h2 f).trans (h2' f).symm
  subst hR; subst hv; rfl

theorem isLogBlowupPoint_congr {K : Type u} [Field K] [Algebra k K] {π π' : IdealSheaf k K} {y R : Subalgebra k K}
    (h : π y = π' y) (hLogBlowupPoint : IsLogBlowupPoint π y R) : IsLogBlowupPoint π' y R := by
  obtain ⟨hd, E, hf, hE, hs⟩ := hLogBlowupPoint
  exact ⟨hd, E, hf, by simpa only [monomials, h] using hE, hs⟩

theorem mul_mem_radicalIn {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {x m r : K}
    (h : x ∈ radicalIn R {m}) (hr : r ∈ R) : r * x ∈ radicalIn R {m} := by
  obtain ⟨hx, n, s, hs, e⟩ := mem_radicalIn_singleton_iff.1 h
  exact mem_radicalIn_singleton_iff.2 ⟨R.mul_mem hr hx, n, r ^ n * s, R.mul_mem (R.pow_mem hr n) hs,
    by rw [mul_pow, e]; ring⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
