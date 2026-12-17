import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.LaurentMonomialLocalization
namespace Desingularization.SemistableReduction.Cubes.TorusWeightIsMonomial
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem eq_of_isRestriction {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : Desingularization.LogRegularModels.SeminormPoint k K'} {w w' : Desingularization.LogRegularModels.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  cases w; cases w'
  simp only at h1 h2 h1' h2'
  have hR := h1.trans h1'.symm
  have hv := funext fun f => (h2 f).trans (h2' f).symm
  subst hR; subst hv; rfl

theorem isLogBlowupPoint_congr {K : Type u} [Field K] [Algebra k K] {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {y R : Subalgebra k K}
    (h : π y = π' y) (hLogBlowupPoint : IsLogBlowupPoint π y R) : IsLogBlowupPoint π' y R := by
  obtain ⟨hd, E, hf, hE, hs⟩ := hLogBlowupPoint
  exact ⟨hd, E, hf, by simpa only [Desingularization.LogRegularModels.monomials, h] using hE, hs⟩

theorem mul_mem_radical_singleton {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {x m r : K}
    (h : x ∈ Desingularization.LogRegularModels.radical R {m}) (hr : r ∈ R) : r * x ∈ Desingularization.LogRegularModels.radical R {m} := by
  obtain ⟨hx, n, s, hs, e⟩ := mem_radical_singleton_iff.1 h
  exact mem_radical_singleton_iff.2 ⟨R.mul_mem hr hx, n, r ^ n * s, R.mul_mem (R.pow_mem hr n) hs,
    by rw [mul_pow, e]; ring⟩

end Desingularization.SemistableReduction.Cubes.TorusWeightIsMonomial
