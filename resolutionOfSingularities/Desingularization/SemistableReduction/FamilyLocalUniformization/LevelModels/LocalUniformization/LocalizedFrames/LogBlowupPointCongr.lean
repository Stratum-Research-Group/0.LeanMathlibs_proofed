import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.LocalizedFrames.LogBlowupPointMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K'} {w w' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} (h : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsRestriction i u w) (h' : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsRestriction i u w') : w = w' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  cases w
  cases w'
  simp only at h1 h2 h1' h2'
  have hR := h1.trans h1'.symm
  have hv := funext fun f => (h2 f).trans (h2' f).symm
  subst hR
  subst hv
  rfl

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.isPointOfLogBlowup_congr {K : Type u} [Field K] [Algebra k K] {π π' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} {y R : Subalgebra vk.integer K}
    (h : π y = π' y) (hLogBlowupPoint : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsPointOfLogBlowup π y R) : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsPointOfLogBlowup π' y R := by
  obtain ⟨hd, E, hf, hE, hs⟩ := hLogBlowupPoint
  exact ⟨hd, E, hf, by simpa only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials, h] using hE, hs⟩

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mul_mem_radical {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {x m r : K}
    (h : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {m}) (hr : r ∈ R) : r * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {m} := by
  obtain ⟨hx, n, s, hs, e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_iff.1 h
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_iff.2 ⟨R.mul_mem hr hx, n, r ^ n * s, R.mul_mem (R.pow_mem hr n) hs,
    by rw [mul_pow, e]; ring⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
