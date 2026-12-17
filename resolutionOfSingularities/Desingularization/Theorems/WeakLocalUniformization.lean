import Desingularization.Statements

open scoped NNReal

universe u

namespace Desingularization

theorem semistableLocalUniformizationWeak_of {C L : Type u} [Field C] [Field L] [Algebra C L]
    {vC : Valuation C ℝ≥0} {v : Valuation L ℝ≥0} (h : SemistableLocalUniformization vC v) :
    SemistableLocalUniformizationWeak vC v := by
  obtain ⟨r, s, c, h1, h2, h3, h⟩ := h
  refine ⟨r, s, c, h1, h2, h3, fun A a1 a2 a3 Ψ hΨ => ?_⟩
  obtain ⟨ϖ, R, x, y, W, hc, hd, hs⟩ := h A a1 a2 a3 Ψ hΨ
  exact ⟨ϖ, R, x, y, W, hc, hd.1, hs⟩

theorem semistableLocalUniformizationEqualCharWeak_of (h : SemistableLocalUniformizationEqualChar.{u}) :
    SemistableLocalUniformizationEqualCharWeak.{u} :=
  fun p _ C _ _ vC hC L _ _ v hv => semistableLocalUniformizationWeak_of (h p C vC hC L v hv)

end Desingularization
