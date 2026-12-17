import Desingularization.Statements
import Desingularization.SemistableReduction.StrictSemistability.StrictlySemistableModels

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization

theorem semistableReductionFamilies_of_semistableReductionFamilyOverCurve (h : Desingularization.SemistableReduction.KnudsenMumfordWaterman.SemistableReductionFamilyOverCurve.{u}) : SemistableReductionFamilies.{u} := by
  intro p _ k _ _ _ S X σ f _ _ _ _ _ _ _ _ hS hU₀
  obtain ⟨S', q, a, W, π, U, hi, hq, hs, hr, hU, hb, hp, hiso, hss⟩ := h p k S X σ f hS hU₀
  exact ⟨S', q, a, W, π, U, hi, hq, hs, hr, hU, hb, hp, hiso, hss⟩

end Desingularization

