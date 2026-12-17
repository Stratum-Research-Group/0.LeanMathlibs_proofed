import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LiftHom
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame

theorem existsUnique_of_cauchy {p : ℕ} [Fact p.Prime] : teichmuller.{u} p := by
  intro P _ _ _ _ P₀ N A s z zs φ₁ ε hs h0A hAN hN hR h1 h0 ha hb hc hz
  exact (TeichmullerRepresentatives.Hypotheses.mk hs h0A hAN hN hR h1 h0 ha hb hc hz).lift_exists

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
