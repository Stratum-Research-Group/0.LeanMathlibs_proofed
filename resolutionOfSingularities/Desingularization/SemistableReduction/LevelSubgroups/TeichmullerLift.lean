import Desingularization.SemistableReduction.LevelSubgroups.TeichmullerExtension
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames

theorem existsTeichmullerLift {p : ℕ} [Fact p.Prime] : ExistsTeichmullerLift.{u} p := by
  intro P _ _ _ _ P₀ N A s z zs φ₁ ε hs h0A hAN hN hR h1 h0 ha hb hc hz
  exact (TeichmullerLift.TeichmullerLiftHypotheses.mk hs h0A hAN hN hR h1 h0 ha hb hc hz).exists_ringHom_restrictedSeries_lift

end Desingularization.SemistableReduction.AnalyticFrames
