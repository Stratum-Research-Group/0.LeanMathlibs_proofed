import Desingularization.LogResolution.AdditivePolynomials.ExtendByScaling
universe u
namespace Desingularization.LogResolution.AnalyticFrames

theorem existsTeichmullerLift {p : ℕ} [Fact p.Prime] : ExistsTeichmullerLift.{u} p := by
  intro P _ _ _ _ P₀ N A s z zs φ₁ ε hs h0A hAN hN hR h1 h0 ha hb hc hz
  exact (PBasisDigits.IsApproxLift.mk hs h0A hAN hN hR h1 h0 ha hb hc hz).exists_ringHom_lift

end Desingularization.LogResolution.AnalyticFrames
