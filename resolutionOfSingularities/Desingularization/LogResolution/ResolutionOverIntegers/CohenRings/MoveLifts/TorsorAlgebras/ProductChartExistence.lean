import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductDoubleChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

variable {p : ℕ} [Fact p.Prime]

theorem productChart_exists : NonemptyProductDoubleChartOverData.{u} (p := p) := by
  intro Λ K Kh kb Kb _ _ _ _ _ _ _ _ jj r F FGh ι X D zc h
  obtain ⟨I, J, μ, e, lam, phi, h₀, hJ, unitJ, hlam, unitX, homphi, indep, ⟨B₀, hB₀, h₀B, h₀ne, hR⟩,
    ⟨σ, Φ, hσX, hσy, hσlam, hσphi, hΦ⟩⟩ := h
  exact ⟨⟨I, J, μ, e, lam, phi, h₀, hJ, unitJ, hlam, unitX, homphi, indep, B₀, hB₀, h₀B, h₀ne, hR, σ, Φ,
    hσX, hσy, hσlam, hσphi, hΦ⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
