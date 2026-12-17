import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.FractionRepresentation
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SamePointAndCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.SamePoint
section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.definesSamePoint_symm {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime]
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U U₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}
    {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U} {c₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U₀} {j : c.S →+* WittVector p O} {j₀ : c₀.S →+* WittVector p O}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DefinesSamePoint c c₀ j j₀) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DefinesSamePoint c₀ c j₀ j := by
  refine ⟨h.1.symm, fun s₀ s₀₂ s s' hx => ?_⟩
  have hx' : ((c.σ s' : c.A) : K) * ((c₀.σ s₀ : c₀.A) : K) =
      ((c.σ s : c.A) : K) * ((c₀.σ s₀₂ : c₀.A) : K) := by
    rw [mul_comm, hx, mul_comm]
  have h2 := h.2 s' s s₀₂ s₀ hx'
  rw [h.1] at h2
  rw [show j₀ s₀ * j s' - j₀ s₀₂ * j s = j s' * j₀ s₀ - j s * j₀ s₀₂ by ring]
  exact h2

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.SamePoint
