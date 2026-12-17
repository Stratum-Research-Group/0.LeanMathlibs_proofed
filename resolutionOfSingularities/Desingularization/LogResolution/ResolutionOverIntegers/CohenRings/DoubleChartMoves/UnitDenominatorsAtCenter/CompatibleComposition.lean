import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ZeroSectionNeighborhoodDescent
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CompatibleRingHom

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

theorem compatibleCompRingHom (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.CompatibleCompRingHom.{u} p := by
  intro Λ KV _ _ _ π U c₁ c₂ J₁ J₂ r r₁ r₂ lab₁ lab₂ W W' _ _ g u₁ u₂ h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s₁ d₁ s₂ d₂ hs
    simp only [RingHom.comp_apply, ← map_mul, h.cS s₁ d₁ s₂ d₂ hs]
  · intro k s₁ d₁ hs
    simp only [RingHom.comp_apply, ← map_mul, h.cL k s₁ d₁ hs]
  · intro s₂
    obtain ⟨s₁, d₁, hu, he⟩ := h.z12 s₂
    exact ⟨s₁, d₁, by simpa only [RingHom.comp_apply] using hu.map g, he⟩
  · intro s₁
    obtain ⟨s₂, d₂, hu, he⟩ := h.z21 s₁
    exact ⟨s₂, d₂, by simpa only [RingHom.comp_apply] using hu.map g, he⟩
  · intro k
    obtain ⟨s₁, d₁, hu, hu', he⟩ := h.zx k
    exact ⟨s₁, d₁, by simpa only [RingHom.comp_apply] using hu.map g,
      by simpa only [RingHom.comp_apply] using hu'.map g, he⟩
  · obtain ⟨s₁, d₁, hu, he⟩ := h.zπ
    exact ⟨s₁, d₁, by simpa only [RingHom.comp_apply] using hu.map g, he⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CompatibleRingHom
