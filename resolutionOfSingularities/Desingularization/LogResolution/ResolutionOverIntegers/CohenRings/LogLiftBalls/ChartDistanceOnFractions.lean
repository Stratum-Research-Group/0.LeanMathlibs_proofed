import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartChangeNearness
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u

theorem isSamePointOnFractions_symm {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime]
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {π : IdealSheaf Λ K} {U U₀ : PointSpace Λ K}
    {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {c₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U₀} {j : c.S →+* WittVector p O}
    {j₀ : c₀.S →+* WittVector p O} (h : IsSamePointOnFractions c c₀ j j₀) : IsSamePointOnFractions c₀ c j₀ j := by
  refine ⟨h.1.symm, fun b b₂ b' b'' s s₂ t t' hx hs hs₂ ht ht' => ?_⟩
  have hx' : (b'' : K) * (b : K) = (b' : K) * (b₂ : K) := by
    rw [mul_comm, hx, mul_comm]
  have h2 := h.2 b'' b' b₂ b t' t s₂ s hx' ht' ht hs₂ hs
  rw [h.1] at h2
  rw [show j₀ s * j t' - j₀ s₂ * j t = j t' * j₀ s - j t * j₀ s₂ by ring]
  exact h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap
