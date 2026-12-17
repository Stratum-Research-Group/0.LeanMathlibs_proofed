import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLinearDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct.OneAddXPowProduct
section

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct.mem_span_teichmuller_of_distinguished_mul_mem (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    {c : O} (hc : c ≠ 0)
    {k : WittVector p O} (hk : ξ * k ∈ Ideal.span {WittVector.teichmuller p c}) :
    k ∈ Ideal.span {WittVector.teichmuller p c} := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hk
  have hyξ : WittVector.teichmuller p c * y ∈ Ideal.span {ξ} :=
    hy ▸ Ideal.mem_span_singleton.mpr ⟨k, rfl⟩
  have h0 := ((hN ξ hξ).2.2.2.2.1 _).mpr hyξ
  rw [(hN ξ hξ).2.1, (hN ξ hξ).1] at h0
  have hv : V.v c ≠ 0 := fun h => hc (V.eq_zero c h)
  have hy0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y = 0 := (mul_eq_zero.mp h0).resolve_left hv
  obtain ⟨y', hy'⟩ := Ideal.mem_span_singleton.mp (((hN ξ hξ).2.2.2.2.1 y).mp hy0)
  have e : ξ * (k - WittVector.teichmuller p c * y') = 0 := by
    rw [mul_sub, hy, hy']; ring
  have hk' := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.ne_zero_of_isDistinguished V hξ))
  exact Ideal.mem_span_singleton.mpr ⟨y', hk'⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct.OneAddXPowProduct
