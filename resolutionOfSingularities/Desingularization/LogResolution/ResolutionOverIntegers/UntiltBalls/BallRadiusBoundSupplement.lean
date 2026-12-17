import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBoundSupplement
section

open NNReal MvPowerSeries

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.isUnit_one_add_teichmuller (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.WittIsAdicComplete V) {ε : O} (hε : V.v ε < 1) :
    IsUnit (1 + WittVector.teichmuller p ε) := by
  by_cases h0 : ε = 0
  · subst h0; simp
  · have := hA ε h0 hε
    have hmem : WittVector.teichmuller p ε ∈ (⊥ : Ideal (WittVector p O)).jacobson :=
      IsAdicComplete.le_jacobson_bot (I := Ideal.span {WittVector.teichmuller p ε})
        (Ideal.mem_span_singleton_self _)
    have := (Ideal.mem_jacobson_bot.1 hmem) 1
    rwa [mul_one, add_comm] at this

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBoundSupplement
