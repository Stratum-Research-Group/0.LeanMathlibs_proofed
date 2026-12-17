import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ChartDistanceUltrametric

theorem untiltNorm_neg (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  have h1 := (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 (-1) isUnit_one.neg
  rw [neg_eq_neg_one_mul, (hN ξ hξ).2.1, h1, one_mul]

theorem untiltNorm_sub_le_max (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) (a b : WittVector p O) :
    untiltNorm V ξ (a - b) ≤ max (untiltNorm V ξ a) (untiltNorm V ξ b) := by
  have h := (hN ξ hξ).2.2.1 a (-b)
  rwa [untiltNorm_neg V hN hξ, ← sub_eq_add_neg] at h

theorem untiltNorm_sub_comm (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) (a b : WittVector p O) :
    untiltNorm V ξ (a - b) = untiltNorm V ξ (b - a) := by
  rw [← neg_sub, untiltNorm_neg V hN hξ]

end ChartDistanceUltrametric

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
