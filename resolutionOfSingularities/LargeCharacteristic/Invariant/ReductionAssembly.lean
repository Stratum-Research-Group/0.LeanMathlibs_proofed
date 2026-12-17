import LargeCharacteristic.Invariant.ReductionGoodReduction

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open LimitLemma
open scoped ENNReal

universe u

variable {p m N : ℕ} [Fact p.Prime] {ι : Type*}

theorem reduction_hasGoodReduction [Finite ι] [NeZero N] (g : Gauge N) (hg : g.Good p) (hmN : m + 1 ≤ N) (S : Setting.{u} p (m + 1))
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre)
    (hnot : ¬ (F.map S.red).inv g < ENNReal.ofReal (g.psi S.centre.w)) : S.HasGoodReduction := by
  exact reductionGoodReduction_hasGoodReduction g hg hmN S F hW c hadm hnot

theorem reduction_exists_translation [Finite ι] [NeZero N] (g : Gauge N) (hg : g.Good p) (hmN : m + 1 ≤ N) (S : Setting.{u} p (m + 1))
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre)
    (hnot : ¬ (F.map S.red).inv g < ENNReal.ofReal (g.psi S.centre.w)) :
    ∃ ĉ : ι → S.Lam,
      (∀ i, PowerSeries.constantCoeff (R := S.k) (MvPowerSeries.constantCoeff (ĉ i)) = 0) ∧
      ∀ i, S.io (ĉ i) - c i ∈ S.centre.ideal 1 := by
  exact reductionGoodReduction_exists_translation g hg hmN S F hW c hadm hnot

end MonicSystem

end LargeCharacteristic

end
