import LargeCharacteristic.LimitLemma.InseparableEstimate

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} [Fact p.Prime]
  {P : ProjectedData g S} {sc : P.ScaleData} {pr : P.ScalePair sc} {ep0 : ℝ}
  {D : WeierstrassData P sc pr ep0}

theorem RootCluster.exists_close (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (hT : ∃ (c1 : MvPowerSeries (Fin (n + 1)) S.k) (_ : constantCoeff c1 = 0),
      ENNReal.ofReal (S.maxWeight - 3 * sc.Xs - P.deltaLow) ≤ S.ubar (X 0 - S.embA c1) ∧
      ENNReal.ofReal (S.maxWeight - 3 * sc.Xs) ≤ (P.vZ pr.Za).value (c1 - pr.c0)) :
    ∃ a0 ∈ RC.Kl, ∃ c : MvPowerSeries (Fin (n + 1)) S.k, constantCoeff c = 0 ∧
      ((S.maxWeight : ℝ) : WithTop ℝ) < RC.nuHat (RC.th a0 - algebraMap _ _ c) := by
  obtain ⟨c1, hc1, hT1, hT2⟩ := hT
  have hpos : (0 : ℝ) < RC.Kl.card :=
    lt_of_le_of_lt (by positivity) (RC.card_bounds h).1
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
  refine ⟨a0, ha0, ?_⟩
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  obtain ⟨c, tstar, hc, hbest, hmax, htR, hnu⟩ := RC.exists_best h a0 ha0 hno
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable P.Xp).1 P.Xp_isParameters
  obtain ⟨IF⟩ := RC.exists_initialFactorisation h a0 ha0 c tstar hc hbest hmax htR hnu φ hφ
  rcases Nat.eq_zero_or_pos IF.e with he | he
  · exact RC.false_of_e_eq_zero h a0 ha0 c tstar hc hbest hmax htR hnu φ hφ
      (RC.exists_low_monomial h a0 ha0 c tstar hc hbest hmax htR hnu φ hφ) IF he
  · exact RC.false_of_e_pos h a0 ha0 c tstar hc hbest hmax htR hnu φ hφ IF he c1 hc1 hT1 hT2

end ProjectedData

end LimitLemma

end LargeCharacteristic
