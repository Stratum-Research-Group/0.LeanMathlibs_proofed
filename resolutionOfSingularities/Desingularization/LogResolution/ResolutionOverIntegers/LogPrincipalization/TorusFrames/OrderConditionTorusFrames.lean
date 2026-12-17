import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TowerLength
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussPointAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.SchwarzStepBound
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution

namespace OrderGrowthOnTower

theorem le_of_forall_mul_le_max {c ℓ s : ℝ} (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s)
    (h : ∀ r : ℝ, 0 < r → r < 1 → c * r ≤ max (ℓ * r) (s * r ^ 2)) : c ≤ ℓ := by
  by_contra hc'
  have hc := not_le.1 hc'
  set r := min (1 / 2) ((c - ℓ) / (s + 1)) with hr
  have hs1 : 0 < s + 1 := by linarith
  have hr0 : 0 < r := lt_min (by norm_num) (div_pos (by linarith) hs1)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hr2 : r ≤ (c - ℓ) / (s + 1) := min_le_right _ _
  have hr3 : r * (s + 1) ≤ c - ℓ := (le_div_iff₀ hs1).1 hr2
  rcases le_max_iff.1 (h r hr0 hr1) with h1 | h1
  · have : c ≤ ℓ := le_of_mul_le_mul_right h1 hr0
    linarith
  · have h2 : c ≤ s * r := by
      have : c * r ≤ (s * r) * r := by nlinarith
      exact le_of_mul_le_mul_right this hr0
    nlinarith

theorem pow_bounds_succ_of_max_bounds {t s s' u ℓ c : ℝ} {A i N : ℕ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (hcℓ : c ≤ ℓ) (hc1 : s * t ^ (A - i) ≤ c) (hc2 : t ^ (i + A) ≤ c)
    (hu : u ≤ max (ℓ * t) (s * t ^ 2)) (hs'u : s' ≤ max u (t ^ N)) (hN : i + 1 + A ≤ N) :
    s' * t ^ (A - (i + 1)) ≤ t * ℓ ∧ t ^ (i + 1 + A) ≤ t * ℓ := by
  have htk : t ^ (A - (i + 1)) ≤ 1 := pow_le_one₀ ht0.le ht1
  have htk0 : 0 ≤ t ^ (A - (i + 1)) := pow_nonneg ht0.le _
  have hpos : 0 ≤ t := ht0.le
  have h2 : t ^ (i + 1 + A) ≤ t * ℓ := by
    calc t ^ (i + 1 + A) = t * t ^ (i + A) := by
          rw [show i + 1 + A = (i + A) + 1 by omega, pow_succ, mul_comm]
      _ ≤ t * ℓ := mul_le_mul_of_nonneg_left (hc2.trans hcℓ) hpos
  refine ⟨?_, h2⟩
  have hs'le : s' * t ^ (A - (i + 1)) ≤ s' := by nlinarith
  rcases le_max_iff.1 hs'u with h1 | h1
  · rcases le_max_iff.1 (h1.trans hu) with h3 | h3
    · nlinarith
    · have e1 : t ^ 2 * t ^ (A - (i + 1)) ≤ t * t ^ (A - i) := by
        rw [← pow_succ', ← pow_add]
        exact pow_le_pow_of_le_one hpos ht1 (by omega)
      have hst : s * t ^ (A - i) ≤ ℓ := hc1.trans hcℓ
      have : s' * t ^ (A - (i + 1)) ≤ s * t ^ 2 * t ^ (A - (i + 1)) :=
        mul_le_mul_of_nonneg_right h3 htk0
      calc s' * t ^ (A - (i + 1)) ≤ s * t ^ 2 * t ^ (A - (i + 1)) := this
        _ = s * (t ^ 2 * t ^ (A - (i + 1))) := by ring
        _ ≤ s * (t * t ^ (A - i)) := mul_le_mul_of_nonneg_left e1 hs
        _ = t * (s * t ^ (A - i)) := by ring
        _ ≤ t * ℓ := mul_le_mul_of_nonneg_left hst hpos
  · have : t ^ N ≤ t ^ (i + 1 + A) := pow_le_pow_of_le_one hpos ht1 hN
    linarith

theorem sSup_le_sSup_of_subset_of_le_one {S T : Set ℝ} (hST : S ⊆ T) (hb : ∀ x ∈ T, x ≤ 1) (h0 : ∀ x ∈ T, 0 ≤ x) :
    sSup S ≤ sSup T := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]; exact Real.sSup_nonneg h0
  · exact csSup_le_csSup ⟨1, hb⟩ hS hST

end OrderGrowthOnTower

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
