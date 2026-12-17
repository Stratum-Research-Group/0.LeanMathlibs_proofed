import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowSpanMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open MvPowerSeries NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesTruncation

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem windowLemmaUnitBall_of_untiltNormIsValuation (V : PerfectCompleteValuation p O) (n : ℕ) (hN : UntiltNormIsValuation V) (hE : ExistsBallPoint V n)
    (hP : PolynomialGaussNormLeSup V n) (hD : IsDistinguishedSubTeichmuller V) : WindowLemmaUnitBall V n := by
  intro π₀ h f a hπ₀ ha hf
  have hva : 0 < V.v a := pos_iff_ne_zero.2 fun h0 => ha (V.eq_zero a h0)
  obtain ⟨l, hl⟩ := NNReal.exists_pow_lt_of_lt_one hva hπ₀
  set r : ℝ≥0 := V.v a ^ (((l + 1 : ℕ) : ℝ)⁻¹) with hr
  have hr0 : 0 < r := NNReal.rpow_pos hva
  have hr1 : r ≤ 1 := NNReal.rpow_le_one (V.le_one a) (by positivity)
  have hrl : r ^ (l + 1) = V.v a := NNReal.rpow_inv_natCast_pow _ (Nat.succ_ne_zero l)
  obtain ⟨a₁, ha₁⟩ := V.exists_val r hr0 hr1
  have ha₁ne : a₁ ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha₁
    exact hr0.ne ha₁
  have hπa₁ : V.v π₀ ≤ V.v a₁ := by
    rw [ha₁]
    refine not_lt.1 fun hlt => ?_
    have h1 : r ^ (l + 1) < V.v π₀ ^ (l + 1) :=
      pow_lt_pow_left₀ hlt (by positivity) (Nat.succ_ne_zero l)
    rw [hrl] at h1
    exact lt_irrefl _ (h1.trans_le
      ((pow_le_pow_of_le_one (by positivity) hπ₀.le (Nat.le_succ l)).trans hl.le))
  have hmem := mem_span_pow_of_untiltNorm_le_pow V hN hE hP hD π₀ h hπ₀ a₁ ha₁ne hπa₁ (l + 1) f
    (fun ε ψ hψ => by rw [ha₁, hrl]; exact hf ε ψ hψ)
  obtain ⟨b, hb⟩ := V.dvd_of_le (a₁ ^ (l + 1)) a (by rw [map_pow, ha₁, hrl])
  have hpow : algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p a₁) ^ (l + 1) =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p a) *
        algebraMap (WittVector p O) _ (WittVector.teichmuller p b) := by
    rw [← map_pow, ← map_pow, hb, map_mul, map_mul]
  refine (Ideal.span_le.2 ?_) hmem
  intro x hx
  rcases hx with rfl | hx
  · rw [hpow]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
