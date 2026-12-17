import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RestrictSupport
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace RestrictedPowerSeriesFiniteSupport

theorem exists_finiteSupport_combination_of_v_le (V : PerfectCompleteValuation p O) {n : ℕ} {π₀ c : O} (hc : V.v π₀ ≤ V.v c)
    (H P G0 K0 : MvPowerSeries (Fin n) (WittVector p O)) (hH : HasFiniteSupport H) (hP : HasFiniteSupport P)
    (h : P = algebraMap (WittVector p O) _ (WittVector.teichmuller p c) * G0 + distinguishedPowerSeries π₀ H * K0) :
    ∃ G K, HasFiniteSupport G ∧ HasFiniteSupport K ∧
      P = algebraMap (WittVector p O) _ (WittVector.teichmuller p c) * G + distinguishedPowerSeries π₀ H * K := by
  obtain ⟨q, hq⟩ := V.dvd_of_le π₀ c hc
  have hPp : P = algebraMap (WittVector p O) _ (WittVector.teichmuller p c) *
      (G0 - algebraMap (WittVector p O) _ (WittVector.teichmuller p q) * (H * K0)) +
      algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (p : WittVector p O) * K0 := by
    rw [h, distinguishedPowerSeries, hq]
    simp only [map_mul]
    ring
  set S : Set (Fin n →₀ ℕ) := {I | coeff I P ≠ 0} with hSdef
  have hPUW : P = algebraMap (WittVector p O) _ (WittVector.teichmuller p c) *
      restrictSupport S (G0 - algebraMap (WittVector p O) _ (WittVector.teichmuller p q) * (H * K0)) +
      algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (p : WittVector p O) * restrictSupport S K0 := by
    refine MvPowerSeries.ext fun I => ?_
    rw [map_add, coeff_algebraMap_mul, coeff_algebraMap_mul, coeff_restrictSupport, coeff_restrictSupport]
    by_cases hI : I ∈ S
    · rw [if_pos hI, if_pos hI]
      have := congrArg (coeff I) hPp
      rwa [map_add, coeff_algebraMap_mul, coeff_algebraMap_mul] at this
    · rw [if_neg hI, if_neg hI, mul_zero, mul_zero, add_zero]
      exact not_not.1 hI
  refine ⟨restrictSupport S (G0 - algebraMap (WittVector p O) _ (WittVector.teichmuller p q) * (H * K0)) +
      algebraMap (WittVector p O) _ (WittVector.teichmuller p q) * (H * restrictSupport S K0),
    restrictSupport S K0, hasFiniteSupport_add (hasFiniteSupport_restrictSupport hP _) (hasFiniteSupport_algebraMap_mul _ (hasFiniteSupport_mul hH (hasFiniteSupport_restrictSupport hP _))), hasFiniteSupport_restrictSupport hP _, ?_⟩
  rw [distinguishedPowerSeries, hq]
  simp only [map_mul]
  rw [hPUW]
  ring

theorem exists_finiteSupport_combination_of_v_pow_le (V : PerfectCompleteValuation p O) {n : ℕ} {π₀ : O} (H : MvPowerSeries (Fin n) (WittVector p O))
    (hH : HasFiniteSupport H) :
    ∀ l : ℕ, ∀ a : O, a ≠ 0 → V.v π₀ ^ l ≤ V.v a →
      ∀ P : MvPowerSeries (Fin n) (WittVector p O), HasFiniteSupport P →
      ∀ G0 K0 : MvPowerSeries (Fin n) (WittVector p O),
        P = algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * G0 + distinguishedPowerSeries π₀ H * K0 →
      ∃ G K, HasFiniteSupport G ∧ HasFiniteSupport K ∧
        P = algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * G + distinguishedPowerSeries π₀ H * K := by
  intro l
  induction l with
  | zero =>
    intro a _ hl P hP G0 K0 h
    exact exists_finiteSupport_combination_of_v_le V ((V.le_one π₀).trans (by simpa using hl)) H P G0 K0 hH hP h
  | succ l ih =>
    intro a ha hl P hP G0 K0 h
    by_cases hc : V.v π₀ ≤ V.v a
    · exact exists_finiteSupport_combination_of_v_le V hc H P G0 K0 hH hP h
    have hlt : V.v a < V.v π₀ := lt_of_not_ge hc
    obtain ⟨a', rfl⟩ := V.dvd_of_le a π₀ hlt.le
    have hπ : π₀ ≠ 0 := by
      rintro rfl
      simp at hlt
    have ha' : a' ≠ 0 := right_ne_zero_of_mul ha
    have hvπ : 0 < V.v π₀ := pos_iff_ne_zero.2 fun h0 => hπ (V.eq_zero _ h0)
    have hl' : V.v π₀ ^ l ≤ V.v a' := by
      rw [pow_succ', map_mul] at hl
      exact le_of_mul_le_mul_left hl hvπ
    have hT : algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p (π₀ * a')) =
        algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) *
          algebraMap (WittVector p O) _ (WittVector.teichmuller p a') := by
      rw [map_mul, map_mul]
    rw [hT] at h
    obtain ⟨G1, K1, hG1, hK1, hP1⟩ :=
      exists_finiteSupport_combination_of_v_le V le_rfl H P
        (algebraMap (WittVector p O) _ (WittVector.teichmuller p a') * G0) K0 hH hP
        (by rw [h]; ring)
    obtain ⟨t, ht⟩ := exists_eq_distinguishedPowerSeries_mul_of_mul_eq V hπ H
      (G1 - algebraMap (WittVector p O) _ (WittVector.teichmuller p a') * G0) (K0 - K1)
      (by linear_combination h - hP1)
    obtain ⟨G, K, hG, hK, hG1'⟩ := ih a' ha' hl' G1 hG1 G0 t (by linear_combination ht)
    refine ⟨G, algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * K + K1, hG,
      hasFiniteSupport_add (hasFiniteSupport_algebraMap_mul _ hK) hK1, ?_⟩
    rw [hT, hP1, hG1']
    ring

noncomputable def tailDiv {n : ℕ} (ρ s : O) (N : ℕ) (F : MvPowerSeries (Fin n) (WittVector p O)) :
    MvPowerSeries (Fin n) (WittVector p O) :=
  fun I => if totalDegree I < N then 0 else
    WittVector.teichmuller p s * WittVector.teichmuller p ρ ^ (totalDegree I - N) * coeff I F

theorem coeff_tailDiv {n : ℕ} (ρ s : O) (N : ℕ) (F : MvPowerSeries (Fin n) (WittVector p O))
    (I : Fin n →₀ ℕ) :
    coeff I (tailDiv ρ s N F) =
      if totalDegree I < N then 0 else
        WittVector.teichmuller p s * WittVector.teichmuller p ρ ^ (totalDegree I - N) * coeff I F :=
  rfl

theorem rescaleByTeichmuller_eq_restrictSupport_add_tailDiv (V : PerfectCompleteValuation p O) {n : ℕ} {ρ a s : O} (N : ℕ) (hρ : V.v ρ < 1)
    (hs : ρ ^ N = a * s) (F : MvPowerSeries (Fin n) (WittVector p O)) :
    IsRestricted V (tailDiv ρ s N F) ∧ HasFiniteSupport (restrictSupport {I | totalDegree I < N} (rescaleByTeichmuller ρ F)) ∧
      rescaleByTeichmuller ρ F = restrictSupport {I | totalDegree I < N} (rescaleByTeichmuller ρ F) +
        algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * tailDiv ρ s N F := by
  refine ⟨?_, hasFiniteSupport_restrictSupport (finite_totalDegree_lt N) _, ?_⟩
  · intro ϖ hϖ0 _ m
    have hpos : 0 < V.v (ϖ ^ m) := by
      rw [map_pow]
      exact pow_pos (pos_iff_ne_zero.2 fun h => hϖ0 (V.eq_zero _ h)) m
    obtain ⟨K, hK⟩ := NNReal.exists_pow_lt_of_lt_one hpos hρ
    obtain ⟨r, hr⟩ := V.dvd_of_le (ρ ^ K) (ϖ ^ m) (by rw [map_pow]; exact hK.le)
    refine (finite_totalDegree_lt (N + K)).subset fun I hI => ?_
    by_contra hc
    apply hI
    have hc' : N + K ≤ totalDegree I := not_lt.1 hc
    obtain ⟨k, hk⟩ : ∃ k, totalDegree I = N + K + k := ⟨totalDegree I - (N + K), by omega⟩
    have hcoef : coeff I (tailDiv ρ s N F) =
        WittVector.teichmuller p ϖ ^ m * (WittVector.teichmuller p r *
          WittVector.teichmuller p s * WittVector.teichmuller p ρ ^ k * coeff I F) := by
      rw [coeff_tailDiv, if_neg (by omega), hk, show N + K + k - N = K + k by omega, pow_add,
        ← map_pow, hr, map_mul, map_pow]
      ring
    rw [hcoef]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) m)
  · refine MvPowerSeries.ext fun I => ?_
    rw [map_add, coeff_restrictSupport, coeff_algebraMap_mul, coeff_tailDiv, coeff_rescaleByTeichmuller]
    by_cases hI : totalDegree I < N
    · rw [if_pos (show I ∈ {I | totalDegree I < N} from hI), if_pos hI, mul_zero, add_zero]
    · rw [if_neg (show I ∉ {I | totalDegree I < N} from hI), if_neg hI, zero_add]
      obtain ⟨k, hk⟩ : ∃ k, totalDegree I = N + k := ⟨totalDegree I - N, by omega⟩
      rw [hk, Nat.add_sub_cancel_left, pow_add, ← map_pow, hs, map_mul]
      ring

end RestrictedPowerSeriesFiniteSupport

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
