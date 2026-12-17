import Desingularization.FunctorialResolution.ChainConstruction.ValuativeGluing
import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterionIntegralClosure
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealBounds

theorem subset_integralClosureIdeal_of_norm_le {k P : Type u} [Field k] [CommRing P] [Algebra k P] (T : P) (aa bb : Ideal P)
    (hN : IsNoetherianRing P) (hFT : Algebra.FiniteType k P) (hT : T ∈ nonZeroDivisors P) (hbb : ∃ m : ℕ, T ^ m ∈ bb)
    (h : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : HahnArc k κ P T, supNorm y aa ≤ supNorm y bb) :
    (aa : Set P) ⊆ integralClosureOfIdeal bb := by
  exact ValuativeCriterion.subset_integralClosure_of_forall_norm_le hahnNorm_properties exists_hahnArc_lift
    T aa bb hN hFT hT hbb h

lemma algebraMap_away_mem_nonZeroDivisors {P : Type u} [CommRing P] (s : P) {x : P} (hx : x ∈ nonZeroDivisors P) :
    algebraMap P (Localization.Away s) x ∈ nonZeroDivisors (Localization.Away s) := by
  exact IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers s) (S := Localization.Away s) hx

private lemma exists_pow_mul_eq_of_mem_map_away {P : Type u} [CommRing P] (s : P) (J : Ideal P)
    (z : Localization.Away s) (hz : z ∈ J.map (algebraMap P (Localization.Away s))) :
    ∃ k : ℕ, ∃ a ∈ J, z * algebraMap P (Localization.Away s) (s ^ k) = algebraMap P (Localization.Away s) a := by
  obtain ⟨⟨⟨a, ha⟩, ⟨m, k, rfl⟩⟩, h⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers s) (S := Localization.Away s)).1 hz
  exact ⟨k, a, ha, h⟩

lemma exists_pow_mul_mem_integralClosure_of_away {P : Type u} [CommRing P] (s : P) (I : Ideal P) (x : P)
    (hx : algebraMap P (Localization.Away s) x ∈ integralClosureOfIdeal (I.map (algebraMap P (Localization.Away s)))) :
    ∃ M : ℕ, s ^ M * x ∈ integralClosureOfIdeal I := by
  unfold integralClosureOfIdeal at hx
  rw [Set.mem_ofPred_eq] at hx
  obtain ⟨n, c, hn, hc, heq⟩ := hx
  have hc' : ∀ j, ∃ k : ℕ, ∃ a ∈ I ^ j,
      c j * algebraMap P (Localization.Away s) (s ^ k) = algebraMap P (Localization.Away s) a := by
    intro j
    have hj := hc j
    rw [← Ideal.map_pow] at hj
    exact exists_pow_mul_eq_of_mem_map_away s (I ^ j) (c j) hj
  choose k a ha hka using hc'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j, j ≤ n → k j ≤ N :=
    ⟨∑ j ∈ Finset.range (n + 1), k j, fun j hj =>
      Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → P, ∀ j, b j = a j * s ^ (N - k j) * (s ^ N) ^ (j - 1) := ⟨_, fun _ => rfl⟩
  have hbI : ∀ j, b j ∈ I ^ j := fun j => by
    rw [hb j]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (ha j))
  have hfb : ∀ j, 1 ≤ j → j ≤ n →
      algebraMap P (Localization.Away s) (b j) = c j * (algebraMap P (Localization.Away s) s ^ N) ^ j := by
    intro j h1 hjn
    rw [hb j, map_mul, map_mul, ← hka j, mul_assoc (c j), ← map_mul, ← pow_add,
      Nat.add_sub_cancel' (hN j hjn), map_pow, map_pow, map_pow, mul_assoc, ← pow_succ']
    congr 2
    omega
  have hE : algebraMap P (Localization.Away s)
      ((s ^ N * x) ^ n + ∑ i ∈ Finset.range n, b (n - i) * (s ^ N * x) ^ i) = 0 := by
    have hrw : algebraMap P (Localization.Away s)
        ((s ^ N * x) ^ n + ∑ i ∈ Finset.range n, b (n - i) * (s ^ N * x) ^ i) =
        (algebraMap P (Localization.Away s) s ^ N) ^ n *
          (algebraMap P (Localization.Away s) x ^ n +
            ∑ i ∈ Finset.range n, c (n - i) * algebraMap P (Localization.Away s) x ^ i) := by
      rw [map_add, map_sum, mul_add, Finset.mul_sum]
      congr 1
      · rw [map_pow, map_mul, map_pow]
        ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [map_mul, hfb (n - i) (by omega) (by omega), map_pow, map_mul, map_pow]
        have hsplit : (algebraMap P (Localization.Away s) s ^ N) ^ n =
            (algebraMap P (Localization.Away s) s ^ N) ^ (n - i) *
              (algebraMap P (Localization.Away s) s ^ N) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hi'.le]
        rw [hsplit]
        ring
    rw [hrw, heq, mul_zero]
  obtain ⟨⟨m, p, rfl⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (M := Submonoid.powers s) (S := Localization.Away s) _).1 hE
  have hm' : s ^ p * ((s ^ N * x) ^ n + ∑ i ∈ Finset.range n, b (n - i) * (s ^ N * x) ^ i) = 0 := hm
  refine ⟨p + N, ?_⟩
  unfold integralClosureOfIdeal
  rw [Set.mem_ofPred_eq]
  refine ⟨n, fun j => b j * (s ^ p) ^ j, hn, fun j => Ideal.mul_mem_right _ _ (hbI j), ?_⟩
  calc (s ^ (p + N) * x) ^ n + ∑ i ∈ Finset.range n, b (n - i) * (s ^ p) ^ (n - i) * (s ^ (p + N) * x) ^ i
      = (s ^ p) ^ n * ((s ^ N * x) ^ n + ∑ i ∈ Finset.range n, b (n - i) * (s ^ N * x) ^ i) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · rw [pow_add]
          ring
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          have hsplit : (s ^ p) ^ n = (s ^ p) ^ (n - i) * (s ^ p) ^ i := by
            rw [← pow_add, Nat.sub_add_cancel hi'.le]
          rw [hsplit, pow_add]
          ring
    _ = (s ^ p) ^ (n - 1) * (s ^ p * ((s ^ N * x) ^ n + ∑ i ∈ Finset.range n, b (n - i) * (s ^ N * x) ^ i)) := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    _ = 0 := by rw [hm', mul_zero]

end Desingularization.FunctorialResolution.ChainConstruction
