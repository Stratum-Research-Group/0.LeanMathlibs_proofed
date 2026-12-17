import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.IntegralClosureIdeal
open AlgebraicGeometry CategoryTheory Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

variable {A : Type u} [CommRing A]

theorem mul_pow_add_sum_eq_pow_mul (s x : A) (n : ℕ) (c : ℕ → A) :
    (s * x) ^ n + ∑ i ∈ Finset.range n, (s ^ (n - i) * c (n - i)) * (s * x) ^ i
      = s ^ n * (x ^ n + ∑ i ∈ Finset.range n, c (n - i) * x ^ i) := by
  rw [mul_add, Finset.mul_sum, mul_pow]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := (Finset.mem_range.1 hi).le
  rw [show s ^ n = s ^ (n - i) * s ^ i by rw [← pow_add, Nat.sub_add_cancel hi'], mul_pow]
  ring

theorem map_integralClosureIdeal_of_isLocalizationAway (f : A) (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away f B]
    (I : Ideal A) : (integralClosureIdeal I).map (algebraMap A B) = integralClosureIdeal (I.map (algebraMap A B)) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_integralClosureIdeal_iff]
    exact ((mem_integralClosureIdeal_iff I x).1 hx).map (algebraMap A B)
  intro y hy
  obtain ⟨n, c, hc, he⟩ := (mem_integralClosureIdeal_iff _ y).1 hy
  by_cases hn : n = 0
  · subst hn
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at he
    have : y = 0 := by rw [← mul_one y, he, mul_zero]
    rw [this]; exact zero_mem _
  obtain ⟨⟨x, ⟨_, k, rfl⟩⟩, hx⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) y
  have hyx : y * algebraMap A B (f ^ k) = algebraMap A B x := by
    rw [← hx]; exact IsLocalization.mk'_spec B x _
  have hci : ∀ i, ∃ z ∈ I ^ i, ∃ m : ℕ, c i * algebraMap A B (f ^ m) = algebraMap A B z := by
    intro i
    have h := hc i
    rw [← Ideal.map_pow] at h
    obtain ⟨⟨⟨z, hz⟩, ⟨_, m, rfl⟩⟩, h'⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) B).1 h
    exact ⟨z, hz, m, h'⟩
  choose z hz m hm using hci
  set M := ∑ i ∈ Finset.range (n + 1), m i with hM
  have hmM : ∀ i, i ≤ n → m i ≤ M := fun i hi =>
    Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  let e : ℕ → A := fun i => f ^ ((M + k) * i - m i) * z i
  have he_mem : ∀ i, e i ∈ I ^ i := fun i => Ideal.mul_mem_left _ _ (hz i)
  have he_eq : ∀ i, 1 ≤ i → i ≤ n →
      algebraMap A B (e i) = algebraMap A B (f ^ M * f ^ k) ^ i * c i := by
    intro i hi1 hin
    have h1 : M + k ≤ (M + k) * i := Nat.le_mul_of_pos_right _ hi1
    have h2 : m i ≤ (M + k) * i := by have := hmM i hin; omega
    show algebraMap A B (f ^ ((M + k) * i - m i) * z i) = _
    have h3 : (f ^ M * f ^ k) ^ i = f ^ ((M + k) * i - m i) * f ^ m i := by
      rw [← pow_add, ← pow_add, ← pow_mul, Nat.sub_add_cancel h2]
    rw [map_mul, ← hm i, ← map_pow, h3, map_mul]
    ring
  set σ := f ^ M * f ^ k with hσ
  have hsc := mul_pow_add_sum_eq_pow_mul (algebraMap A B σ) y n c
  rw [he, mul_zero] at hsc
  have hσy : algebraMap A B σ * y = algebraMap A B (f ^ M * x) := by
    rw [hσ, map_mul, map_mul, mul_assoc, mul_comm (algebraMap A B (f ^ k)) y, hyx]
  set w := f ^ M * x with hw
  set E := w ^ n + ∑ i ∈ Finset.range n, e (n - i) * w ^ i with hE
  have hE0 : algebraMap A B E = 0 := by
    rw [← hsc, hE, map_add, map_sum, map_pow, ← hσy]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow, ← hσy, he_eq (n - i) (by omega) (by omega)]
  obtain ⟨⟨_, L, rfl⟩, hL⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) B E).1 hE0
  have hLn : (f ^ L) ^ n * E = 0 := by
    rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), pow_succ, mul_assoc]
    simp only [hL, mul_zero]
  have hz0 : IsIntegralOverIdeal I (f ^ L * w) := by
    refine ⟨n, fun i => (f ^ L) ^ i * e i, fun i => Ideal.mul_mem_left _ _ (he_mem i), ?_⟩
    show (f ^ L * w) ^ n + ∑ i ∈ Finset.range n, ((f ^ L) ^ (n - i) * e (n - i)) * (f ^ L * w) ^ i = 0
    rw [mul_pow_add_sum_eq_pow_mul, ← hE]
    exact hLn
  have hz0' : f ^ L * w ∈ integralClosureIdeal I := (mem_integralClosureIdeal_iff I _).2 hz0
  have hu : IsUnit (algebraMap A B (f ^ L * σ)) :=
    IsLocalization.map_units B (⟨f ^ L * σ, L + M + k, by rw [hσ]; ring⟩ : Submonoid.powers f)
  have hy' : y * algebraMap A B (f ^ L * σ) = algebraMap A B (f ^ L * w) := by
    rw [map_mul, map_mul (algebraMap A B) (f ^ L) w, ← hσy]; ring
  have hyeq : y = algebraMap A B (f ^ L * w) * ↑hu.unit⁻¹ := by
    rw [← hy', mul_assoc, IsUnit.mul_val_inv, mul_one]
  rw [hyeq]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hz0')

def integralClosurePow {X : Scheme.{u}} (I : X.IdealSheafData) (d : ℕ) : X.IdealSheafData where
  ideal U := integralClosureIdeal (I.ideal U ^ d)
  map_ideal_basicOpen U f := by
    have e : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom = algebraMap _ _ := rfl
    have inst := U.2.isLocalization_basicOpen f
    have h2 := I.map_ideal_basicOpen U f
    rw [e] at h2
    rw [e, map_integralClosureIdeal_of_isLocalizationAway f, Ideal.map_pow, h2]
    rfl

theorem integralClosurePow_ideal {X : Scheme.{u}} (I : X.IdealSheafData) (d : ℕ) (U : X.affineOpens) :
    (integralClosurePow I d).ideal U = integralClosureIdeal (I.ideal U ^ d) := rfl

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
