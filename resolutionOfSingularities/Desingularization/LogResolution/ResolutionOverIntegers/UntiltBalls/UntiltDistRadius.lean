import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

namespace VariableTruncation

open Classical in
noncomputable def truncVarsBelow {n : ℕ} {R : Type*} [CommRing R] (h : MvPowerSeries (Fin n) R) (i : ℕ) :
    MvPowerSeries (Fin n) R :=
  fun m => if ∀ j : Fin n, (j : ℕ) < i → m j = 0 then MvPowerSeries.coeff m h else 0

theorem coeff_truncVarsBelow {n : ℕ} {R : Type*} [CommRing R] (h : MvPowerSeries (Fin n) R) (i : ℕ)
    (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m (truncVarsBelow h i) =
      if ∀ j : Fin n, (j : ℕ) < i → m j = 0 then MvPowerSeries.coeff m h else 0 := by
  classical
  unfold truncVarsBelow
  rfl

theorem truncVarsBelow_zero {n : ℕ} {R : Type*} [CommRing R] (h : MvPowerSeries (Fin n) R) :
    truncVarsBelow h 0 = h := by
  classical
  ext m
  rw [coeff_truncVarsBelow]
  simp

theorem truncVarsBelow_eq_C_constantCoeff {n : ℕ} {R : Type*} [CommRing R] (h : MvPowerSeries (Fin n) R) :
    truncVarsBelow h n = MvPowerSeries.C (MvPowerSeries.constantCoeff h) := by
  classical
  ext m
  rw [coeff_truncVarsBelow, MvPowerSeries.coeff_C]
  by_cases hm : m = 0
  · subst hm
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · have : ¬ ∀ j : Fin n, (j : ℕ) < n → m j = 0 := by
      intro H
      exact hm (Finsupp.ext fun j => by simpa using H j j.isLt)
    rw [if_neg this, if_neg hm]

theorem X_dvd_truncVarsBelow_sub_succ {n : ℕ} {R : Type*} [CommRing R] (h : MvPowerSeries (Fin n) R) (i : ℕ)
    (hi : i < n) : (MvPowerSeries.X (⟨i, hi⟩ : Fin n)) ∣ truncVarsBelow h i - truncVarsBelow h (i + 1) := by
  classical
  rw [MvPowerSeries.X_dvd_iff]
  intro m hm
  rw [map_sub, coeff_truncVarsBelow, coeff_truncVarsBelow]
  have hiff : (∀ j : Fin n, (j : ℕ) < i → m j = 0) ↔ (∀ j : Fin n, (j : ℕ) < i + 1 → m j = 0) := by
    constructor
    · intro H j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · exact H j hj
      · have : j = ⟨i, hi⟩ := Fin.ext hj
        rw [this]; exact hm
    · intro H j hj
      exact H j (Nat.lt_succ_of_lt hj)
  by_cases H : ∀ j : Fin n, (j : ℕ) < i → m j = 0
  · rw [if_pos H, if_pos (hiff.mp H), sub_self]
  · rw [if_neg H, if_neg (fun H' => H (hiff.mpr H')), sub_self]

end VariableTruncation

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

namespace VariableTruncation

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_sum_le (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ)
    {ι : Type*} (s : Finset ι) (f : ι → WittVector p O) (r : ℝ≥0)
    (hf : ∀ i ∈ s, untiltNorm V ξ (f i) ≤ r) :
    untiltNorm V ξ (∑ i ∈ s, f i) ≤ r := by
  classical
  obtain ⟨-, -, hadd, -, hzero, -⟩ := hN ξ hξ
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, (hzero 0).mpr (Ideal.zero_mem _)]
    exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (hadd _ _).trans (max_le (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

theorem sub_eq_sum_range_truncVarsBelow {n : ℕ} (h : MvPowerSeries (Fin n) (WittVector p O))
    (ψ ψ₀ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    ψ h - ψ₀ h = ∑ i ∈ Finset.range n,
      ((ψ (truncVarsBelow h i) - ψ₀ (truncVarsBelow h i)) - (ψ (truncVarsBelow h (i + 1)) - ψ₀ (truncVarsBelow h (i + 1)))) := by
  rw [Finset.sum_range_sub' (fun i => ψ (truncVarsBelow h i) - ψ₀ (truncVarsBelow h i)) n]
  simp only [truncVarsBelow_zero, truncVarsBelow_eq_C_constantCoeff]
  have hC : ∀ a : WittVector p O,
      (MvPowerSeries.C a : MvPowerSeries (Fin n) (WittVector p O)) = algebraMap (WittVector p O) _ a := by
    intro a
    rw [MvPowerSeries.algebraMap_apply]
    rfl
  rw [hC, AlgHom.commutes, AlgHom.commutes, sub_self, sub_zero]

theorem untiltNorm_truncVarsBelow_diff_le_ballRadius (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {n : ℕ}
    (h : MvPowerSeries (Fin n) (WittVector p O)) (ε : Fin n → O)
    (ψ ψ₀ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V ε ψ) (hψ₀ : IsOpenUnitBallPoint V 0 ψ₀) (i : ℕ) (hi : i < n) :
    untiltNorm V ξ ((ψ (truncVarsBelow h i) - ψ₀ (truncVarsBelow h i)) - (ψ (truncVarsBelow h (i + 1)) - ψ₀ (truncVarsBelow h (i + 1))))
      ≤ ballRadius V ε := by
  obtain ⟨hT, hmul, -, -, -, hle1, -⟩ := hN ξ hξ
  obtain ⟨g, hg⟩ := X_dvd_truncVarsBelow_sub_succ h i hi
  have heq : (ψ (truncVarsBelow h i) - ψ₀ (truncVarsBelow h i)) - (ψ (truncVarsBelow h (i + 1)) - ψ₀ (truncVarsBelow h (i + 1)))
      = WittVector.teichmuller p (ε ⟨i, hi⟩) * ψ g := by
    have e1 : ψ (truncVarsBelow h i) - ψ (truncVarsBelow h (i + 1)) = WittVector.teichmuller p (ε ⟨i, hi⟩) * ψ g := by
      rw [← map_sub, hg, map_mul, hψ.2]
    have e0 : ψ₀ (truncVarsBelow h i) - ψ₀ (truncVarsBelow h (i + 1)) = 0 := by
      rw [← map_sub, hg, map_mul, hψ₀.2]
      simp [WittVector.teichmuller_zero]
    linear_combination e1 - e0
  rw [heq, hmul, hT]
  calc V.v (ε ⟨i, hi⟩) * untiltNorm V ξ (ψ g) ≤ V.v (ε ⟨i, hi⟩) * 1 := by
        gcongr; exact hle1 _
    _ = V.v (ε ⟨i, hi⟩) := mul_one _
    _ ≤ ballRadius V ε := Finset.le_sup (f := fun j => V.v (ε j)) (Finset.mem_univ _)

end VariableTruncation

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltDistLeMulRadius_of_untiltNormIsValuation (V : PerfectCompleteValuation p O) (n : ℕ) (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V) :
    UntiltDistLeMulRadius V n := by
  intro π₀ h ε ψ ψ₀ hπ hψ hψ₀
  have hΦ : ∀ χ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
      χ (distinguishedPowerSeries π₀ h) = (p : WittVector p O) - WittVector.teichmuller p π₀ * χ h := by
    intro χ
    simp only [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have hξ : IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := by
    rw [hΦ ψ]; exact hD π₀ (ψ h) hπ
  obtain ⟨hT, hmul, -, -, -, -, hcong, -⟩ := hN _ hξ
  have h1 : untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ₀ (distinguishedPowerSeries π₀ h)) =
      untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (WittVector.teichmuller p π₀ * (ψ h - ψ₀ h)) := by
    apply hcong
    have : ψ₀ (distinguishedPowerSeries π₀ h) - WittVector.teichmuller p π₀ * (ψ h - ψ₀ h) = ψ (distinguishedPowerSeries π₀ h) := by
      rw [hΦ ψ, hΦ ψ₀]; ring
    rw [this]
    exact Ideal.mem_span_singleton_self _
  rw [h1, hmul, hT]
  gcongr
  rw [VariableTruncation.sub_eq_sum_range_truncVarsBelow]
  exact VariableTruncation.untiltNorm_sum_le V hN hξ _ _ _ fun i hi =>
    VariableTruncation.untiltNorm_truncVarsBelow_diff_le_ballRadius V hN hξ h ε ψ ψ₀ hψ hψ₀ i (Finset.mem_range.mp hi)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
