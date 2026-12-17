import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete

open IsLocalRing

theorem smodEq_pow_smul_top_iff {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) (x y : R) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]

theorem isAdicComplete_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (I : Ideal A) [h : IsAdicComplete I A] : IsAdicComplete (I.map (e : A →+* B)) B := by
  have key : ∀ (n : ℕ) (x : B), x ∈ (I.map (e : A →+* B)) ^ n ↔ e.symm x ∈ I ^ n := by
    intro n x
    rw [← Ideal.map_pow, Ideal.map_comap_of_equiv, Ideal.mem_comap]
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · have : e.symm x = 0 := IsHausdorff.haus' (I := I) _ (fun n => by
      have h := hx n
      rw [smodEq_pow_smul_top_iff, sub_zero] at h ⊢
      rw [← key]
      exact h)
    simpa using congrArg e this
  · obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun n => e.symm (f n)) (fun {m n} hmn => by
      rw [smodEq_pow_smul_top_iff, ← map_sub, ← key, ← smodEq_pow_smul_top_iff]
      exact hf hmn)
    refine ⟨e L, fun n => ?_⟩
    rw [smodEq_pow_smul_top_iff, key, map_sub, RingEquiv.symm_apply_apply, ← smodEq_pow_smul_top_iff]
    exact hL n

theorem map_maximalIdeal_ringEquiv {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (e : A ≃+* B) : (maximalIdeal A).map (e : A →+* B) = maximalIdeal B :=
  IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)

theorem isAdicComplete_maximalIdeal_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (e : A ≃+* B) [IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal B) B := by
  have := isAdicComplete_map_ringEquiv e (maximalIdeal A)
  rwa [map_maximalIdeal_ringEquiv] at this

section

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem powerSeries_mem_maximalIdeal_iff (f : PowerSeries R) :
    f ∈ maximalIdeal (PowerSeries R) ↔ PowerSeries.constantCoeff f ∈ maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    PowerSeries.isUnit_iff_constantCoeff]

theorem coeff_mem_maximalIdeal_pow_of_mem_pow (n : ℕ) (f : PowerSeries R) (hf : f ∈ maximalIdeal (PowerSeries R) ^ n) :
    ∀ i, PowerSeries.coeff i f ∈ maximalIdeal R ^ (n - i) := by
  induction n generalizing f with
  | zero => intro i; simp
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb i
      rw [PowerSeries.coeff_mul]
      refine Ideal.sum_mem _ (fun q hq => ?_)
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hb0 : PowerSeries.constantCoeff b ∈ maximalIdeal R := (powerSeries_mem_maximalIdeal_iff b).1 hb
      rcases Nat.eq_zero_or_pos q.2 with h2 | h2
      · have h1 : q.1 = i := by omega
        have : PowerSeries.coeff q.1 a * PowerSeries.coeff q.2 b ∈ maximalIdeal R ^ (n - i + 1) := by
          rw [pow_succ]
          refine Ideal.mul_mem_mul ?_ ?_
          · rw [← h1]; exact ih a ha q.1
          · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hb0
        exact Ideal.pow_le_pow_right (by omega) this
      · exact Ideal.pow_le_pow_right (by omega) (Ideal.mul_mem_right _ _ (ih a ha q.1))
    · intro x y hx hy i
      rw [map_add]
      exact Ideal.add_mem _ (hx i) (hy i)

theorem C_mem_maximalIdeal_pow {c : R} {k : ℕ} (hc : c ∈ maximalIdeal R ^ k) :
    PowerSeries.C c ∈ maximalIdeal (PowerSeries R) ^ k := by
  have hle : (maximalIdeal R).map (PowerSeries.C (R := R)) ≤ maximalIdeal (PowerSeries R) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, powerSeries_mem_maximalIdeal_iff]
    simpa using hx
  have : PowerSeries.C c ∈ ((maximalIdeal R).map (PowerSeries.C (R := R))) ^ k := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hc
  exact Ideal.pow_right_mono hle k this

theorem X_mem_maximalIdeal : (PowerSeries.X : PowerSeries R) ∈ maximalIdeal (PowerSeries R) := by
  rw [powerSeries_mem_maximalIdeal_iff]
  simp

theorem mem_maximalIdeal_pow_of_coeff_mem (n : ℕ) (f : PowerSeries R)
    (hf : ∀ i, PowerSeries.coeff i f ∈ maximalIdeal R ^ (n - i)) :
    f ∈ maximalIdeal (PowerSeries R) ^ n := by
  have hsplit : f = (∑ i ∈ Finset.range n, PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i) +
      PowerSeries.X ^ n * PowerSeries.mk (fun j => PowerSeries.coeff (j + n) f) := by
    ext j
    rw [map_add, map_sum]
    simp_rw [PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_X_pow_mul']
    rcases lt_or_ge j n with hj | hj
    · rw [Finset.sum_eq_single j (fun b _ hb => if_neg (Ne.symm hb))
        (fun h => absurd (Finset.mem_range.2 hj) h), if_pos rfl, if_neg (by omega), add_zero]
    · rw [Finset.sum_eq_zero (fun b hb => if_neg (by rw [Finset.mem_range] at hb; omega)), if_pos hj,
        zero_add, PowerSeries.coeff_mk, Nat.sub_add_cancel hj]
  rw [hsplit]
  refine Ideal.add_mem _ (Ideal.sum_mem _ (fun i hi => ?_))
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow X_mem_maximalIdeal n))
  rw [Finset.mem_range] at hi
  have : maximalIdeal (PowerSeries R) ^ (n - i) * maximalIdeal (PowerSeries R) ^ i ≤
      maximalIdeal (PowerSeries R) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hi.le]
  exact this (Ideal.mul_mem_mul (C_mem_maximalIdeal_pow (hf i)) (Ideal.pow_mem_pow X_mem_maximalIdeal i))

theorem isAdicComplete_maximalIdeal_powerSeries [hR : IsAdicComplete (maximalIdeal R) R] :
    IsAdicComplete (maximalIdeal (PowerSeries R)) (PowerSeries R) := by
  refine { haus' := fun f hf => ?_, prec' := fun F hF => ?_ }
  · ext i
    rw [map_zero]
    refine IsHausdorff.haus' (I := maximalIdeal R) _ (fun k => ?_)
    rw [smodEq_pow_smul_top_iff, sub_zero]
    have h := hf (k + i)
    rw [smodEq_pow_smul_top_iff, sub_zero] at h
    simpa using coeff_mem_maximalIdeal_pow_of_mem_pow _ f h i
  · have hL : ∀ i, ∃ L : R, ∀ k, PowerSeries.coeff i (F (k + i)) ≡ L
        [SMOD (maximalIdeal R ^ k • ⊤ : Submodule R R)] :=
      fun i => IsPrecomplete.prec' (I := maximalIdeal R) (fun k => PowerSeries.coeff i (F (k + i)))
        (fun {m n} hmn => by
          have h := hF (show m + i ≤ n + i by omega)
          rw [smodEq_pow_smul_top_iff] at h ⊢
          rw [← map_sub]
          simpa using coeff_mem_maximalIdeal_pow_of_mem_pow _ _ h i)
    choose L hL using hL
    refine ⟨PowerSeries.mk L, fun n => ?_⟩
    rw [smodEq_pow_smul_top_iff]
    refine mem_maximalIdeal_pow_of_coeff_mem n _ (fun i => ?_)
    rw [map_sub, PowerSeries.coeff_mk]
    rcases le_or_gt i n with hi | hi
    · have h := hL i (n - i)
      rw [smodEq_pow_smul_top_iff, Nat.sub_add_cancel hi] at h
      exact h
    · rw [show n - i = 0 by omega, pow_zero, Ideal.one_eq_top]
      trivial

end

theorem isAdicComplete_maximalIdeal_mvPowerSeries {R : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (n : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) R)) (MvPowerSeries (Fin n) R) := by
  induction n with
  | zero =>
    exact isAdicComplete_maximalIdeal_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingEquiv.symm
  | succ n ih =>
    have := ih
    have := isAdicComplete_maximalIdeal_powerSeries (R := MvPowerSeries (Fin n) R)
    exact isAdicComplete_maximalIdeal_of_ringEquiv (MvPowerSeries.finSuccEquiv R n).toRingEquiv.symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete
