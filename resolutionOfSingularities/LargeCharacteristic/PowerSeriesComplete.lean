import Mathlib

noncomputable section

namespace LargeCharacteristic

namespace PowerSeriesComplete

open IsLocalRing MvPowerSeries

theorem map_maximalIdeal {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    (e : A ≃+* B) : (maximalIdeal A).map e = maximalIdeal B := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff] at *
    exact fun hu => hx ((isUnit_map_iff e x).1 hu)
  · intro y hy
    have h1 : e.symm y ∈ maximalIdeal A := by
      rw [mem_maximalIdeal, mem_nonunits_iff] at *
      exact fun hu => hy (by simpa using hu.map e)
    simpa using Ideal.mem_map_of_mem e h1

def powerSeriesMapEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    PowerSeries A ≃+* PowerSeries B where
  toFun := PowerSeries.map (e : A →+* B)
  invFun := PowerSeries.map (e.symm : B →+* A)
  left_inv f := by
    ext n
    simp [PowerSeries.coeff_map]
  right_inv f := by
    ext n
    simp [PowerSeries.coeff_map]
  map_mul' := map_mul _
  map_add' := map_add _

def emptyEquiv (A : Type*) [CommRing A] : MvPowerSeries (Fin 0) A ≃+* A where
  toFun := constantCoeff
  invFun := C
  left_inv g := by
    ext d
    have hd : d = 0 := Subsingleton.elim _ _
    subst hd
    simp
  right_inv a := by simp
  map_mul' := map_mul _
  map_add' := map_add _

variable (k : Type*) [Field k]

def liftEquiv : (n : ℕ) → MvPowerSeries (Fin n) (PowerSeries k) ≃+* MvPowerSeries (Fin (n + 1)) k
  | 0 =>
    (emptyEquiv (PowerSeries k)).trans
      ((MvPowerSeries.finSuccEquiv k 0).toRingEquiv.trans
        (powerSeriesMapEquiv (emptyEquiv k))).symm
  | n + 1 =>
    ((RingEquivClass.toRingEquiv (MvPowerSeries.finSuccEquiv (PowerSeries k) n)).trans
      (powerSeriesMapEquiv (liftEquiv n))).trans
      (MvPowerSeries.finSuccEquiv k (n + 1)).toRingEquiv.symm

variable {k}

def peel {m : ℕ} (j : Fin m) (g : MvPowerSeries (Fin m) k) : MvPowerSeries (Fin m) k :=
  fun d => if ∀ i, i < j → d i = 0 then coeff (d + Finsupp.single j 1) g else 0

theorem eq_sum_X_mul_peel {m : ℕ} (g : MvPowerSeries (Fin m) k) (hg : constantCoeff g = 0) :
    g = ∑ j, X j * peel j g := by
  classical
  ext d
  rw [map_sum]
  have hterm : ∀ j : Fin m, coeff d (X j * peel j g) =
      if Finsupp.single j 1 ≤ d ∧ ∀ i, i < j → d i = 0 then coeff d g else 0 := by
    intro j
    rw [X, coeff_monomial_mul, one_mul]
    by_cases hj : Finsupp.single j 1 ≤ d
    · have hsub : ∀ i, i < j → (d - Finsupp.single j 1 : Fin m →₀ ℕ) i = d i := fun i hi => by
        rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (fun h => (ne_of_lt hi) h.symm),
          Nat.sub_zero]
      rw [if_pos hj]
      show (if ∀ i, i < j → (d - Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 then
        coeff (d - Finsupp.single j 1 + Finsupp.single j 1) g else 0) = _
      rw [tsub_add_cancel_of_le hj]
      by_cases hl : ∀ i, i < j → d i = 0
      · rw [if_pos (fun i hi => (hsub i hi).trans (hl i hi)), if_pos ⟨hj, hl⟩]
      · rw [if_neg (fun (h : ∀ i, i < j → (d - Finsupp.single j 1 : Fin m →₀ ℕ) i = 0) =>
            hl fun i hi => (hsub i hi).symm.trans (h i hi)), if_neg (fun h => hl h.2)]
    · rw [if_neg hj, if_neg (fun h => hj h.1)]
  simp only [hterm]
  by_cases hd : d = 0
  · subst hd
    rw [coeff_zero_eq_constantCoeff_apply, hg, Finset.sum_eq_zero]
    intro j _
    rw [if_neg]
    rintro ⟨h, -⟩
    have h' := Finsupp.single_le_iff.1 h
    simp at h'
  · have hne : d.support.Nonempty := Finsupp.support_nonempty_iff.2 hd
    have hj0 : d (d.support.min' hne) ≠ 0 := Finsupp.mem_support_iff.1 (d.support.min'_mem hne)
    have hlow : ∀ i, i < d.support.min' hne → d i = 0 := fun i hi => by
      by_contra h
      exact absurd (d.support.min'_le i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
    rw [Finset.sum_eq_single (d.support.min' hne)]
    · rw [if_pos ⟨Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj0), hlow⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have hjd : d j ≠ 0 := Nat.one_le_iff_ne_zero.1 (Finsupp.single_le_iff.1 h1)
      have hle : d.support.min' hne ≤ j := d.support.min'_le j (Finsupp.mem_support_iff.2 hjd)
      exact hj0 (h2 _ (lt_of_le_of_ne hle (Ne.symm hj)))
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem maximalIdeal_eq_span (m : ℕ) :
    maximalIdeal (MvPowerSeries (Fin m) k) = Ideal.span (Set.range X) := by
  apply le_antisymm
  · intro g hg
    have h0 : constantCoeff g = 0 := by
      rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff] at hg
      by_contra h
      exact hg (Ne.isUnit h)
    rw [eq_sum_X_mul_peel g h0]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      constantCoeff_X]
    exact not_isUnit_zero

instance isAdicComplete_fin (m : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin m) k)) (MvPowerSeries (Fin m) k) := by
  rw [maximalIdeal_eq_span]
  infer_instance

instance isAdicComplete_powerSeries (n : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) (PowerSeries k)))
      (MvPowerSeries (Fin n) (PowerSeries k)) := by
  rw [← map_maximalIdeal (liftEquiv k n).symm]
  exact (IsAdicComplete.congr_ringEquiv _ (liftEquiv k n).symm).2 inferInstance

end PowerSeriesComplete

end LargeCharacteristic

end
