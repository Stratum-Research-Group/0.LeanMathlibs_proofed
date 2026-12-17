import Mathlib
import Foliation.CodimOne.Local.DerivationExponentialFlow

universe u v w

namespace Foliation.AllRanks.Local.Slicing

open MvPowerSeries CodimOne.Local

variable {k : Type u} [Field k] [CharZero k] {K : Type v} [Field K] [Algebra k K] {σ : Type w} [Fintype σ]

theorem mvPowerSeries_derivation_finset_sum_apply {ι : Type*} (s : Finset ι) (Y : ι → Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K))
    (f : MvPowerSeries σ K) : (∑ i ∈ s, Y i) f = ∑ i ∈ s, Y i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem mvPowerSeries_derivation_lie_smul (D Y : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) (a : MvPowerSeries σ K) :
    ⁅D, a • Y⁆ = D a • Y + a • ⁅D, Y⁆ := by
  ext f
  simp only [Derivation.commutator_apply, Derivation.smul_apply, Derivation.add_apply, smul_eq_mul,
    Derivation.leibniz]
  ring

noncomputable def negPowDivFactorial (t : MvPowerSeries σ K) (j : ℕ) : MvPowerSeries σ K := C ((Nat.factorial j : K)⁻¹) * (-t) ^ j

theorem negPowDivFactorial_zero (t : MvPowerSeries σ K) : negPowDivFactorial t 0 = 1 := by
  simp [negPowDivFactorial]

theorem negPowDivFactorial_mem_varsIdeal_pow {t : MvPowerSeries σ K} (ht : t ∈ varsIdeal σ K) (j : ℕ) : negPowDivFactorial t j ∈ varsIdeal σ K ^ j :=
  Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (neg_mem ht) j)

theorem derivation_negPowDivFactorial_succ (D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) {t : MvPowerSeries σ K} (hD : D t = 1)
    (j : ℕ) : D (negPowDivFactorial t (j + 1)) = - negPowDivFactorial t j := by
  unfold negPowDivFactorial
  rw [derivation_C_inv_factorial_mul D, Derivation.leibniz_pow, map_neg, hD]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
  have h : (C ((Nat.factorial (j + 1) : K)⁻¹) : MvPowerSeries σ K) * ((j + 1 : ℕ) : MvPowerSeries σ K) =
      C ((Nat.factorial j : K)⁻¹) := by
    rw [← map_natCast (C (σ := σ) (R := K)), ← map_mul]
    congr 1
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    have h2 : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm (((j + 1 : ℕ) : K))⁻¹, _root_.mul_assoc, inv_mul_cancel₀ h2,
      _root_.mul_one]
  calc C ((Nat.factorial (j + 1) : K)⁻¹) * (((j + 1 : ℕ) : MvPowerSeries σ K) * ((-t) ^ j * -1))
      = (C ((Nat.factorial (j + 1) : K)⁻¹) * ((j + 1 : ℕ) : MvPowerSeries σ K)) * ((-t) ^ j * -1) := by ring
    _ = _ := by rw [h]; ring

theorem negPowDivFactorial_succ_eq_mul (t : MvPowerSeries σ K) (j : ℕ) :
    negPowDivFactorial t (j + 1) = t * (-(C ((Nat.factorial (j + 1) : K)⁻¹) * (-t) ^ j)) := by
  unfold negPowDivFactorial; ring

section Flat

variable (D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) {m : ℕ}
  (B : Fin m → Fin m → MvPowerSeries σ K)

noncomputable def flatSectionCoeffMatrix : ℕ → Matrix (Fin m) (Fin m) (MvPowerSeries σ K)
  | 0 => 1
  | j + 1 => fun i l => D (flatSectionCoeffMatrix j i l) + ∑ p, B p i * flatSectionCoeffMatrix j p l

theorem flatSectionCoeffMatrix_succ (j : ℕ) (i l : Fin m) : flatSectionCoeffMatrix D B (j + 1) i l = D (flatSectionCoeffMatrix D B j i l) + ∑ p, B p i * flatSectionCoeffMatrix D B j p l := rfl

noncomputable def flatSectionMatrix (t : MvPowerSeries σ K) : Matrix (Fin m) (Fin m) (MvPowerSeries σ K) :=
  fun i l => adicSeriesSum (fun j => negPowDivFactorial t j * flatSectionCoeffMatrix D B j i l)

variable {D B} {t : MvPowerSeries σ K}

theorem negPowDivFactorial_mul_flatSectionCoeffMatrix_mem (ht : t ∈ varsIdeal σ K) (i l : Fin m) (j : ℕ) : negPowDivFactorial t j * flatSectionCoeffMatrix D B j i l ∈ varsIdeal σ K ^ j :=
  Ideal.mul_mem_right _ _ (negPowDivFactorial_mem_varsIdeal_pow ht j)

theorem flatSectionCoeffMatrix_sum_range_telescope (hD : D t = 1) (i l : Fin m) : ∀ J : ℕ,
    ∑ j ∈ Finset.range (J + 1), (D (negPowDivFactorial t j * flatSectionCoeffMatrix D B j i l) + ∑ p, B p i * (negPowDivFactorial t j * flatSectionCoeffMatrix D B j p l)) =
      negPowDivFactorial t J * flatSectionCoeffMatrix D B (J + 1) i l := by
  intro J
  induction J with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, negPowDivFactorial_zero, _root_.one_mul, flatSectionCoeffMatrix_succ]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, Derivation.leibniz, derivation_negPowDivFactorial_succ D hD, flatSectionCoeffMatrix_succ D B (J + 1)]
    simp only [smul_eq_mul]
    have : ∑ p, B p i * (negPowDivFactorial t (J + 1) * flatSectionCoeffMatrix D B (J + 1) p l) = negPowDivFactorial t (J + 1) * ∑ p, B p i * flatSectionCoeffMatrix D B (J + 1) p l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
    rw [this]; ring

theorem derivation_flatSectionMatrix_add_sum_eq_zero (ht : t ∈ varsIdeal σ K) (hD : D t = 1) (i l : Fin m) :
    D (flatSectionMatrix D B t i l) + ∑ p, B p i * flatSectionMatrix D B t p l = 0 := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  rw [sub_zero]
  set P : Fin m → MvPowerSeries σ K := fun p => ∑ j ∈ Finset.range (N + 1), negPowDivFactorial t j * flatSectionCoeffMatrix D B j p l with hPdef
  have h1 : ∀ p, flatSectionMatrix D B t p l - P p ∈ varsIdeal σ K ^ (N + 1) := fun p => adicSeriesSum_sub_partialSum_mem _ (negPowDivFactorial_mul_flatSectionCoeffMatrix_mem ht p l) (N + 1)
  have h2 : D (flatSectionMatrix D B t i l - P i) ∈ varsIdeal σ K ^ N := CodimOne.PowerSeries.derivationMapsPowSuccToPow k _ D _ _ _ (h1 i)
  have h3 : ∑ p, B p i * (flatSectionMatrix D B t p l - P p) ∈ varsIdeal σ K ^ N :=
    Ideal.sum_mem _ fun p _ => Ideal.mul_mem_left _ _ (varsIdeal_pow_antitone (Nat.le_succ N) (h1 p))
  have h4 : D (P i) + ∑ p, B p i * P p = negPowDivFactorial t N * flatSectionCoeffMatrix D B (N + 1) i l := by
    rw [← flatSectionCoeffMatrix_sum_range_telescope hD i l N, hPdef]
    simp only [map_sum, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
  have h5 : negPowDivFactorial t N * flatSectionCoeffMatrix D B (N + 1) i l ∈ varsIdeal σ K ^ N := Ideal.mul_mem_right _ _ (negPowDivFactorial_mem_varsIdeal_pow ht N)
  have e : D (flatSectionMatrix D B t i l) + ∑ p, B p i * flatSectionMatrix D B t p l =
      D (flatSectionMatrix D B t i l - P i) + ∑ p, B p i * (flatSectionMatrix D B t p l - P p) + (D (P i) + ∑ p, B p i * P p) := by
    rw [map_sub]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e, h4]
  exact add_mem (add_mem h2 h3) h5

theorem flatSectionMatrix_sub_one_mem_span (ht : t ∈ varsIdeal σ K) (i l : Fin m) :
    flatSectionMatrix D B t i l - (1 : Matrix (Fin m) (Fin m) (MvPowerSeries σ K)) i l ∈ Ideal.span {t} := by
  have hs := adicSeriesSum_eq_add_shift (fun j => negPowDivFactorial t j * flatSectionCoeffMatrix D B j i l) (negPowDivFactorial_mul_flatSectionCoeffMatrix_mem ht i l)
  have h0 : negPowDivFactorial t 0 * flatSectionCoeffMatrix D B 0 i l = (1 : Matrix (Fin m) (Fin m) (MvPowerSeries σ K)) i l := by
    rw [negPowDivFactorial_zero, _root_.one_mul]; rfl
  have hb : ∀ j, (-(C ((Nat.factorial (j + 1) : K)⁻¹) * (-t) ^ j)) * flatSectionCoeffMatrix D B (j + 1) i l ∈ varsIdeal σ K ^ j := fun j =>
    Ideal.mul_mem_right _ _ (neg_mem (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (neg_mem ht) j)))
  have e2 : (fun j => negPowDivFactorial t (j + 1) * flatSectionCoeffMatrix D B (j + 1) i l) =
      fun j => t * ((-(C ((Nat.factorial (j + 1) : K)⁻¹) * (-t) ^ j)) * flatSectionCoeffMatrix D B (j + 1) i l) := by
    funext j; rw [negPowDivFactorial_succ_eq_mul]; ring
  have hm := adicSeriesSum_mul_left t _ hb
  show adicSeriesSum (fun j => negPowDivFactorial t j * flatSectionCoeffMatrix D B j i l) - _ ∈ _
  rw [hs, h0, add_sub_cancel_left]
  rw [e2, hm]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self t)

theorem isUnit_det_flatSectionMatrix (ht : t ∈ varsIdeal σ K) : IsUnit (flatSectionMatrix D B t).det := by
  classical
  let f : MvPowerSeries σ K →+* MvPowerSeries σ K ⧸ Ideal.span {t} := Ideal.Quotient.mk _
  have hmap : f.mapMatrix (flatSectionMatrix D B t) = 1 := by
    ext i l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    have h := flatSectionMatrix_sub_one_mem_span (D := D) (B := B) ht i l
    rw [← Ideal.Quotient.eq] at h
    rw [h]
    by_cases hil : i = l
    · subst hil; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hil]
  have hdet : f (flatSectionMatrix D B t).det = 1 := by rw [RingHom.map_det, hmap, Matrix.det_one]
  have hsub : (flatSectionMatrix D B t).det - 1 ∈ Ideal.span {t} := by
    rw [← Ideal.Quotient.eq]; rw [map_one]; exact hdet
  have hsubm : (flatSectionMatrix D B t).det - 1 ∈ varsIdeal σ K := (Ideal.span_singleton_le_iff_mem _).mpr ht hsub
  rw [isUnit_iff_constantCoeff]
  have hc : constantCoeff ((flatSectionMatrix D B t).det - 1) = 0 := by
    have h1 : (flatSectionMatrix D B t).det - 1 ∈ varsIdeal σ K ^ 1 := by rw [pow_one]; exact hsubm
    have := (mem_varsIdeal_pow_iff 1 _).mp h1 0 (by simp)
    rwa [coeff_zero_eq_constantCoeff_apply] at this
  rw [map_sub, map_one, sub_eq_zero] at hc
  rw [hc]; exact isUnit_one

end Flat

theorem mem_span_flat_derivations_of_lie_mem_span {D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)} {t : MvPowerSeries σ K}
    (ht : t ∈ varsIdeal σ K) (hD : D t = 1) {m : ℕ} (Θ : Fin m → Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hst : ∀ i, ⁅D, Θ i⁆ ∈ Submodule.span (MvPowerSeries σ K) (Set.range Θ)) (l : Fin m) :
    Θ l ∈ Submodule.span (MvPowerSeries σ K)
        {Y | Y ∈ Submodule.span (MvPowerSeries σ K) (Set.range Θ) ∧ ⁅D, Y⁆ = 0} ∧
      ∃ Y, Y ∈ Submodule.span (MvPowerSeries σ K) (Set.range Θ) ∧ ⁅D, Y⁆ = 0 ∧
        ∀ f, Y f - Θ l f ∈ Ideal.span {t} := by
  classical
  have hB : ∀ p, ∃ c : Fin m → MvPowerSeries σ K, ∑ i, c i • Θ i = ⁅D, Θ p⁆ := fun p =>
    (Submodule.mem_span_range_iff_exists_fun _).mp (hst p)
  choose B hB using hB
  set S := flatSectionMatrix D B t with hSdef
  let Y : Fin m → Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K) := fun q => ∑ p, S p q • Θ p
  have hYspan : ∀ q, Y q ∈ Submodule.span (MvPowerSeries σ K) (Set.range Θ) := fun q =>
    Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have hYflat : ∀ q, ⁅D, Y q⁆ = 0 := by
    intro q
    simp only [Y, lie_sum, mvPowerSeries_derivation_lie_smul, ← hB, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun p i => (S p q * B p i) • Θ i)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_smul, ← add_smul]
    have := derivation_flatSectionMatrix_add_sum_eq_zero (D := D) (B := B) ht hD i q
    rw [← hSdef] at this
    have e : D (S i q) + ∑ p, S p q * B p i = D (S i q) + ∑ p, B p i * S p q := by
      congr 1; exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [e, this, zero_smul]
  have hu : IsUnit S.det := isUnit_det_flatSectionMatrix ht
  have hinv : Θ l = ∑ q, S⁻¹ q l • Y q := by
    simp only [Y, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ p, ∑ q, (S⁻¹ q l * S p q) • Θ p = (S * S⁻¹) p l • Θ p := by
      intro p
      rw [← Finset.sum_smul, Matrix.mul_apply]
      congr 1; exact Finset.sum_congr rfl fun q _ => mul_comm _ _
    simp only [this, Matrix.mul_nonsing_inv S hu, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨?_, Y l, hYspan l, hYflat l, fun f => ?_⟩
  · rw [hinv]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨hYspan q, hYflat q⟩)
  · have e : Y l f - Θ l f = ∑ p, (S p l - (1 : Matrix (Fin m) (Fin m) (MvPowerSeries σ K)) p l) * Θ p f := by
      simp only [Y, mvPowerSeries_derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Matrix.one_apply, ite_mul, _root_.one_mul, MulZeroClass.zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e]
    exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_right _ _ (flatSectionMatrix_sub_one_mem_span ht p l)

end Foliation.AllRanks.Local.Slicing
