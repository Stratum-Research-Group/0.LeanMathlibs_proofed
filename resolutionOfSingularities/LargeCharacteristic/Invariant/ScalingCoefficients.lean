import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.Invariant.Defs

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries

variable {σ : Type*} [Fintype σ]

theorem scalingCoefficients_isParameters {k K : Type*} [Field k] [Field K] (j : k →+* K)
    (a : σ → K) (ha : ∀ s, a s ≠ 0) {Y : σ → MvPowerSeries σ k} (hY : IsParameters Y) :
    IsParameters (fun s => rescale a (MvPowerSeries.map j (Y s))) := by
  classical
  refine ⟨fun s => ?_, ?_⟩
  · rw [mem_seriesMaximalIdeal, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_map,
      coeff_zero_eq_constantCoeff_apply, mem_seriesMaximalIdeal.1 (hY.mem_maximalIdeal s), map_zero,
      mul_zero]
  · let A : Matrix σ σ k := Matrix.of fun s t => linearPart (Y s) t
    have hA : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.1 hY.linearIndependent
    have hA' : IsUnit (j.mapMatrix A) := by
      rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det A).1 hA).map j
    have hD : IsUnit (Matrix.diagonal a) :=
      Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun s => (ha s).isUnit)
    have hrows : (fun s => linearPart (rescale a (MvPowerSeries.map j (Y s)))) =
        fun s => (j.mapMatrix A * Matrix.diagonal a) s := by
      funext s t
      rw [Matrix.mul_diagonal]
      simp only [linearPart, coeff_rescale, coeff_map, Finsupp.prod_single_index, pow_one, pow_zero,
        A, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      ring
    rw [hrows]
    exact Matrix.linearIndependent_rows_iff_isUnit.2 (hA'.mul hD)

theorem scalingCoefficients_map_mem_ideal {k K : Type*} [Field k] [Field K]
    (φ : MvPowerSeries σ k →+* MvPowerSeries σ K) (v : Centre σ k) (v' : Centre σ K)
    (hY : v'.Y = fun s => φ (v.Y s)) (hw : v'.w = v.w) {r : ℝ} {g : MvPowerSeries σ k}
    (hg : g ∈ v.ideal r) : φ g ∈ v'.ideal r := by
  have hle : v.ideal r ≤ (v'.ideal r).comap φ := by
    rw [Centre.ideal, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    have hm : φ (familyMonomial v.Y b) = familyMonomial v'.Y b := by
      simp only [familyMonomial, map_prod, map_pow, hY]
    show φ (familyMonomial v.Y b) ∈ v'.ideal r
    rw [hm]
    exact v'.familyMonomial_mem_ideal (by rw [hw]; exact hb)
  exact hle hg

theorem scalingCoefficients_single_one (k : Type*) [Field k] :
    (HahnSeries.single 1 1 : LaurentSeries k) =
      algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X :=
  (HahnSeries.ofPowerSeries_X).symm

end LargeCharacteristic

namespace LargeCharacteristic

open MvPowerSeries

variable {σ : Type*} [Fintype σ]

theorem scalingCoefficients_io_eq {p n : ℕ} (S : LimitLemma.Setting p n) (h : ∀ i, S.xi i = 0) :
    S.io = MvPowerSeries.map (algebraMap (PowerSeries S.k) S.K') := by
  refine S.isExpansion_eq S.io_isExpansion ⟨fun a => ?_, fun i => ?_, fun g e => ?_⟩
  · exact MvPowerSeries.map_C _ a
  · rw [MvPowerSeries.map_X, h i, map_zero, zero_add]
  · rw [coeff_map]
    exact isIntegral_algebraMap

private theorem scalingCoefficients_weight_mul (w : σ → ℝ) (d : σ → ℕ) (N : ℕ)
    (hd : ∀ s, (N : ℝ) * w s = d s) (b : σ →₀ ℕ) :
    (N : ℝ) * exponentWeight w b = ((∑ s, b s * d s : ℕ) : ℝ) := by
  simp only [exponentWeight, Finset.mul_sum, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hd s]
  ring

theorem scalingCoefficients_le_of_mem {k : Type*} [Field k] (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (d : σ → ℕ) (N : ℕ) (hN : 0 < N) (hd : ∀ s, (N : ℝ) * w s = d s) (j : ℕ)
    {a : MvPowerSeries σ k} (ha : a ∈ (Centre.standard w hw).ideal ((j : ℝ) / N)) :
    ∀ b, coeff b a ≠ 0 → j ≤ ∑ s, b s * d s := by
  intro b hb
  have h1 := ((Centre.standard (k := k) w hw).mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl) _
    a).1 ha b hb
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 := scalingCoefficients_weight_mul w d N hd b
  have h3 : (j : ℝ) ≤ ((∑ s, b s * d s : ℕ) : ℝ) := by
    rw [div_le_iff₀ hN'] at h1
    change (j : ℝ) ≤ exponentWeight w b * N at h1
    linarith
  exact_mod_cast h3

theorem scalingCoefficients_lift_map {k : Type*} [Field k] (d : σ → ℕ) (j : ℕ)
    (a : MvPowerSeries σ k) (ha : ∀ b, coeff b a ≠ 0 → j ≤ ∑ s, b s * d s)
    (L : MvPowerSeries σ (PowerSeries k))
    (hL : ∀ b, coeff b L = PowerSeries.monomial (∑ s, b s * d s - j) (coeff b a)) :
    MvPowerSeries.map (algebraMap (PowerSeries k) (LaurentSeries k)) L =
      C (((HahnSeries.single 1 1 : LaurentSeries k) ^ j)⁻¹) *
        rescale (fun s => (HahnSeries.single 1 1 : LaurentSeries k) ^ d s)
          (MvPowerSeries.map (algebraMap k (LaurentSeries k)) a) := by
  refine MvPowerSeries.ext fun b => ?_
  have hx : (HahnSeries.single 1 1 : LaurentSeries k) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hprod : (b.prod fun s m => ((HahnSeries.single 1 1 : LaurentSeries k) ^ d s) ^ m) =
      (HahnSeries.single 1 1 : LaurentSeries k) ^ (∑ s, b s * d s) := by
    rw [Finsupp.prod_fintype _ _ (fun s => pow_zero _)]
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  rw [coeff_map, coeff_C_mul, coeff_rescale, coeff_map, hprod, hL]
  by_cases h0 : coeff b a = 0
  · simp [h0]
  have hj := ha b h0
  rw [show (HahnSeries.single 1 1 : LaurentSeries k) ^ (∑ s, b s * d s) =
      (HahnSeries.single 1 1 : LaurentSeries k) ^ j *
        (HahnSeries.single 1 1 : LaurentSeries k) ^ (∑ s, b s * d s - j) by
      rw [← pow_add, Nat.add_sub_cancel' hj],
    ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hx), scalingCoefficients_single_one,
    ← map_pow]
  have hC : algebraMap k (LaurentSeries k) (coeff b a) =
      algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.C (coeff b a)) := by
    rfl
  rw [hC, ← map_mul]
  congr 1
  ext m
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow, PowerSeries.coeff_monomial]
  split_ifs <;> simp

theorem scalingCoefficients_lift_red {k : Type*} [Field k] (w : σ → ℝ) (d : σ → ℕ) (N : ℕ)
    (hN : 0 < N) (hd : ∀ s, (N : ℝ) * w s = d s) (j : ℕ) (a : MvPowerSeries σ k)
    (ha : ∀ b, coeff b a ≠ 0 → j ≤ ∑ s, b s * d s)
    (L : MvPowerSeries σ (PowerSeries k))
    (hL : ∀ b, coeff b L = PowerSeries.monomial (∑ s, b s * d s - j) (coeff b a)) :
    MvPowerSeries.map (PowerSeries.constantCoeff (R := k)) L =
      MonicSystem.weightedPart w ((j : ℝ) / N) a := by
  refine MvPowerSeries.ext fun b => ?_
  rw [coeff_map, hL]
  show PowerSeries.constantCoeff _ =
    (if exponentWeight w b = (j : ℝ) / N then coeff b a else 0)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial]
  by_cases h0 : coeff b a = 0
  · simp [h0]
  have hj := ha b h0
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 := scalingCoefficients_weight_mul w d N hd b
  have hiff : (0 = ∑ s, b s * d s - j) ↔ exponentWeight w b = (j : ℝ) / N := by
    rw [eq_div_iff hN', mul_comm, h2]
    constructor
    · intro h
      have : ∑ s, b s * d s = j := by omega
      rw [this]
    · intro h
      have : ∑ s, b s * d s = j := by exact_mod_cast h
      omega
  by_cases hc : 0 = ∑ s, b s * d s - j
  · rw [if_pos hc, if_pos (hiff.1 hc)]
  · rw [if_neg hc, if_neg (fun h => hc (hiff.2 h))]

end LargeCharacteristic

end
