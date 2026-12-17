import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TeichmullerApproximation
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

section
variable {H : Type*} [Field H] {p : ℕ} [Fact p.Prime] [CharP H p] {n : ℕ} {u : Fin n → H}
  {e : H → (Fin n → Fin p) → H}

theorem pBasisCoeff_add (he : ∀ y, y = ∑ I, basisMonomial u I * e y I ^ p)
    (hu : ∀ a : (Fin n → Fin p) → H, ∑ I, basisMonomial u I * a I ^ p = 0 → a = 0) (y z : H) :
    e (y + z) = e y + e z := by
  have := hu (fun I => e (y + z) I - e y I - e z I) (by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [← he, ← he, ← he]; ring)
  funext I; have := congrFun this I; simp only [Pi.zero_apply] at this
  rw [Pi.add_apply]; linear_combination this

theorem pBasisCoeff_basisMonomial_mul_pow (he : ∀ y, y = ∑ I, basisMonomial u I * e y I ^ p)
    (hu : ∀ a : (Fin n → Fin p) → H, ∑ I, basisMonomial u I * a I ^ p = 0 → a = 0) (K : Fin n → Fin p) (a : H) :
    e (basisMonomial u K * a ^ p) = Pi.single K a := by
  have hs : ∑ I, basisMonomial u I * (Pi.single K a : (Fin n → Fin p) → H) I ^ p = basisMonomial u K * a ^ p := by
    rw [Finset.sum_eq_single K (fun I _ hI => by
      rw [Pi.single_eq_of_ne hI, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ K) h), Pi.single_eq_same]
  have := hu (fun I => e (basisMonomial u K * a ^ p) I - (Pi.single K a : (Fin n → Fin p) → H) I) (by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [← he, hs, sub_self])
  funext I; have := congrFun this I; simp only [Pi.zero_apply] at this
  exact sub_eq_zero.1 this

theorem pBasisCoeff_zero (he : ∀ y, y = ∑ I, basisMonomial u I * e y I ^ p)
    (hu : ∀ a : (Fin n → Fin p) → H, ∑ I, basisMonomial u I * a I ^ p = 0 → a = 0) : e 0 = 0 :=
  hu _ (he 0).symm

end

section
variable {A : Type*} [CommRing A] {H : Type*} [Field H] {ℓ : H → A} {p : ℕ} {n : ℕ} {u : Fin n → H}
  {e : H → (Fin n → Fin p) → H} {π : A →+* H} {ν Nn : A → ℝ≥0} {vH : Valuation H ℝ≥0} {ϑ c : ℝ≥0}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] {σ : A →+* F}

structure TeichmullerLimitData (ℓ : H → A) (p : ℕ) (u : Fin n → H) (e : H → (Fin n → Fin p) → H) (π : A →+* H)
    (ν Nn : A → ℝ≥0) (vH : Valuation H ℝ≥0) (ϑ c : ℝ≥0) (σ : A →+* F) : Prop where
  T : TeichmullerData ℓ p u e π ν Nn vH ϑ c
  hσ : ∀ a, ‖σ a‖₊ ≤ ν a
  hσℓ : ∀ y, ‖σ (ℓ y)‖₊ = vH y
  h0 : ℓ 0 = 0
  h1 : ℓ 1 = 1
  huniq : ∀ a : (Fin n → Fin p) → H, ∑ I, basisMonomial u I * a I ^ p = 0 → a = 0
  hr2 : c ^ 2 * (ϑ * c) ^ (p - 1) < 1
  hϑc : ϑ * c < 1

variable (ℓ p u e σ) in
noncomputable def teichmullerLift (y : H) : F := limUnder atTop (fun N => σ (teichmullerApprox ℓ p u e N y))

variable [CharP A p] [Fact p.Prime] [CharP H p]

theorem TeichmullerLimitData.mul_mul_pow_pred_lt_one (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) : c * (ϑ * c) ^ (p - 1) < 1 :=
  lt_of_le_of_lt (mul_le_mul' (by nlinarith [J.T.hc] : c ≤ c ^ 2) le_rfl) J.hr2

theorem TeichmullerLimitData.cauchySeq_teichmullerApprox (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y : H) :
    CauchySeq (fun N => σ (teichmullerApprox ℓ p u e N y)) := by
  refine cauchySeq_of_le_geometric ((c * (ϑ * c) ^ (p - 1) : ℝ≥0) : ℝ) ((ϑ * c * vH y : ℝ≥0) : ℝ)
    (by exact_mod_cast J.mul_mul_pow_pred_lt_one) fun N => ?_
  rw [dist_eq_norm, norm_sub_rev, ← map_sub, ← coe_nnnorm]
  have := (J.hσ _).trans (J.T.teichmullerApprox_succ_sub_le N y)
  calc ((‖σ (teichmullerApprox ℓ p u e (N + 1) y - teichmullerApprox ℓ p u e N y)‖₊ : ℝ≥0) : ℝ)
      ≤ ((ϑ * c * (c * (ϑ * c) ^ (p - 1)) ^ N * vH y : ℝ≥0) : ℝ) := by exact_mod_cast this
    _ = _ := by push_cast; ring

theorem TeichmullerLimitData.tendsto_teichmullerApprox (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y : H) :
    Tendsto (fun N => σ (teichmullerApprox ℓ p u e N y)) atTop (𝓝 (teichmullerLift ℓ p u e σ y)) :=
  (J.cauchySeq_teichmullerApprox y).tendsto_limUnder

theorem TeichmullerLimitData.teichmullerLift_eq_sum (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y : H) :
    teichmullerLift ℓ p u e σ y = ∑ I, σ (monomialProd p (ℓ ∘ u) I) * teichmullerLift ℓ p u e σ (e y I) ^ p := by
  have h1 := (J.tendsto_teichmullerApprox y).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N => σ (teichmullerApprox ℓ p u e (N + 1) y)) atTop
      (𝓝 (∑ I, σ (monomialProd p (ℓ ∘ u) I) * teichmullerLift ℓ p u e σ (e y I) ^ p)) := by
    simp only [teichmullerApprox_succ, map_sum, map_mul, map_pow]
    exact tendsto_finsetSum _ fun I _ => ((J.tendsto_teichmullerApprox _).pow p).const_mul _
  exact tendsto_nhds_unique h1 h2

theorem TeichmullerLimitData.nnnorm_teichmullerLift_sub_le (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y : H) :
    ‖teichmullerLift ℓ p u e σ y - σ (ℓ y)‖₊ ≤ ϑ * c * vH y :=
  le_of_tendsto' ((J.tendsto_teichmullerApprox y).sub_const _).nnnorm fun N => by
    rw [← map_sub]; exact (J.hσ _).trans (J.T.teichmullerApprox_sub_apply_le N y)

theorem TeichmullerLimitData.teichmullerApprox_zero (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (N : ℕ) : teichmullerApprox ℓ p u e N 0 = 0 := by
  induction N with
  | zero => exact J.h0
  | succ N ih =>
    rw [teichmullerApprox_succ, pBasisCoeff_zero J.T.he J.huniq]
    simp [ih, zero_pow (Fact.out : p.Prime).ne_zero]

theorem TeichmullerLimitData.teichmullerLift_zero (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) : teichmullerLift ℓ p u e σ 0 = 0 := by
  have := J.tendsto_teichmullerApprox 0
  simp only [J.teichmullerApprox_zero, map_zero] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

theorem TeichmullerLimitData.nnnorm_teichmullerLift (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y : H) : ‖teichmullerLift ℓ p u e σ y‖₊ = vH y := by
  by_cases hy : y = 0
  · rw [hy, J.teichmullerLift_zero, nnnorm_zero, map_zero]
  have hpos : 0 < vH y := by rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 hy
  have hlt : ‖teichmullerLift ℓ p u e σ y - σ (ℓ y)‖₊ < ‖σ (ℓ y)‖₊ := by
    rw [J.hσℓ]
    exact lt_of_le_of_lt (J.nnnorm_teichmullerLift_sub_le y) (by
      calc ϑ * c * vH y < 1 * vH y := mul_lt_mul_of_pos_right J.hϑc hpos
        _ = vH y := one_mul _)
  have := IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, J.hσℓ] at this
  exact this

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
