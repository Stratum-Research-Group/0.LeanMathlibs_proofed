import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TeichmullerLift
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

section
variable {A : Type*} [CommRing A] {H : Type*} [Field H] {ℓ : H → A} {p : ℕ} {n : ℕ} {u : Fin n → H}
  {e : H → (Fin n → Fin p) → H} {π : A →+* H} {ν Nn : A → ℝ≥0} {vH : Valuation H ℝ≥0} {ϑ c : ℝ≥0}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] {σ : A →+* F}
  [CharP A p] [Fact p.Prime] [CharP H p] [CharP F p]

theorem nnnorm_sub_le_max (a b : F) : ‖a - b‖₊ ≤ max ‖a‖₊ ‖b‖₊ := by
  rw [sub_eq_add_neg, ← nnnorm_neg b]; exact IsUltrametricDist.nnnorm_add_le_max _ _

theorem TeichmullerLimitData.teichmullerLift_basisMonomial_mul_pow (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (K : Fin n → Fin p) (a : H) :
    teichmullerLift ℓ p u e σ (basisMonomial u K * a ^ p) = σ (monomialProd p (ℓ ∘ u) K) * teichmullerLift ℓ p u e σ a ^ p := by
  rw [J.teichmullerLift_eq_sum, pBasisCoeff_basisMonomial_mul_pow J.T.he J.huniq, Finset.sum_eq_single K (fun I _ hI => by
      rw [Pi.single_eq_of_ne hI, J.teichmullerLift_zero, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ K) h), Pi.single_eq_same]

theorem eq_zero_of_self_improving_bound {X : Type*} {f M : X → ℝ≥0} {C B0 : ℝ≥0} (hr : C * B0 ^ (p - 1) < 1)
    (hstep : ∀ B, B ≤ B0 → (∀ x, f x ≤ B * M x) → ∀ x, f x ≤ C * B ^ p * M x)
    (h0 : ∀ x, f x ≤ B0 * M x) (x : X) : f x = 0 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  set r := C * B0 ^ (p - 1) with hrdef
  have key : ∀ k : ℕ, ∀ x, f x ≤ B0 * r ^ k * M x := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hB : B0 * r ^ k ≤ B0 := mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hr.le)
      intro x
      refine (hstep _ hB ih x).trans (mul_le_mul' ?_ le_rfl)
      have hp : p = (p - 1) + 1 := (Nat.sub_add_cancel hp1).symm
      calc C * (B0 * r ^ k) ^ p = C * (B0 * r ^ k) ^ (p - 1) * (B0 * r ^ k) := by
            conv_lhs => rw [hp, pow_succ]
            ring
        _ ≤ C * B0 ^ (p - 1) * (B0 * r ^ k) :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hB _)) le_rfl
        _ = B0 * r ^ (k + 1) := by rw [pow_succ]; ring
  have ht : Tendsto (fun k : ℕ => B0 * r ^ k * M x) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one zero_le hr).const_mul B0
    simpa using this.mul_const (M x)
  exact le_antisymm (ge_of_tendsto' ht fun k => key k x) zero_le

theorem TeichmullerLimitData.teichmullerLift_add (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y z : H) :
    teichmullerLift ℓ p u e σ (y + z) = teichmullerLift ℓ p u e σ y + teichmullerLift ℓ p u e σ z := by
  set D : H → H → F := fun y z => teichmullerLift ℓ p u e σ (y + z) - teichmullerLift ℓ p u e σ y - teichmullerLift ℓ p u e σ z with hD
  have hstep : ∀ y z, D y z = ∑ I, σ (monomialProd p (ℓ ∘ u) I) * D (e y I) (e z I) ^ p := by
    intro y z
    simp only [hD]
    rw [J.teichmullerLift_eq_sum (y + z), J.teichmullerLift_eq_sum y, J.teichmullerLift_eq_sum z, pBasisCoeff_add J.T.he J.huniq, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [Pi.add_apply, sub_pow_char]; ring
  have hbase : ∀ y z, ‖D y z‖₊ ≤ ϑ * c * max (vH y) (vH z) := by
    intro y z
    have e1 : D y z = (teichmullerLift ℓ p u e σ (y + z) - σ (ℓ (y + z))) - (teichmullerLift ℓ p u e σ y - σ (ℓ y)) -
        (teichmullerLift ℓ p u e σ z - σ (ℓ z)) + σ (ℓ (y + z) - ℓ y - ℓ z) := by
      simp only [hD, map_sub]; ring
    have hm : vH (y + z) ≤ max (vH y) (vH z) := (vH).map_add y z
    have hg : π (ℓ (y + z) - ℓ y - ℓ z) = 0 := by simp [J.T.hπ]
    have h4 : ‖σ (ℓ (y + z) - ℓ y - ℓ z)‖₊ ≤ ϑ * c * max (vH y) (vH z) := by
      refine (J.hσ _).trans ((J.T.hker _ hg).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul' le_rfl ?_
      refine (J.T.hN.sub_le_max _ _).trans (max_le ((J.T.hN.sub_le_max _ _).trans (max_le ?_ ?_)) ?_)
      · exact (J.T.hNℓ _).trans (hm.trans (le_mul_of_one_le_left zero_le J.T.hc))
      · exact (J.T.hNℓ _).trans ((le_max_left _ _).trans (le_mul_of_one_le_left zero_le J.T.hc))
      · exact (J.T.hNℓ _).trans ((le_max_right _ _).trans (le_mul_of_one_le_left zero_le J.T.hc))
    rw [e1]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ h4)
    refine (nnnorm_sub_le_max _ _).trans (max_le ((nnnorm_sub_le_max _ _).trans (max_le ?_ ?_)) ?_)
    · exact (J.nnnorm_teichmullerLift_sub_le _).trans (mul_le_mul' le_rfl hm)
    · exact (J.nnnorm_teichmullerLift_sub_le _).trans (mul_le_mul' le_rfl (le_max_left _ _))
    · exact (J.nnnorm_teichmullerLift_sub_le _).trans (mul_le_mul' le_rfl (le_max_right _ _))
  have hfin : ∀ y z, ‖D y z‖₊ = 0 := by
    intro y z
    refine eq_zero_of_self_improving_bound (p := p) (f := fun x : H × H => ‖D x.1 x.2‖₊)
      (M := fun x : H × H => max (vH x.1) (vH x.2)) J.mul_mul_pow_pred_lt_one (fun B _ hB => ?_)
      (fun x => hbase x.1 x.2) (y, z)
    rintro ⟨y, z⟩
    simp only
    rw [hstep]
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun I _ => ?_
    rw [nnnorm_mul, nnnorm_pow]
    have h1 := (J.hσ _).trans (monomialProd_le_valuation_basisMonomial (u := u) J.T.hν vH J.T.hνℓ I)
    have h2 := hB (e y I, e z I)
    simp only at h2
    refine (mul_le_mul' h1 (pow_le_pow_left₀ zero_le h2 p)).trans ?_
    have hy := J.T.hbd y I
    have hz := J.T.hbd z I
    rw [map_mul, map_pow] at hy hz
    rcases max_choice (vH (e y I)) (vH (e z I)) with hm | hm <;> rw [hm, mul_pow]
    · calc vH (basisMonomial u I) * (B ^ p * vH (e y I) ^ p) = B ^ p * (vH (basisMonomial u I) * vH (e y I) ^ p) := by ring
        _ ≤ B ^ p * (c * vH y) := mul_le_mul' le_rfl hy
        _ ≤ c * B ^ p * max (vH y) (vH z) := by
          rw [show B ^ p * (c * vH y) = c * B ^ p * vH y by ring]
          exact mul_le_mul' le_rfl (le_max_left _ _)
    · calc vH (basisMonomial u I) * (B ^ p * vH (e z I) ^ p) = B ^ p * (vH (basisMonomial u I) * vH (e z I) ^ p) := by ring
        _ ≤ B ^ p * (c * vH z) := mul_le_mul' le_rfl hz
        _ ≤ c * B ^ p * max (vH y) (vH z) := by
          rw [show B ^ p * (c * vH z) = c * B ^ p * vH z by ring]
          exact mul_le_mul' le_rfl (le_max_right _ _)
  have := nnnorm_eq_zero.1 (hfin y z)
  simp only [hD] at this
  linear_combination this

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
