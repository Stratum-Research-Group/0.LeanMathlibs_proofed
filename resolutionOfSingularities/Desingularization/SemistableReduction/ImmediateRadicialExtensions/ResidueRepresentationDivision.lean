import Desingularization.SemistableReduction.ImmediateRadicialExtensions.NearBoundedDegreeCombination
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}
variable {p : ℕ} [Fact p.Prime] [CharP M p]

omit [IsUltrametricDist M] in
lemma sum_mul_sub_pow_prime_pow {N c : ℕ} (α : Fin N → ℕ → Fin c → M) (d : ℕ) (x y : Fin N → M) (b : Fin c) :
    ∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * (x l - y l) ^ p ^ i =
      ∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * x l ^ p ^ i -
        ∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * y l ^ p ^ i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_pow_char_pow, mul_sub]

omit [CharP M p] in
lemma norm_sum_mul_pow_prime_pow_le {N c : ℕ} (α : Fin N → ℕ → Fin c → M) (hα : ∀ l i b, ‖α l i b‖ ≤ 1) (d : ℕ)
    (x : Fin N → M) {A : ℝ} (hA : 1 ≤ A) (hx : ∀ l, ‖x l‖ ≤ A) (b : Fin c) :
    ‖∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * x l ^ p ^ i‖ ≤ A ^ p ^ d := by
  have h0 : 0 ≤ A ^ p ^ d := by positivity
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0
  intro l _
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0
  intro i hi
  rw [norm_mul, norm_pow]
  have hp : p ^ i ≤ p ^ d :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by simpa [Nat.lt_succ_iff] using hi)
  calc ‖α l i b‖ * ‖x l‖ ^ p ^ i ≤ 1 * A ^ p ^ i :=
        mul_le_mul (hα l i b) (pow_le_pow_left₀ (norm_nonneg _) (hx l) _) (by positivity) zero_le_one
    _ ≤ A ^ p ^ d := by rw [one_mul]; exact pow_le_pow_right₀ hA hp

lemma IsGaussNormPoint.exists_representsResidues_div_of_isNearBoundedDegreeCombination (H : IsGaussNormPoint K' s) (hβ : IsDenseOrthonormalFamily K' K1 s β) {h : MvPolynomial (Fin e) K'}
    (hh : ‖aeval s h‖ = 1) {δ k v : ℕ} {x : M} {B : ℝ} (hB : 1 ≤ B) (hxB : ‖x‖ ≤ B)
    (ϖ : K') (hϖ : ‖(ϖ : M)‖ = B) (hnear : IsNearBoundedDegreeCombination K' s β h δ k v x) :
    ∃ z : Fin r → MvPolynomial (Fin e) (residueField K'), (∀ j, (z j).totalDegree ≤ k * δ + v) ∧
      RepresentsResidues K' s β (x / ϖ) (fun j => toResidueFunctionField K' e (z j) / toResidueFunctionField K' e (reduceCoeffs K' h) ^ k) := by
  obtain ⟨Y, hY, hn⟩ := hnear
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB
  have hsum : ‖∑ j, β j * Y j‖ ≤ B := by
    rw [show ∑ j, β j * Y j = x - (x - ∑ j, β j * Y j) by ring]
    exact (norm_sub_le_max _ _).trans (max_le hxB (hn.le.trans hB))
  choose Z hdeg hZ using hY
  have hhk : ‖aeval s (h ^ k)‖ = 1 := by rw [map_pow, norm_pow, hh, one_pow]
  have hYj : ∀ j, ‖Y j‖ ≤ B := fun j =>
    (norm_le_norm_sum_of_isUnitDenominatorFraction hβ H Y (fun j => ⟨Z j, h ^ k, hhk, by rw [hZ j, map_pow]⟩) j).trans hsum
  have hϖ0 : (ϖ : M) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hϖ
    linarith
  set Z' : Fin r → MvPolynomial (Fin e) K' := fun j => C ϖ⁻¹ * Z j with hZ'd
  have hev : ∀ j, aeval s (Z' j) = (ϖ : M)⁻¹ * aeval s (Z j) := fun j => by
    rw [hZ'd, map_mul, aeval_C]; rfl
  have hYn : ∀ j, ‖aeval s (Z j)‖ = ‖Y j‖ := fun j => by
    rw [hZ j, norm_div, norm_pow, hh, one_pow, div_one]
  have hI : ∀ j, HasIntegralCoeffs K' (Z' j) := fun j => H.hasIntegralCoeffs_of_norm_aeval_le_one _ (by
    rw [hev, norm_mul, norm_inv, hϖ, hYn, inv_mul_le_iff₀ hB0, mul_one]; exact hYj j)
  have hIh : HasIntegralCoeffs K' h := ((H.norm_aeval_eq_one_iff h).1 hh).1
  set σ : Fin r → M := fun j => aeval s (Z' j) / aeval s (h ^ k) with hσd
  have hσ : ∀ j, IsIntegralUnitDenominatorFraction K' s (σ j) := fun j => ⟨Z' j, h ^ k, hI j, hhk, rfl⟩
  have hρ : ∀ j, reduceFraction K' s (σ j) = toResidueFunctionField K' e (reduceCoeffs K' (Z' j)) / toResidueFunctionField K' e (reduceCoeffs K' h) ^ k :=
    fun j => by rw [H.reduceFraction_eq_div (hI j) hhk rfl, reduceCoeffs_pow K' hIh, map_pow]
  refine ⟨fun j => reduceCoeffs K' (Z' j), fun j => ?_, ?_⟩
  · refine (totalDegree_reduceCoeffs_le K' _).trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C, zero_add]
    exact hdeg j
  · have base := representsResidues_sum_mul_reduceFraction (β := β) hσ
    have hf : (fun j => reduceFraction K' s (σ j)) =
        fun j => toResidueFunctionField K' e (reduceCoeffs K' (Z' j)) / toResidueFunctionField K' e (reduceCoeffs K' h) ^ k := funext hρ
    rw [hf] at base
    refine representsResidues_of_norm_sub_lt_one base ?_
    have hσY : ∀ j, σ j = Y j / ϖ := fun j => by
      rw [hσd]; simp only; rw [hev, hZ j, map_pow]; field_simp
    have : x / ϖ - ∑ j, β j * σ j = (x - ∑ j, β j * Y j) / ϖ := by
      rw [sub_div, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hσY, mul_div_assoc]
    rw [this, norm_div, hϖ, div_lt_one hB0]
    exact lt_of_lt_of_le hn hB

lemma IsGaussNormPoint.representsResidues_sum_mul_pow_div_pow (H : IsGaussNormPoint K' s) {N c d : ℕ} (α : Fin N → ℕ → Fin c → M)
    (hα : ∀ l i b, ‖α l i b‖ ≤ 1) (γd : Fin c → Fin N → Fin r → Fin r → M)
    (hγd : ∀ b l i' j, IsIntegralUnitDenominatorFraction K' s (γd b l i' j))
    (hγda : ∀ b l i', ‖α l d b * β i' ^ p ^ d - ∑ j, β j * γd b l i' j‖ < 1)
    (X : Fin N → M) {A : ℝ} (hA : 1 < A) (hX : ∀ l, ‖X l‖ ≤ A) (ϖ : M) (hϖ : ‖ϖ‖ = A)
    (y : Fin N → Fin r → ResidueFunctionField K' e) (hy : ∀ l, RepresentsResidues K' s β (X l / ϖ) (y l)) (b : Fin c) :
    RepresentsResidues K' s β ((∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * X l ^ p ^ i) / ϖ ^ p ^ d)
      (fun j => ∑ l, ∑ i', reduceFraction K' s (γd b l i' j) * y l i' ^ p ^ d) := by
  have top := H.representsResidues_sum_mul_pow_prime_pow d (fun l => α l d b) (fun l => hα l d b) (γd b) (hγd b) (hγda b)
    (fun l => X l / ϖ) y hy
  refine representsResidues_of_norm_sub_lt_one top ?_
  have hA0 : 0 < A := lt_trans one_pos hA
  have hϖ0 : ϖ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hϖ
    linarith
  have : (∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * X l ^ p ^ i) / ϖ ^ p ^ d -
      ∑ l, α l d b * (X l / ϖ) ^ p ^ d =
      ∑ l, ∑ i ∈ Finset.range d, α l i b * X l ^ p ^ i / ϖ ^ p ^ d := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_range_succ, div_pow, add_div, Finset.sum_div]
    have : α l d b * X l ^ p ^ d / ϖ ^ p ^ d = α l d b * (X l ^ p ^ d / ϖ ^ p ^ d) := by ring
    rw [this]
    ring
  rw [this]
  apply norm_sum_lt_one
  intro l _
  apply norm_sum_lt_one
  intro i hi
  rw [Finset.mem_range] at hi
  have hp : p ^ i < p ^ d := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hi
  rw [norm_div, norm_mul, norm_pow, norm_pow, hϖ, div_lt_one (by positivity)]
  calc ‖α l i b‖ * ‖X l‖ ^ p ^ i ≤ 1 * A ^ p ^ i :=
        mul_le_mul (hα l i b) (pow_le_pow_left₀ (norm_nonneg _) (hX l) _) (by positivity) zero_le_one
    _ < A ^ p ^ d := by rw [one_mul]; exact pow_lt_pow_right₀ hA hp

end Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints
