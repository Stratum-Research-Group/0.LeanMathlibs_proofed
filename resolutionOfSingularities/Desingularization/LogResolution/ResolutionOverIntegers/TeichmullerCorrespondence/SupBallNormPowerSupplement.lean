import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.BallPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedPolynomialBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupBallNormPower
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PolynomialGaussNormSup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupBallNormPowerSupplement
open scoped TensorProduct
section
open NNReal
universe u w

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.max_v_eq_of_v_sub_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {a b : O} {T : ℝ≥0} (h : V.v (a - b) ≤ T) :
    max (V.v a) T = max (V.v b) T := by
  have h' : V.v (b - a) ≤ T := by rwa [← neg_sub, Valuation.map_neg]
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    calc V.v a = V.v (b + (a - b)) := by ring_nf
      _ ≤ max (V.v b) (V.v (a - b)) := V.v.map_add _ _
      _ ≤ max (V.v b) T := max_le_max le_rfl h
  · refine max_le ?_ (le_max_right _ _)
    calc V.v b = V.v (a + (b - a)) := by ring_nf
      _ ≤ max (V.v a) (V.v (b - a)) := V.v.map_add _ _
      _ ≤ max (V.v a) T := max_le_max le_rfl h'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.v_eval_le_of_forall_v_coeff_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (g : MvPolynomial (Fin n) O) (M : ℝ≥0)
    (hM : ∀ I ∈ g.support, V.v (g.coeff I) ≤ M) (β : Fin n → O) :
    V.v (MvPolynomial.eval β g) ≤ M := by
  rw [MvPolynomial.eval_eq]
  refine V.v.map_sum_le fun I hI => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le (by
    rw [map_prod]
    exact Finset.prod_le_one' fun i _ => by
      rw [map_pow]; exact pow_le_one₀ zero_le (V.le_one _))).trans (hM I hI)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.v_coeff_le_of_forall_v_eval_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (g : MvPolynomial (Fin n) O) (b : ℝ≥0)
    (hb : ∀ β : Fin n → O, V.v (MvPolynomial.eval β g) ≤ b) (I : Fin n →₀ ℕ) :
    V.v (g.coeff I) ≤ b := by
  by_cases h1 : 1 ≤ b
  · exact (V.le_one _).trans h1
  push Not at h1
  obtain ⟨a, ha⟩ : ∃ a : O, V.v a = b := by
    by_cases h0 : b = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact V.exists_val b (pos_iff_ne_zero.mpr h0) h1.le
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.polynomialGaussNormLeSup V n g a 1 (fun ε _ => by rw [ha]; exact hb ε) I
  rwa [map_one, one_pow, mul_one, ha] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial_ne_zero_and_v_lt_one_and_pow_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type w} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (γ : Fin n → ℕ) (hγ1 : ∀ i ∈ C.xs, 1 ≤ γ i) (hγ0 : ∀ i ∉ C.xs, γ i = 0) (τ : S →+* O)
    (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ) :
    τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ) ≠ 0 ∧ V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) < 1 ∧ V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) ^ (∑ i, C.α i) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) := by
  set f : Fin n → ℝ≥0 := fun i => V.v (τ (C.coord i)) with hf
  have hv : V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) = ∏ i, f i ^ γ i := by simp [f, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial, map_prod, map_pow]
  have hx : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) = ∏ i, f i ^ C.α i := by simp [f, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]
  have hle : ∀ i ∈ C.xs, V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) ≤ f i := by
    intro i hi
    rw [hv]
    calc ∏ j, f j ^ γ j ≤ f i ^ γ i := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          exact mul_le_of_le_one_right zero_le
            (Finset.prod_le_one' fun j _ => pow_le_one₀ zero_le (V.le_one _))
      _ ≤ f i := pow_le_of_le_one zero_le (V.le_one _) (by have := hγ1 i hi; omega)
  have hne : ∀ i ∈ C.xs, f i ≠ 0 := by
    intro i hi h
    apply ht.1
    apply V.eq_zero
    rw [hx]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [h]; exact zero_pow (by have := C.α_pos i hi; omega))
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have h' : V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) ≠ 0 := by
      rw [hv]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      by_cases hi : i ∈ C.xs
      · exact pow_ne_zero _ (hne i hi)
      · rw [hγ0 i hi, pow_zero]; exact one_ne_zero
    rw [h, map_zero] at h'; exact h' rfl
  · by_contra hge
    push Not at hge
    apply (not_lt.2 (le_of_eq _)) ht.2
    rw [hx]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    by_cases hi : i ∈ C.xs
    · rw [show f i = 1 from le_antisymm (V.le_one _) (hge.trans (hle i hi)), one_pow]
    · rw [C.α_zero i hi, pow_zero]
  · rw [hx, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun i _ => ?_
    by_cases hi : i ∈ C.xs
    · exact pow_le_pow_left₀ zero_le (hle i hi) _
    · rw [C.α_zero i hi, pow_zero, pow_zero]

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupBallNormPowerSupplement
