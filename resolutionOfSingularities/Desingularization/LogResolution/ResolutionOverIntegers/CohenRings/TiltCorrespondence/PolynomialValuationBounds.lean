import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BallCoordinatesNear
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PolynomialGaussNormSup
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupBallNormPower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm
open scoped TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
universe u w

namespace SupBallNormPowEqTiltMaxNorm
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm.max_valuation_eq_of_valuation_sub_le (V : PerfectCompleteValuation p O) {a b : O} {T : ℝ≥0} (h : V.v (a - b) ≤ T) :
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm.valuation_eval_le_of_forall_coeff_le (V : PerfectCompleteValuation p O) {n : ℕ} (g : MvPolynomial (Fin n) O) (M : ℝ≥0)
    (hM : ∀ I ∈ g.support, V.v (g.coeff I) ≤ M) (β : Fin n → O) :
    V.v (MvPolynomial.eval β g) ≤ M := by
  rw [MvPolynomial.eval_eq]
  refine V.v.map_sum_le fun I hI => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le (by
    rw [map_prod]; exact Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one₀ zero_le (V.le_one _))).trans (hM I hI)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm.valuation_coeff_le_of_forall_eval_le (V : PerfectCompleteValuation p O) {n : ℕ} (g : MvPolynomial (Fin n) O) (b : ℝ≥0)
    (hb : ∀ β : Fin n → O, V.v (MvPolynomial.eval β g) ≤ b) (I : Fin n →₀ ℕ) :
    V.v (g.coeff I) ≤ b := by
  by_cases h1 : 1 ≤ b
  · exact (V.le_one _).trans h1
  push Not at h1
  obtain ⟨a, ha⟩ : ∃ a : O, V.v a = b := by
    by_cases h0 : b = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact V.exists_val b (pos_iff_ne_zero.mpr h0) h1.le
  have h := polynomialGaussNormLeSup V n g a 1 (fun ε _ => by rw [ha]; exact hb ε) I
  rwa [map_one, one_pow, mul_one, ha] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm.map_monomial_ne_zero_and_valuation_lt_one_and_pow_le (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type w} [CommRing S] (C : StrictLogChart p n S)
    (γ : Fin n → ℕ) (hγ1 : ∀ i ∈ C.xs, 1 ≤ γ i) (hγ0 : ∀ i ∉ C.xs, γ i = 0) (τ : S →+* O)
    (ht : IsTiltPoint V C τ) :
    τ (logMonomial C γ) ≠ 0 ∧ V.v (τ (logMonomial C γ)) < 1 ∧ V.v (τ (logMonomial C γ)) ^ (∑ i, C.α i) ≤ V.v (boundaryMonomialAt C τ) := by
  set f : Fin n → ℝ≥0 := fun i => V.v (τ (C.coord i)) with hf
  have hv : V.v (τ (logMonomial C γ)) = ∏ i, f i ^ γ i := by simp [f, logMonomial, map_prod, map_pow]
  have hx : V.v (boundaryMonomialAt C τ) = ∏ i, f i ^ C.α i := by simp [f, boundaryMonomialAt, map_prod, map_pow]
  have hle : ∀ i ∈ C.xs, V.v (τ (logMonomial C γ)) ≤ f i := by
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
  · have h' : V.v (τ (logMonomial C γ)) ≠ 0 := by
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

end SupBallNormPowEqTiltMaxNorm

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.upBallProperty_of_upProperty (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S]
    (hUp : ∀ (S₁ : Type w) [CommRing S₁], UntiltNormPowEqTiltNorm V (n + n) S₁) (hBO : BallPointSurjective V n S)
    (hCN : AdicCompletionNoetherian.{w}) : SupBallNormPowEqTiltMaxNorm V n S := by
  intro hac C h m γ hγ1 hγ0
  obtain ⟨s, c, hc⟩ := hUp (completedBallRing C γ) (completionChart hCN C γ) (shiftMap hCN C γ h) m
  obtain ⟨Q, hQ⟩ := exists_polynomial_sub_mem_pow_map_adicIdeal C γ ((∑ i, C.α i) * (m * p ^ s)) c
  classical
  refine ⟨s, Q.support.image Q.coeff, fun τ jτ ht hj => ?_⟩
  obtain ⟨h0, h1, hpow⟩ := map_monomial_ne_zero_and_valuation_lt_one_and_pow_le V C γ hγ1 hγ0 τ ht
  choose τ1 hk hb _hsh hM using fun β : Fin n → O => exists_extendedPoint V hCN C γ τ β ht h0 h1
  choose jτ1 hj1 using fun β : Fin n → O =>
    (existsUniqueTeichmullerLift (p := p) (O := O) (n + n) (completedBallRing C γ) (completionChart hCN C γ) (τ1 β)).exists
  have hr : V.v (∏ i, τ (C.coord i) ^ γ i) = V.v (τ (logMonomial C γ)) := by simp [logMonomial, map_prod, map_pow]
  set F : (Fin n → O) → ℝ≥0 := fun β =>
    untiltNorm V (jτ1 β (shiftMap hCN C γ (C.definingEquation p))) (jτ1 β (shiftMap hCN C γ h)) with hF
  have hsup : supNormOnBall V C jτ (V.v (∏ i, τ (C.coord i) ^ γ i)) h = sSup (Set.range F) := by
    unfold supNormOnBall
    congr 1
    ext x
    constructor
    · rintro ⟨j', τ₀', hL', -, hSC, hd, rfl⟩
      rw [hr] at hd
      obtain ⟨β, hβ⟩ := exists_ballCoordinates_span_eq_of_near (hCN := hCN) V hac hBO ht hj h0 h1 hL' hSC hd
      obtain ⟨hspan, hcong⟩ := hβ (τ1 β) (jτ1 β) (hk β) (hb β) (hj1 β)
      refine ⟨β, ?_⟩
      show untiltNorm V _ _ = _
      rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_sub_mem_span V (hcong h), Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_span_eq V hspan]
    · rintro ⟨β, rfl⟩
      obtain ⟨hL, hD, hSC, hd⟩ := isLift_and_isNear_of_valuation_lt_one V ht hj (hk β) (hb β) (hj1 β) h1
      exact ⟨(jτ1 β).comp (shiftMap hCN C γ), _, hL, hD, hSC, hr ▸ hd, rfl⟩
  have hα1 : 1 ≤ ∑ i, C.α i := by
    obtain ⟨i, hi⟩ := C.xs_ne
    exact (C.α_pos i hi).trans (Finset.single_le_sum (f := C.α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hbound : max (V.v (boundaryMonomialAt C τ)) (V.v (τ (logMonomial C γ))) ^ ((∑ i, C.α i) * (m * p ^ s)) ≤
      V.v (boundaryMonomialAt C τ) ^ (m * p ^ s) := by
    rcases le_total (V.v (τ (logMonomial C γ))) (V.v (boundaryMonomialAt C τ)) with hle | hle
    · rw [max_eq_left hle]
      exact pow_le_pow_of_le_one zero_le (V.le_one _) (Nat.le_mul_of_pos_left _ hα1)
    · rw [max_eq_right hle, pow_mul]
      exact pow_le_pow_left₀ zero_le hpow _
  have hG : ∀ β, max (F β) (V.v (boundaryMonomialAt C τ) ^ m) ^ p ^ s =
      max (V.v (MvPolynomial.eval β (MvPolynomial.map τ Q))) (V.v (boundaryMonomialAt C τ) ^ (m * p ^ s)) := by
    intro β
    have ht1 : IsTiltPoint V (completionChart hCN C γ) (τ1 β) := by unfold IsTiltPoint; rw [monomialValue_extendedChart (hk β)]; exact ht
    have e := hc (τ1 β) (jτ1 β) ht1 (hj1 β)
    rw [extendedChart_definingEquation, monomialValue_extendedChart (hk β)] at e
    rw [hF]
    simp only
    rw [e]
    apply max_valuation_eq_of_valuation_sub_le
    have hP : τ1 β (polynomialToCompletion C γ Q) = MvPolynomial.eval β (MvPolynomial.map τ Q) := by
      have : (τ1 β).comp (polynomialToCompletion C γ) = (MvPolynomial.eval β).comp (MvPolynomial.map τ) := by
        apply MvPolynomial.ringHom_ext
        · intro s'
          have := hk β s'
          simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C]
          exact this
        · intro i
          have := hb β i
          simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X]
          exact this
      exact congrArg (fun f => f Q) this
    rw [← hP, ← (τ1 β).map_sub]
    exact (hM β _ _ hQ).trans hbound
  rw [hsup, Finset.sup_image]
  refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.max_sSup_range_pow_eq_max F _ _ _ _ (p ^ s) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    (fun β => (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.untiltNorm_le_of_mem_span V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.mem_span_pair_one _ _)).trans (by rw [map_one])) hG
    (fun β => valuation_eval_le_of_forall_coeff_le V _ _ (fun I hI => ?_) β) (fun b hb => Finset.sup_le fun I _ => ?_)
    (by rw [← pow_mul])
  · rw [MvPolynomial.coeff_map]
    exact Finset.le_sup (f := (fun c' => V.v (τ c')) ∘ Q.coeff) (MvPolynomial.support_map_subset _ _ hI)
  · have := valuation_coeff_le_of_forall_eval_le V _ b hb I
    rwa [MvPolynomial.coeff_map] at this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
