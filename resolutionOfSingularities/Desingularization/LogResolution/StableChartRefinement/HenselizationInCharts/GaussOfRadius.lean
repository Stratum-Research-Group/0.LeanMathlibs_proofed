import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.TranslationFamily
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LocalUniformizationCriterion
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianPerfectField
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ValuationNormedField
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
open IntermediateField Cardinal Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω}

theorem coe_normValuation (x : Ω) : ((normValuation Ω x : ℝ≥0) : ℝ) = ‖x‖ := rfl

theorem normValuation_le_iff {x : Ω} {a : ℝ≥0} : normValuation Ω x ≤ a ↔ ‖x‖ ≤ a := by
  rw [← NNReal.coe_le_coe, coe_normValuation]

theorem normValuation_lt_iff {x : Ω} {a : ℝ≥0} : normValuation Ω x < a ↔ ‖x‖ < a := by
  rw [← NNReal.coe_lt_coe, coe_normValuation]

theorem norm_sub_le_max (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_sub_le_max_norm_sub (x y z : Ω) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  simpa using IsUltrametricDist.norm_add_le_max (x - y) (y - z)

theorem norm_eq_of_norm_sub_lt {x y : Ω} (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x) (y := y - x) h.ne'
  rw [add_sub_cancel] at this
  rw [this, max_eq_left h.le]

def IsCenterRingShift (C : ValuationChart (normValuation Ω) K) (j : Fin C.c) (P : C.R →ₐ[k] Ω) (b : Ω) (β : ℝ) (Q : C.R →ₐ[k] Ω) : Prop :=
  (∀ f, ‖Q f - P f‖ ≤ β) ∧ ∀ i, Q (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i) = P (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i) + if i = Sum.inr (Sum.inl j) then b else 0

variable (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
  (C : ValuationChart (normValuation Ω) K) (j : Fin C.c)
include hk p

theorem exists_polynomial_approx_of_isCenterRingShift (N : ℕ) (f : C.R) : ∃ F : Polynomial C.R, F.coeff 0 = f ∧ ∀ (P Q : C.R →ₐ[k] Ω) (b : Ω) (β : ℝ), β < 1 →
    (∀ f, ‖P f‖ ≤ 1) → IsCenterRingShift C j P b β Q → ‖Q f - F.eval₂ (P : C.R →+* Ω) b‖ ≤ β ^ p ^ N := by
  classical
  induction N generalizing f with
  | zero => exact ⟨Polynomial.C f, by simp, fun P Q b β _ _ h => by simpa using h.1 f⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.exists_pMonomial_expansion_coordInRing (p := p) C hk f
    choose F hF0 hF using fun I => ih (a I)
    let T : C.CoordinateIndex → Polynomial C.R := fun i => Polynomial.C (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i) + if i = Sum.inr (Sum.inl j) then X else 0
    refine ⟨∑ I, (∏ i, T i ^ (I i : ℕ)) * F I ^ p, ?_, fun P Q b β hβ hP h => ?_⟩
    · have hT : ∀ i, (T i).eval 0 = Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i := fun i => by simp only [T]; split_ifs <;> simp
      have hF' : ∀ I, (F I).eval 0 = a I := fun I => by rw [← coeff_zero_eq_eval_zero, hF0]
      rw [coeff_zero_eq_eval_zero, ha]
      simp [eval_finsetSum, eval_prod, hT, hF', pMonomial]
    · have hβ0 : 0 ≤ β := (norm_nonneg _).trans (h.1 0)
      have hQ : ∀ f, ‖Q f‖ ≤ 1 := fun f => by
        have := IsUltrametricDist.norm_add_le_max (Q f - P f) (P f)
        rw [sub_add_cancel] at this
        exact this.trans (max_le ((h.1 f).trans hβ.le) (hP f))
      have hT : ∀ i, (T i).eval₂ (P : C.R →+* Ω) b = Q (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i) := fun i => by
        rw [h.2 i]; simp only [T]; split_ifs <;> simp
      have e : Q f - (∑ I, (∏ i, T i ^ (I i : ℕ)) * F I ^ p).eval₂ (P : C.R →+* Ω) b =
          ∑ I, Q (pMonomial p (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C) I) * (Q (a I) - (F I).eval₂ (P : C.R →+* Ω) b) ^ p := by
        conv_lhs => rw [ha]
        rw [← coe_eval₂RingHom, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp only [map_mul, map_pow, map_prod, coe_eval₂RingHom, hT, pMonomial, sub_pow_char]
        ring
      rw [e]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
      rw [norm_mul, norm_pow, pow_succ, pow_mul]
      calc _ ≤ 1 * (β ^ p ^ N) ^ p := mul_le_mul (hQ _) (pow_le_pow_left₀ (norm_nonneg _) (hF I P Q b β hβ hP h) p)
              (by positivity) zero_le_one
        _ = _ := one_mul _

omit hk [CharP Ω p] in
theorem exists_pow_pow_lt {β ε : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (hε : 0 < ε) : ∃ N, β ^ p ^ N < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
  exact ⟨n, (pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le).trans_lt hn⟩

theorem exists_isCenterRingShift_unique [PerfectField k] [CompleteSpace Ω] (P : C.R →ₐ[k] Ω) (hP : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsCentred (normValuation Ω) C P) (b : Ω) (hb : ‖b‖ < 1) :
    ∃ Q, IsCenterRingShift C j P b ‖b‖ Q ∧ ∀ Q' β, β < 1 → IsCenterRingShift C j P b β Q' → Q' = Q := by
  classical
  have hS := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.chartCoordsSpanPBasis_of_charP (k := k) (w := normValuation Ω) p hk
  have hc : IsCompleteValuation (normValuation Ω) := ValuationTransport.isCompleteValuation_nnnormValuation Ω
  have ht : ∀ i (f : C.R), (f : Ω) = C.coords i → f = Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i := fun i f h => Subtype.ext h
  obtain ⟨Q, ⟨hQ, hU⟩, huq⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.existsUniquePointOfCoords_of_chartCoordsSpanPBasis p hS K C Ω (normValuation Ω) hc P hP
    (fun i => P (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i) + if i = Sum.inr (Sum.inl j) then b else 0) (fun i f h => by
      rw [ht i f h, add_sub_cancel_left]; split_ifs
      · exact normValuation_lt_iff.2 hb
      · simp)
  refine ⟨Q, ⟨fun f => ?_, fun i => hQ i _ rfl⟩, fun Q' β hβ h => huq Q' ⟨fun i f e => by rw [ht i f e, h.2 i], ?_⟩⟩
  · refine normValuation_le_iff.1 ((Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.nearPointLipschitz_of_chartCoordsSpanPBasis p hS (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.monomialProperties_of_charP p hk) K C Ω (normValuation Ω) P Q ‖b‖₊ hP ⟨hU, fun i f n e en => ?_⟩ hb.le).1 f)
    rw [hQ i f e, ht i f e, add_sub_cancel_left]
    split_ifs with hi
    · subst hi
      have : n = 1 := Subtype.ext en
      rw [this, map_one, map_one, mul_one]
      exact le_rfl
    · simp
  · exact ⟨β.toNNReal, by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']; exact max_lt hβ zero_lt_one,
      fun f => normValuation_le_iff.2 ((h.1 f).trans (Real.le_coe_toNNReal β))⟩

omit hk p in
theorem norm_eval₂_le_of_norm_coeff_mul_pow_le {R : Type*} [CommRing R] (P : R →+* Ω) (F : Polynomial R) (b : Ω) {s M : ℝ} (hb : ‖b‖ ≤ s) (hM : 0 ≤ M)
    (h : ∀ e, ‖P (F.coeff e)‖ * s ^ e ≤ M) : ‖F.eval₂ P b‖ ≤ M := by
  rw [eval₂_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM fun e _ => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb e) (norm_nonneg _)).trans (h e)

omit hk p in
def IsGaussOfRadius {R : Type*} [CommRing R] (P : R →+* Ω) (b : Ω) (s : ℝ) : Prop :=
  ‖b‖ = s ∧ ∀ (F : Polynomial R) e, ‖P (F.coeff e)‖ * s ^ e ≤ ‖F.eval₂ P b‖

omit hk p in
theorem isGaussOfRadius_of_isGaussTuple {P : K →ₐ[k] Ω} {b : Ω} {r : ℝ≥0} (h : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) P ![b] (fun _ => r)) : IsGaussOfRadius (P : K →+* Ω) b r := by
  refine ⟨congrArg NNReal.toReal (h.1 0), fun F e => ?_⟩
  have e1 : (F.toMvPolynomial (0 : Fin 1)).coeff (Finsupp.single 0 e) = F.coeff e := by
    induction F using Polynomial.induction_on' with
    | add F G hF hG => rw [map_add, MvPolynomial.coeff_add_apply, hF, hG, coeff_add]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial]
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, coeff_X_pow, Finsupp.single_left_inj, eq_comm]
  have e2 : MvPolynomial.eval₂ (P : K →+* Ω) ![b] (F.toMvPolynomial 0) = F.eval₂ (P : K →+* Ω) b := by
    clear e1
    induction F using Polynomial.induction_on' with
    | add F G hF hG => rw [map_add, MvPolynomial.eval₂_add, hF, hG, eval₂_add]
    | monomial n c => rw [← C_mul_X_pow_eq_monomial]; simp
  have h2 := h.2 (F.toMvPolynomial 0) (Finsupp.single 0 e)
  rw [e1, e2, ← NNReal.coe_le_coe] at h2
  simpa [coe_normValuation] using h2

omit hk p in
theorem IsGaussOfRadius.comp {R S : Type*} [CommRing R] [CommRing S] {P : S →+* Ω} {b : Ω} {s : ℝ} (h : IsGaussOfRadius P b s) (φ : R →+* S) :
    IsGaussOfRadius (P.comp φ) b s :=
  ⟨h.1, fun F e => by simpa [eval₂_map] using h.2 (F.map φ) e⟩

omit hk p in
theorem norm_coeff_mul_pow_le_of_isGaussOfRadius {P Q : C.R →ₐ[k] Ω} {b : Ω} {s M : ℝ} (hG : IsGaussOfRadius (P : C.R →+* Ω) b s) {f : C.R} {F : Polynomial C.R}
    (h0 : F.coeff 0 = f) (h1 : ‖Q f - F.eval₂ (P : C.R →+* Ω) b‖ ≤ M) (h2 : ‖Q f - P f‖ ≤ M) (e : ℕ) :
    ‖P ((F - Polynomial.C f).coeff e)‖ * s ^ e ≤ M := by
  refine (hG.2 _ e).trans ?_
  rw [eval₂_sub, eval₂_C]
  exact (norm_sub_le_max_norm_sub _ (Q f) _).trans (max_le (by rwa [norm_sub_rev]) h2)

theorem norm_sub_le_of_isCenterRingShift {P Q P' Q' : C.R →ₐ[k] Ω} {b b' : Ω} {s : ℝ} (hs : s < 1) (hP : ∀ f : C.R, ‖P f‖ = ‖(f : Ω)‖)
    (hP' : ∀ f : C.R, ‖P' f‖ = ‖(f : Ω)‖) (hG : IsGaussOfRadius (P : C.R →+* Ω) b s) (hb' : ‖b'‖ ≤ s)
    (h : IsCenterRingShift C j P b s Q) (h' : IsCenterRingShift C j P' b' s Q') (f : C.R) : ‖Q' f - P' f‖ ≤ ‖Q f - P f‖ := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hb'
  have h1 : ∀ g : C.R, ‖(g : Ω)‖ ≤ 1 := fun g => normValuation_le_iff.1 (C.valuation_le_one g.2)
  refine le_of_forall_gt fun M hM => ?_
  obtain ⟨M', hM1, hM2⟩ := exists_between hM
  obtain ⟨N, hN⟩ := exists_pow_pow_lt p hs0 hs ((norm_nonneg _).trans_lt hM1)
  obtain ⟨F, h0, hF⟩ := exists_polynomial_approx_of_isCenterRingShift p hk C j N f
  have a1 := (hF P Q b s hs (fun g => (hP g).trans_le (h1 g)) h).trans hN.le
  have a2 := (hF P' Q' b' s hs (fun g => (hP' g).trans_le (h1 g)) h').trans hN.le
  have a3 := norm_eval₂_le_of_norm_coeff_mul_pow_le (P' : C.R →+* Ω) (F - Polynomial.C f) b' hb' ((norm_nonneg _).trans hM1.le) fun e => by
    have := norm_coeff_mul_pow_le_of_isGaussOfRadius C hG h0 a1 hM1.le e
    rwa [hP, ← hP'] at this
  rw [eval₂_sub, eval₂_C] at a3
  exact ((norm_sub_le_max_norm_sub _ _ _).trans (max_le a2 a3)).trans_lt hM2

theorem norm_le_norm_of_isCenterRingShift {P Q : C.R →ₐ[k] Ω} {b : Ω} {s : ℝ} (hs : s < 1) (hP : ∀ f : C.R, ‖P f‖ = ‖(f : Ω)‖)
    (hG : IsGaussOfRadius (P : C.R →+* Ω) b s) (h : IsCenterRingShift C j P b s Q) (f : C.R) : ‖(f : Ω)‖ ≤ ‖Q f‖ := by
  by_cases hf : (f : Ω) = 0
  · simp [hf]
  have hs0 : 0 ≤ s := hG.1 ▸ norm_nonneg b
  obtain ⟨N, hN⟩ := exists_pow_pow_lt p hs0 hs (norm_pos_iff.2 hf)
  obtain ⟨F, h0, hF⟩ := exists_polynomial_approx_of_isCenterRingShift p hk C j N f
  have a1 := (hF P Q b s hs (fun g => (hP g).trans_le (normValuation_le_iff.1 (C.valuation_le_one g.2))) h).trans_lt hN
  have a2 := hG.2 F 0
  rw [h0, pow_zero, mul_one] at a2
  have a3 : ‖(f : Ω)‖ ≤ ‖F.eval₂ (P : C.R →+* Ω) b‖ := (hP f).symm.trans_le a2
  rw [norm_eq_of_norm_sub_lt (a1.trans_le a3)]
  exact a3

end Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
