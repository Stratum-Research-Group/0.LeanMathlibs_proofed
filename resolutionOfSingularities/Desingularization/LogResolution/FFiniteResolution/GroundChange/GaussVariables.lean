import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.GroundChange.CompletedCompositum
import Desingularization.LogResolution.IsometricExtensions.TrivialOnGradedIsometry
import Desingularization.LogResolution.IsometricExtensions.SpanRangeBoundedCoeffs
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.IsometricExtensions.ReducedSpanFlag
import Desingularization.LogResolution.IsometricExtensions.ExpansionAlgHom
import Desingularization.LogResolution.IsometricExtensions.FiberSystemHomogeneity
import Desingularization.LogResolution.IsometricExtensions.FiberSystemOfRelativePBasis
open scoped NNReal Cardinal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.ThickLocalUniformization

section
variable {p : ℕ} {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

private theorem charP_mvPowerSeries [CharP P p] : CharP (MvPowerSeries (Fin m) P) p :=
  charP_of_injective_ringHom (f := (C : P →+* MvPowerSeries (Fin m) P))
    (fun a b hab => by simpa using congrArg (coeff 0) hab) p

private theorem norm_coeff_mul_le_mul {f g : MvPowerSeries (Fin m) P} {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hf : ∀ J, ‖coeff J f‖ ≤ r)
    (hg : ∀ J, ‖coeff J g‖ ≤ A) (J : Fin m →₀ ℕ) : ‖coeff J (f * g)‖ ≤ r * A := by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hA) fun q _ => ?_
  rw [norm_mul]; exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hr

private theorem norm_sub_le_max (a b : P) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

private theorem norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem norm_coeff_mul_lt_one {f g : MvPowerSeries (Fin m) P} (hf : ∀ J, ‖coeff J f‖ ≤ 1)
    (hg : ∀ J, ‖coeff J g‖ < 1)
    (J : Fin m →₀ ℕ) : ‖coeff J (f * g)‖ < 1 := by
  rw [coeff_mul]
  refine norm_sum_lt_one _ _ fun q _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans_lt (hg _)

private theorem coeff_pow_eq_zero_of_degree_lt {δ : MvPowerSeries (Fin m) P} (h0 : constantCoeff δ = 0) :
    ∀ (n : ℕ) (J : Fin m →₀ ℕ), J.degree < n → coeff J (δ ^ n) = 0 := by
  intro n
  induction n with
  | zero => intro J hJ; omega
  | succ n ih =>
    intro J hJ
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_cases h1 : q.1 = 0
    · rw [h1, coeff_zero_eq_constantCoeff_apply, h0, zero_mul]
    · have hpos : q.1.degree ≠ 0 := fun h => h1 ((Finsupp.degree_eq_zero_iff _).1 h)
      have hd : q.1.degree + q.2.degree = J.degree := by rw [← hq, map_add]
      rw [ih q.2 (by omega), mul_zero]

private theorem norm_coeff_mul_le_one {f g : MvPowerSeries (Fin m) P} (hf : ∀ J, ‖coeff J f‖ ≤ 1)
    (hg : ∀ J, ‖coeff J g‖ ≤ 1) :
    ∀ J, ‖coeff J (f * g)‖ ≤ 1 := fun J => by
  simpa using norm_coeff_mul_le_mul zero_le_one zero_le_one hf hg J

private theorem norm_coeff_pow_le_one {f : MvPowerSeries (Fin m) P} (hf : ∀ J, ‖coeff J f‖ ≤ 1) (n : ℕ) :
    ∀ J, ‖coeff J (f ^ n)‖ ≤ 1 := by
  induction n with
  | zero =>
    intro J; rw [pow_zero, coeff_one]; split_ifs <;> simp
  | succ n ih => rw [pow_succ]; exact norm_coeff_mul_le_one ih hf

private theorem norm_coeff_aeval_le {ξ : Fin m → MvPowerSeries (Fin m) P} (hξ : ∀ a J, ‖coeff J (ξ a)‖ ≤ 1)
    (c : MvPolynomial (Fin m) P)
    {r : ℝ} (hr : 0 ≤ r) (hc : ∀ I, ‖c.coeff I‖ ≤ r) (J : Fin m →₀ ℕ) :
    ‖coeff J (MvPolynomial.aeval ξ c)‖ ≤ r := by
  classical
  conv_lhs => rw [c.as_sum]
  rw [map_sum, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun I _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    coeff_C_mul, norm_mul, Finsupp.prod]
  have hprod : ∀ s : Finset (Fin m), ∀ J, ‖coeff J (∏ i ∈ s, ξ i ^ I i)‖ ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro J; rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp
    | insert j s hj ih => rw [Finset.prod_insert hj]; exact norm_coeff_mul_le_one (norm_coeff_pow_le_one (hξ j) _) ih
  calc ‖c.coeff I‖ * ‖coeff J (∏ i ∈ I.support, ξ i ^ I i)‖ ≤ ‖c.coeff I‖ * 1 :=
        mul_le_mul_of_nonneg_left (hprod _ J) (norm_nonneg _)
    _ ≤ r := by rw [mul_one]; exact hc I

end

section
variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  {K : Type u} [Field K] [CharP K p]

private theorem exists_sum_mul_pow_prime_pow_of_isPBasis {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → K} (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (N : ℕ)
    (c : K) : ∃ S : Multiset (K × K), (∀ q ∈ S, q.1 ∈ Submonoid.closure (Set.range t)) ∧
      c = (S.map fun q => q.1 * q.2 ^ p ^ N).sum := by
  induction N generalizing c with
  | zero => exact ⟨{(1, c)}, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨S, hS, hc⟩ := ih c
    choose A hA using fun f => (ht f).exists
    refine ⟨S.bind fun q => (Finset.univ : Finset (ι → Fin p)).val.map fun I =>
      (q.1 * (∏ i, t i ^ (I i : ℕ)) ^ p ^ N, A q.2 I), ?_, ?_⟩
    · intro q hq
      obtain ⟨q0, hq0, hq⟩ := Multiset.mem_bind.1 hq
      obtain ⟨I, -, rfl⟩ := Multiset.mem_map.1 hq
      exact Submonoid.mul_mem _ (hS q0 hq0) (Submonoid.pow_mem _ (Submonoid.prod_mem _ fun i _ =>
        Submonoid.pow_mem _ (Submonoid.subset_closure (Set.mem_range_self i)) _) _)
    · rw [hc, Multiset.map_bind, Multiset.sum_bind]
      congr 1
      refine Multiset.map_congr rfl fun q _ => ?_
      rw [Multiset.map_map]
      change _ = ∑ I : ι → Fin p, _
      conv_lhs => rw [hA q.2]
      rw [sum_pow_char_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp only [Function.comp]
      rw [mul_pow, ← pow_mul, pow_succ, mul_comm (p ^ N) p, mul_assoc]

private theorem norm_coeff_sub_C_le_of_isPBasis {ι : Type} [Fintype ι] [DecidableEq ι] (φ : K →+* MvPowerSeries (Fin m) P)
    (e : K →+* P)
    (hconst : ∀ c, constantCoeff (φ c) = e c) (hint : ∀ c J, ‖coeff J (φ c)‖ ≤ 1) (he : ∀ c, ‖e c‖ ≤ 1)
    {t : ι → K} (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) {r : ℝ} (hr : 0 ≤ r)
    (hnear : ∀ i J, ‖coeff J (φ (t i) - C (e (t i)))‖ ≤ r) (c : K) (J : Fin m →₀ ℕ) :
    ‖coeff J (φ c - C (e c))‖ ≤ r := by
  have : CharP (MvPowerSeries (Fin m) P) p := charP_mvPowerSeries
  have hmon : ∀ M ∈ Submonoid.closure (Set.range t), ∀ J, ‖coeff J (φ M - C (e M))‖ ≤ r := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hnear i
    | one => intro J; simp [hr]
    | mul x y _ _ hx hy =>
      intro J
      have e1 : φ (x * y) - C (e (x * y)) = (φ x - C (e x)) * φ y + C (e x) * (φ y - C (e y)) := by
        rw [map_mul, map_mul, map_mul]; ring
      rw [e1, map_add, coeff_C_mul]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · simpa using norm_coeff_mul_le_mul hr zero_le_one hx (hint y) J
      · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (he x)).trans (hy J)
  obtain ⟨S, hS, hc⟩ := exists_sum_mul_pow_prime_pow_of_isPBasis ht J.degree c
  have hterm : ∀ q ∈ S, ‖coeff J (φ (q.1 * q.2 ^ p ^ J.degree) - C (e (q.1 * q.2 ^ p ^ J.degree)))‖ ≤ r := by
    intro q hq
    have hJn : J.degree < p ^ J.degree := Nat.lt_pow_self hp.out.one_lt
    have e1 : φ (q.1 * q.2 ^ p ^ J.degree) - C (e (q.1 * q.2 ^ p ^ J.degree)) =
        (φ q.1 - C (e q.1)) * C (e q.2 ^ p ^ J.degree) + φ q.1 * (φ q.2 - C (e q.2)) ^ p ^ J.degree := by
      rw [sub_pow_char_pow]; simp only [map_mul, map_pow]; ring
    rw [e1, map_add, coeff_mul_C]
    have h2 : coeff J (φ q.1 * (φ q.2 - C (e q.2)) ^ p ^ J.degree) = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hs
      have hd : s.1.degree + s.2.degree = J.degree := by rw [← hs, map_add]
      rw [coeff_pow_eq_zero_of_degree_lt (by rw [map_sub, hconst, constantCoeff_C, sub_self]) _ s.2 (by omega), mul_zero]
    rw [h2, add_zero, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (he _))).trans (hmon _ (hS q hq) J)
  have hsum : ∀ T : Multiset K, (∀ x ∈ T, ‖coeff J (φ x - C (e x))‖ ≤ r) →
      ‖coeff J (φ T.sum - C (e T.sum))‖ ≤ r := by
    intro T
    induction T using Multiset.induction_on with
    | empty => intro _; simp [hr]
    | cons a T ih =>
      intro hT
      rw [Multiset.sum_cons, map_add, map_add, map_add,
        show φ a + φ T.sum - (C (e a) + C (e T.sum)) = (φ a - C (e a)) + (φ T.sum - C (e T.sum)) by ring,
        map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hT a (Multiset.mem_cons_self a T))
        (ih fun x hx => hT x (Multiset.mem_cons_of_mem hx)))
  rw [hc]
  refine hsum _ fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
  exact hterm q hq

end

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

private noncomputable def evalAtPointAndVar (ξ : Fin m → MvPowerSeries (Fin m) P) (w : MvPowerSeries (Fin m) P)
    (Q : Polynomial (MvPolynomial (Fin m) P)) : MvPowerSeries (Fin m) P :=
  Q.eval₂ (MvPolynomial.aeval (R := P) ξ).toRingHom w

private theorem norm_coeff_polynomialEval_le_one {ξ : Fin m → MvPowerSeries (Fin m) P} (hξ : ∀ a J, ‖coeff J (ξ a)‖ ≤ 1)
    {w : MvPowerSeries (Fin m) P}
    (hw : ∀ J, ‖coeff J w‖ ≤ 1) (Q : Polynomial (MvPolynomial (Fin m) P))
    (hQ : ∀ n I, ‖(Q.coeff n).coeff I‖ ≤ 1) : ∀ J, ‖coeff J (evalAtPointAndVar ξ w Q)‖ ≤ 1 := by
  intro J
  rw [evalAtPointAndVar, Polynomial.eval₂_eq_sum_range, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun n _ => ?_
  exact norm_coeff_mul_le_one (fun J => by
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using norm_coeff_aeval_le hξ (Q.coeff n) zero_le_one (hQ n) J) (norm_coeff_pow_le_one hw n) J

private theorem aeval_fin_cons_eq_eval_finSuccEquiv (ξ : Fin m → MvPowerSeries (Fin m) P) (w : MvPowerSeries (Fin m) P)
    (G0 : MvPolynomial (Fin (m + 1)) P) :
    MvPolynomial.aeval (Fin.cons w ξ : Fin (m + 1) → MvPowerSeries (Fin m) P) G0 =
      evalAtPointAndVar ξ w (MvPolynomial.finSuccEquiv P m G0) := by
  have key : (MvPolynomial.aeval (R := P) (Fin.cons w ξ : Fin (m + 1) → MvPowerSeries (Fin m) P)).toRingHom =
      (Polynomial.eval₂RingHom (MvPolynomial.aeval (R := P) ξ).toRingHom w).comp
        ((MvPolynomial.finSuccEquiv P m : MvPolynomial (Fin (m + 1)) P ≃ₐ[P] _) :
          MvPolynomial (Fin (m + 1)) P →+* Polynomial (MvPolynomial (Fin m) P)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [MvPolynomial.finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · simp [MvPolynomial.finSuccEquiv_X_succ]
  exact congrArg (fun f : MvPolynomial (Fin (m + 1)) P →+* MvPowerSeries (Fin m) P => f G0) key

private theorem not_supNorm_polynomialEval_lt_one {ξ : Fin m → MvPowerSeries (Fin m) P} (hcw : Desingularization.LogResolution.FiberSystems.ReductionsAlgIndependent ξ)
    {w : MvPowerSeries (Fin m) P} (hwb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs w)
    (hw1 : Desingularization.NonarchimedeanAnalysis.supNorm w = 1) (hwlt : ∀ J, ‖coeff J w‖ < 1) : ∀ (k0 : ℕ) (Q : Polynomial (MvPolynomial (Fin m) P)),
    (∀ n I, ‖(Q.coeff n).coeff I‖ ≤ 1) → (∀ n < k0, ∀ I, ‖(Q.coeff n).coeff I‖ < 1) →
    (∃ I, ‖(Q.coeff k0).coeff I‖ = 1) → Desingularization.NonarchimedeanAnalysis.supNorm (evalAtPointAndVar ξ w Q) < 1 → False := by
  have hξ : ∀ a J, ‖coeff J (ξ a)‖ ≤ 1 := hcw.1
  have hw : ∀ J, ‖coeff J w‖ ≤ 1 := fun J => (hwlt J).le
  have hdec : ∀ Q : Polynomial (MvPolynomial (Fin m) P),
      evalAtPointAndVar ξ w Q = evalAtPointAndVar ξ w Q.divX * w + MvPolynomial.aeval ξ (Q.coeff 0) := by
    intro Q
    conv_lhs => rw [← Q.divX_mul_X_add]
    simp only [evalAtPointAndVar, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hbQ : ∀ Q : Polynomial (MvPolynomial (Fin m) P), (∀ n I, ‖(Q.coeff n).coeff I‖ ≤ 1) →
      Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (evalAtPointAndVar ξ w Q) := fun Q hQ => ⟨1, norm_coeff_polynomialEval_le_one hξ hw Q hQ⟩
  have hdiv : ∀ Q : Polynomial (MvPolynomial (Fin m) P), (∀ n I, ‖(Q.coeff n).coeff I‖ ≤ 1) →
      ∀ n I, ‖(Q.divX.coeff n).coeff I‖ ≤ 1 := fun Q hQ n I => by rw [Polynomial.coeff_divX]; exact hQ _ I
  intro k0
  induction k0 with
  | zero =>
    intro Q hQ _ hu hlt
    obtain ⟨I, hI⟩ := hu
    obtain ⟨J, hJ⟩ := hcw.2 (Q.coeff 0) I
    rw [hI] at hJ
    have h1 : ‖coeff J (evalAtPointAndVar ξ w Q)‖ < 1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hbQ Q hQ) J).trans_lt hlt
    have h2 : ‖coeff J (evalAtPointAndVar ξ w Q.divX * w)‖ < 1 :=
      norm_coeff_mul_lt_one (norm_coeff_polynomialEval_le_one hξ hw _ (hdiv Q hQ)) hwlt J
    have e : MvPolynomial.aeval ξ (Q.coeff 0) = evalAtPointAndVar ξ w Q - evalAtPointAndVar ξ w Q.divX * w := by
      rw [hdec Q]; ring
    have h3 : ‖coeff J (MvPolynomial.aeval ξ (Q.coeff 0))‖ < 1 := by
      rw [e, map_sub]; exact (norm_sub_le_max _ _).trans_lt (max_lt h1 h2)
    linarith
  | succ k0 ih =>
    intro Q hQ hsmall hu hlt
    refine ih Q.divX (hdiv Q hQ) (fun n hn I => by rw [Polynomial.coeff_divX]; exact hsmall _ (by omega) I)
      (by simpa only [Polynomial.coeff_divX] using hu) ?_
    set c0 := Q.coeff 0 with hc0
    set r : ℝ := ((c0.support.sup fun I => ‖c0.coeff I‖₊ : ℝ≥0) : ℝ) with hrdef
    have hr0 : 0 ≤ r := NNReal.coe_nonneg _
    have hr1 : r < 1 := by
      have : (c0.support.sup fun I => ‖c0.coeff I‖₊) < 1 := by
        rw [Finset.sup_lt_iff (show (⊥ : ℝ≥0) < 1 from by simp)]
        intro I _
        have := hsmall 0 (Nat.succ_pos _) I
        rw [← hc0] at this
        exact_mod_cast this
      exact_mod_cast this
    have hcr : ∀ I, ‖c0.coeff I‖ ≤ r := by
      intro I
      by_cases hI : I ∈ c0.support
      · have := Finset.le_sup (f := fun I => ‖c0.coeff I‖₊) hI
        rw [hrdef]; exact_mod_cast this
      · rw [MvPolynomial.mem_support_iff, not_not] at hI
        rw [hI, norm_zero]; exact hr0
    have hs1 : max (Desingularization.NonarchimedeanAnalysis.supNorm (evalAtPointAndVar ξ w Q)) r < 1 := max_lt hlt hr1
    have hs0 : 0 ≤ max (Desingularization.NonarchimedeanAnalysis.supNorm (evalAtPointAndVar ξ w Q)) r := le_max_of_le_right hr0
    have hcoef : ∀ J, ‖coeff J (evalAtPointAndVar ξ w Q.divX * w)‖ ≤ max (Desingularization.NonarchimedeanAnalysis.supNorm (evalAtPointAndVar ξ w Q)) r := by
      intro J
      have e : evalAtPointAndVar ξ w Q.divX * w = evalAtPointAndVar ξ w Q - MvPolynomial.aeval ξ c0 := by rw [hdec Q]; ring
      rw [e, map_sub]
      exact (norm_sub_le_max _ _).trans
        (max_le_max (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hbQ Q hQ) J) (norm_coeff_aeval_le hξ c0 hr0 hcr J))
    have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hs0 hcoef
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul (hbQ _ (hdiv Q hQ)) hwb, hw1, mul_one] at h
    exact h.trans_lt hs1

private theorem not_supNorm_aeval_cons_lt_one {ξ : Fin m → MvPowerSeries (Fin m) P} (hcw : Desingularization.LogResolution.FiberSystems.ReductionsAlgIndependent ξ)
    {w : MvPowerSeries (Fin m) P} (hwb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs w) (hw1 : Desingularization.NonarchimedeanAnalysis.supNorm w = 1)
    (hwlt : ∀ J, ‖coeff J w‖ < 1) (G0 : MvPolynomial (Fin (m + 1)) P) (hG1 : ∀ I, ‖G0.coeff I‖ ≤ 1)
    (hGu : ∃ I, ‖G0.coeff I‖ = 1)
    (hlt : Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (Fin.cons w ξ : Fin (m + 1) → MvPowerSeries (Fin m) P) G0) < 1) :
    False := by
  classical
  set Q := MvPolynomial.finSuccEquiv P m G0 with hQdef
  have hQc : ∀ n I, (Q.coeff n).coeff I = G0.coeff (Finsupp.cons n I) := fun n I =>
    MvPolynomial.finSuccEquiv_coeff_coeff I G0 n
  have hex : ∃ n, ∃ I, ‖(Q.coeff n).coeff I‖ = 1 := by
    obtain ⟨I0, hI0⟩ := hGu
    refine ⟨I0 0, I0.tail, ?_⟩
    rw [hQc, Finsupp.cons_tail]; exact hI0
  refine not_supNorm_polynomialEval_lt_one hcw hwb hw1 hwlt (Nat.find hex) Q (fun n I => by rw [hQc]; exact hG1 _)
    (fun n hn I => lt_of_le_of_ne (by rw [hQc]; exact hG1 _) fun h => Nat.find_min hex hn ⟨I, h⟩)
    (Nat.find_spec hex) ?_
  rw [← aeval_fin_cons_eq_eval_finSuccEquiv]; exact hlt

end

private theorem exists_finset_subfield_closure_union_eq_top {L : Type u} [Field L] (κM : Subfield L) (hess : Algebra.EssFiniteType κM L) :
    ∃ S : Finset L, Subfield.closure ((κM : Set L) ∪ (S : Set L)) = ⊤ := by
  obtain ⟨T, hT⟩ := hess.cond
  refine ⟨T, eq_top_iff.2 fun t _ => ?_⟩
  set F := Subfield.closure ((κM : Set L) ∪ (T : Set L))
  have hA : ∀ a ∈ Algebra.adjoin κM (T : Set L), a ∈ F := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Subfield.subset_closure (Or.inr hx)
    | algebraMap r => exact Subfield.subset_closure (Or.inl r.2)
    | add x y _ _ hx hy => exact F.add_mem hx hy
    | mul x y _ _ hx hy => exact F.mul_mem hx hy
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective
    ((IsUnit.submonoid L).comap (algebraMap (Algebra.adjoin κM (T : Set L)) L)) t
  have hspec := IsLocalization.mk'_spec L a s
  simp only at hs
  rw [hs] at hspec
  have hs0 : ((s : Algebra.adjoin κM (T : Set L)) : L) ≠ 0 := (s.2 : IsUnit _).ne_zero
  have ht : t = (a : L) / (s : L) := by rw [eq_div_iff hs0]; exact hspec
  rw [ht]
  exact F.div_mem (hA _ a.2) (hA _ (s : Algebra.adjoin κM (T : Set L)).2)

section
variable {k : Type u} [Field k] {p : ℕ} {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ} (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P)

noncomputable def hullBaseEmbedding : P →+* G.E := G.ψ.comp (algebraMap P G.O)

theorem coe_algebraMap (a : P) : ((algebraMap P G.O a : G.O) : MvPowerSeries (Fin m) P) = C a := by
  rw [Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply]; rfl

theorem norm_hullBaseEmbedding (a : P) : ‖hullBaseEmbedding G a‖ = ‖a‖ := by
  show ‖G.ψ (algebraMap P G.O a)‖ = ‖a‖
  rw [G.iso, coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

noncomputable def hullBaseRange : Subfield G.E := (hullBaseEmbedding G).fieldRange

theorem isClosed_hullBaseRange [CompleteSpace P] : IsClosed (hullBaseRange G : Set G.E) := by
  have hiso : Isometry (hullBaseEmbedding G) := AddMonoidHomClass.isometry_of_norm (hullBaseEmbedding G) (norm_hullBaseEmbedding G)
  have e : (hullBaseRange G : Set G.E) = Set.range (hullBaseEmbedding G) := by
    ext z; simp [hullBaseRange]
  rw [e]; exact hiso.isUniformInducing.isComplete_range.isClosed

noncomputable def hullSeriesHom (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (hO : ∀ h, Ψ h ∈ G.O) : L →+* G.E :=
  G.ψ.comp ((Ψ : L →+* MvPowerSeries (Fin m) P).codRestrict G.O hO)

theorem hullSeriesHom_apply (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (hO : ∀ h, Ψ h ∈ G.O) (h : L) :
    hullSeriesHom G Ψ hO h = G.ψ ⟨Ψ h, hO h⟩ := rfl

noncomputable def hullApproxHom (η : L →ₐ[k] P) (κM : Subfield L) : κM →+* G.E :=
  (hullBaseEmbedding G).comp ((η : L →+* P).comp κM.subtype)

theorem hullSeriesHom_apply_of_mem {B : IntermediateField k L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hctr : Desingularization.LogResolution.FiberSystems.IsContractingPolydisc B η Ψ) (hO : ∀ h, Ψ h ∈ G.O) (b : L) (hb : b ∈ B) :
    hullSeriesHom G Ψ hO b = hullBaseEmbedding G (η b) := by
  show G.ψ ⟨Ψ b, hO b⟩ = G.ψ (algebraMap P G.O (η b))
  congr 1; apply Subtype.ext; rw [coe_algebraMap]; exact hctr.cst b hb

theorem embedding_mem_closure_of_mem_spanRange {B : IntermediateField k L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hctr : Desingularization.LogResolution.FiberSystems.IsContractingPolydisc B η Ψ) (hO : ∀ h, Ψ h ∈ G.O) (s : MvPowerSeries (Fin m) P)
    (hs : s ∈ Desingularization.LogResolution.FiberSystems.spanRange Ψ) (hsO : s ∈ G.O) :
    G.ψ ⟨s, hsO⟩ ∈ Subfield.closure ((hullBaseRange G : Set G.E) ∪ Set.range (hullSeriesHom G Ψ hO)) := by
  have hbd : ∀ s ∈ Desingularization.LogResolution.FiberSystems.spanRange Ψ, s ∈ G.O := fun s hs =>
    (G.O_eq s).2 (Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds.hasBoundedCoeffs_of_mem_spanRange hctr.contr hs)
  suffices ∀ s (hs : s ∈ Desingularization.LogResolution.FiberSystems.spanRange Ψ), G.ψ ⟨s, hbd s hs⟩ ∈
      Subfield.closure ((hullBaseRange G : Set G.E) ∪ Set.range (hullSeriesHom G Ψ hO)) from this s hs
  intro s hs
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    exact Subfield.subset_closure (Or.inr ⟨h, rfl⟩)
  | zero =>
    rw [show (⟨0, hbd 0 (Submodule.zero_mem _)⟩ : G.O) = 0 from rfl, map_zero]; exact Subfield.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, hbd _ (Submodule.add_mem _ hx hy)⟩ : G.O) = ⟨x, hbd x hx⟩ + ⟨y, hbd y hy⟩ from rfl, map_add]
    exact Subfield.add_mem _ ihx ihy
  | smul a x hx ih =>
    rw [show (⟨a • x, hbd _ (Submodule.smul_mem _ a hx)⟩ : G.O) = algebraMap P G.O a * ⟨x, hbd x hx⟩ from
      Subtype.ext (by simp [Algebra.smul_def]), map_mul]
    exact Subfield.mul_mem _ (Subfield.subset_closure (Or.inl ⟨a, rfl⟩)) ih

theorem exists_isPBasis_subfield_of_isContractingPolydisc [Fact p.Prime] [CharP k p] {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hctr : Desingularization.LogResolution.FiberSystems.IsContractingPolydisc B η Ψ) (hO : ∀ h, Ψ h ∈ G.O)
    (hAP : HasTriviallyValuedCoeffSubfield k p B η Ψ) :
    ∃ (κM : Subfield L) (e : ℕ) (ss : Fin e → κM), Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p ss ∧
      (∃ S : Finset L, Subfield.closure ((κM : Set L) ∪ (S : Set L)) = ⊤) ∧
      (∀ c, ‖hullApproxHom G η κM c‖ ≤ 1) ∧ ∃ ρ0 : ℝ, ρ0 < 1 ∧ ∀ c : κM, ‖hullSeriesHom G Ψ hO c - hullApproxHom G η κM c‖ ≤ ρ0 := by
  classical
  obtain ⟨κM, e0, e'', s0, ss, ρ, hρ, hpbκ, hs0B, hess, htriv, hH3⟩ := hAP
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have : CharP κM p := RingHom.charP κM.subtype Subtype.val_injective p
  have hη1 : ∀ c : κM, ‖η (c : L)‖ ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (htriv c hc).le
  refine ⟨κM, e0 + e'', fun i => Sum.elim s0 ss (finSumFinEquiv.symm i),
    isPBasis_comp_equiv finSumFinEquiv.symm hpbκ, exists_finset_subfield_closure_union_eq_top κM hess,
    fun c => by rw [hullApproxHom, RingHom.comp_apply, norm_hullBaseEmbedding]; exact hη1 c,
    max ρ 0, max_lt hρ one_pos, fun c => ?_⟩
  have hbdd : ∀ h : L, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h - C (η h)) := fun h =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨_, hctr.contr h⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have hlnk : ∀ (c : κM) J, ‖coeff J (Ψ c - C (η c))‖ ≤ max ρ 0 := by
    intro c J
    refine norm_coeff_sub_C_le_of_isPBasis (p := p) ((Ψ : L →+* MvPowerSeries (Fin m) P).comp κM.subtype)
      ((η : L →+* P).comp κM.subtype) (fun c => hctr.const c) (fun c J => (hctr.contr c J).trans (hη1 c))
      hη1 hpbκ (le_max_right _ _) ?_ c J
    rintro (i | i) J
    · show ‖coeff J (Ψ (s0 i) - C (η (s0 i)))‖ ≤ max ρ 0
      rw [hctr.cst _ (hs0B i), sub_self, map_zero, norm_zero]; exact le_max_right _ _
    · show ‖coeff J (Ψ (ss i) - C (η (ss i)))‖ ≤ max ρ 0
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hbdd _) J).trans ((hH3 i).trans (le_max_left _ _))
  have e1 : hullSeriesHom G Ψ hO c - hullApproxHom G η κM c = G.ψ ⟨Ψ c - C (η c), (G.O_eq _).2 (hbdd c)⟩ := by
    rw [hullSeriesHom_apply, hullApproxHom, RingHom.comp_apply, hullBaseEmbedding, RingHom.comp_apply, ← map_sub]
    congr 1
  rw [e1, G.iso]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (le_max_right _ _) (hlnk c)

end

theorem supNormAttained_of_hasTriviallyValuedCoeffSubfield {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) (hReductionRelation : ExistsReductionRelation.{u} p)
    {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P] {m l : ℕ}
    (tb : Fin l → L) (y : Fin m → L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y))
    (hctr : Desingularization.LogResolution.FiberSystems.IsContractingPolydisc (IntermediateField.adjoin k (Set.range tb)) η Ψ)
    (hAP : HasTriviallyValuedCoeffSubfield k p (IntermediateField.adjoin k (Set.range tb)) η Ψ) (hJ : Desingularization.LogResolution.FiberSystems.ExistsIndependentCoordsInSpan Ψ) :
    Desingularization.LogResolution.FiberSystems.SupNormAttained Ψ := by
  classical
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have : CompleteSpace P := Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion.completeSpace_of_sphericallyComplete hbig.sph
  obtain ⟨G⟩ := hGaussField m P hbig
  have : CharP G.E p := charP_of_injective_ringHom (hullBaseEmbedding G).injective p
  have hO : ∀ h, Ψ h ∈ G.O := fun h => (G.O_eq _).2 ⟨_, hctr.contr h⟩
  obtain ⟨κM, e, ss, hpbs, hfg, hal1, ρ0, hρ0, hlnk⟩ := exists_isPBasis_subfield_of_isContractingPolydisc G hctr hO hAP
  let D : DenseModelData p (hullBaseRange G) L := DenseModelData.ofSinglePBasis κM e ss hpbs hfg l m tb y hpb (hullSeriesHom G Ψ hO)
    (fun i => by rw [hullSeriesHom_apply_of_mem G hctr hO _ (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)]; exact ⟨_, rfl⟩)
    (hullApproxHom G η κM) (fun c => ⟨_, rfl⟩) hal1 ρ0 hρ0 hlnk
  have hbd : ∀ s ∈ Desingularization.LogResolution.FiberSystems.spanRange Ψ, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs s := fun s hs => Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds.hasBoundedCoeffs_of_mem_spanRange hctr.contr hs
  have hF : ∀ s (hs : s ∈ Desingularization.LogResolution.FiberSystems.spanRange Ψ), G.ψ ⟨s, (G.O_eq s).2 (hbd s hs)⟩ ∈ D.completedCompositum := fun s hs =>
    subset_closure (embedding_mem_closure_of_mem_spanRange G hctr hO s hs _)
  intro z hz
  by_cases hz0 : z = 0
  · exact ⟨0, by simp [hz0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]⟩
  have hzb := hbd z hz
  have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos hzb hz0
  obtain ⟨a, ha⟩ := hbig.onto _ hs.le
  have ha0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at ha; linarith
  have hwSp : a⁻¹ • z ∈ Desingularization.LogResolution.FiberSystems.spanRange Ψ := Submodule.smul_mem _ _ hz
  have hwb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a⁻¹ • z) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ hzb
  have hw1 : Desingularization.NonarchimedeanAnalysis.supNorm (a⁻¹ • z) = 1 := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ hzb, norm_inv, ha]; field_simp
  by_contra hno
  have hwlt : ∀ J, ‖coeff J (a⁻¹ • z)‖ < 1 := by
    intro J
    refine lt_of_le_of_ne (hw1 ▸ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hwb J) fun h1 => hno ⟨J, ?_⟩
    rw [coeff_smul, norm_mul, norm_inv, ha] at h1
    field_simp at h1
    linarith
  obtain ⟨ξ, hξSp, hcw⟩ := hJ
  let av : Fin (m + 1) → MvPowerSeries (Fin m) P := Fin.cons (a⁻¹ • z) ξ
  have havSp : ∀ i, av i ∈ Desingularization.LogResolution.FiberSystems.spanRange Ψ := fun i => Fin.cases hwSp hξSp i
  have havI : ∀ i J, ‖coeff J (av i)‖ ≤ 1 := fun i => Fin.cases (fun J => (hwlt J).le) hcw.1 i
  let aE : Fin (D.m + 1) → G.E := fun i => G.ψ ⟨av i, (G.O_eq _).2 (hbd _ (havSp i))⟩
  obtain ⟨Gp, hGc, hGu, hGlt⟩ := hReductionRelation G.E (hullBaseRange G) (isClosed_hullBaseRange G) L D aE fun i =>
    ⟨hF _ (havSp i), by rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (havI i)⟩
  have hGr : Gp ∈ Set.range (MvPolynomial.map (hullBaseEmbedding G)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    obtain ⟨b, hb⟩ := (hGc I).1
    exact ⟨b, hb⟩
  obtain ⟨G0, rfl⟩ := hGr
  have hG0c : ∀ I, ‖G0.coeff I‖ = ‖(MvPolynomial.map (hullBaseEmbedding G) G0).coeff I‖ := fun I => by
    rw [MvPolynomial.coeff_map, norm_hullBaseEmbedding]
  have heval : MvPolynomial.eval aE (MvPolynomial.map (hullBaseEmbedding G) G0) =
      G.ψ (MvPolynomial.aeval (fun i => (⟨av i, (G.O_eq _).2 (hbd _ (havSp i))⟩ : G.O)) G0) := by
    rw [MvPolynomial.eval_map]
    exact (MvPolynomial.eval₂_comp_left G.ψ (algebraMap P G.O) _ G0).symm
  have hcoe : ((MvPolynomial.aeval (fun i => (⟨av i, (G.O_eq _).2 (hbd _ (havSp i))⟩ : G.O)) G0 : G.O) :
      MvPowerSeries (Fin m) P) = MvPolynomial.aeval av G0 :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨av i, (G.O_eq _).2 (hbd _ (havSp i))⟩ : G.O))
      G.O.val) G0
  rw [heval, G.iso, hcoe] at hGlt
  obtain ⟨I0, hI0⟩ := hGu
  exact not_supNorm_aeval_cons_lt_one hcw hwb hw1 hwlt G0 (fun I => (hG0c I).trans_le (hGc I).2) ⟨I0, (hG0c I0).trans hI0⟩ hGlt

theorem supNormAttainedOfCoeffSubfield_of_gaussFieldExists {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) (hReductionRelation : ExistsReductionRelation.{u} p) :
    SupNormAttainedOfCoeffSubfield k p := by
  intro L P _ _ _ _ _ m l tb y η Ψ hbig hpb hfib _ hAP hJ
  exact supNormAttained_of_hasTriviallyValuedCoeffSubfield hGaussField hReductionRelation tb y η Ψ hbig hpb hfib.ctr hAP hJ

section
open Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k : Type u} [Field k] {p : ℕ}

theorem norm_jacobian_le_and_exists_recentered (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) {L P : Type u} [Field L] [Algebra k L]
    [NormedField P] [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L}
    {y : Fin m → L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (hF : IsFiberSystem B y η Ψ) (a : Fin m → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun i => Ψ (y i))‖ ≤ ‖jacobianAtOrigin fun i => Ψ (y i)‖ ∧
    (‖jacobianAtOrigin fun i => Ψ (y i)‖ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun i => Ψ (y i))‖ →
      ∃ (g : P ≃ₐ[k] P) (τ : Fin m → MvPowerSeries (Fin m) P)
        (Ψa : L →ₐ[k] MvPowerSeries (Fin m) P), Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h)) ∧
        Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ (∀ l, constantCoeff (τ l) = a l) ∧
        (∀ h, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Ψ h) = map (g : P →+* P) (Ψ h)) ∧
        (∀ h, Ψa h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => C (a l) + X l) (Ψ h)) ∧
        IsFiberSystem B y ((g : P →ₐ[k] P).comp η) Ψa) := by
  have : CompleteSpace P := Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.completeSpace_of_sphericallyComplete hP.sph
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  obtain ⟨g, hg, hgη⟩ := exists_trivialOnGraded_algEquiv_apply_eq_evalTsum hL hP hF.ctr ha
  obtain ⟨ΨG, hΨG, hGfib⟩ := Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.exists_isFiberSystem_map hF P (g : P →ₐ[k] P) (isIsometric_of_trivialOnGraded hg)
  have hctr := isContractingPolydisc_translateAlgHom hF.ctr hρ0 hρ1 hρ hg hgη
  have hV3 := Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.norm_jacobianAtOrigin_le_and_isFiberSystem hGfib _ hctr
  have hlinG : ‖jacobianAtOrigin fun i => ΨG (y i)‖ = ‖jacobianAtOrigin fun i => Ψ (y i)‖ := by
    have : (jacobianAtOrigin fun i => ΨG (y i)) = g (jacobianAtOrigin fun i => Ψ (y i)) := by
      simp only [hΨG]; exact jacobianAtOrigin_map _ _
    rw [this]; exact isIsometric_of_trivialOnGraded hg _
  have hlin := jacobianAtOrigin_translateAlgHom hF.ctr hρ0 hρ1 hρ ha y
  refine ⟨?_, fun hge => ?_⟩
  · rw [← hlin, ← hlinG]; exact hV3.1
  · have hfa := hV3.2 (by rw [hlinG, hlin]; exact hge)
    obtain ⟨τ₃, hτ₃, hτeq⟩ := hfa.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) ΨG
      (by rw [AlgHom.id_comp]; exact hGfib.ctr)
    have hτeq' : ∀ h, ΨG h = subst τ₃ (translateAlgHom hF.ctr hρ0 hρ1 hρ h) := fun h => by
      rw [hτeq h]; congr 1
    have hchain : (jacobianAtOrigin fun i => ΨG (y i)) =
        (jacobianAtOrigin fun i => translateAlgHom hF.ctr hρ0 hρ1 hρ (y i)) * jacobianAtOrigin τ₃ := by
      simp only [hτeq']; exact jacobianAtOrigin_subst (fun l => (hτ₃ l).2) _
    have hne : (jacobianAtOrigin fun i => Ψ (y i)) ≠ 0 := hF.et
    have heq : ‖jacobianAtOrigin fun i => translateAlgHom hF.ctr hρ0 hρ1 hρ (y i)‖ = ‖jacobianAtOrigin fun i => Ψ (y i)‖ := by
      rw [hlin]; exact le_antisymm (by rw [← hlin, ← hlinG]; exact hV3.1) hge
    have hτ1 : ‖jacobianAtOrigin τ₃‖ = 1 := by
      have h1 := congrArg norm hchain
      rw [norm_mul, hlinG, heq] at h1
      exact ((mul_eq_left₀ (norm_ne_zero_iff.2 hne)).1 h1.symm)
    refine ⟨g, fun l => C (a l) + τ₃ l, translateAlgHom hF.ctr hρ0 hρ1 hρ, hg, hgη, ⟨fun l =>
      ⟨hasIntegralCoeffs_C_add (ha l).le (fun I => (hτ₃ l).1 I) (hτ₃ l).2, ?_⟩, ?_⟩, fun l => ?_, fun h => ?_,
      fun h => rfl, hfa⟩
    · simp [(hτ₃ l).2]; exact ha l
    · rw [jacobian_C_add, constantCoeff_jacobian]; exact hτ1
    · simp [(hτ₃ l).2]
    · rw [← subst_comp_translate ha (fun l => fun I => (hτ₃ l).1 I) (fun l => (hτ₃ l).2)
        (hasBoundedCoeffs_of_isContractingPolydisc hF.ctr h), ← translateAlgHom_apply hF.ctr hρ0 hρ1 hρ h, ← hτeq' h, hΨG h]
      rfl

theorem hasConstantNorm_jacobian_of_isFiberSystem (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) {L P : Type u} [Field L] [Algebra k L] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {y : Fin m → L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hF : IsFiberSystem B y η Ψ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Ψ (y a)) := by
  have : CompleteSpace P := Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.completeSpace_of_sphericallyComplete hP.sph
  refine ⟨by rw [constantCoeff_jacobian]; exact hF.et, fun I => ?_⟩
  rw [constantCoeff_jacobian]
  exact norm_coeff_le_of_norm_evalTsum_le hP (hasBoundedCoeffs_jacobian fun x => hasBoundedCoeffs_of_isContractingPolydisc hF.ctr _)
    (fun a ha => (norm_jacobian_le_and_exists_recentered hL hP hF a ha).1) I

theorem exists_isFiberSystem_of_isTaylorMap {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u})
    {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P] {m : ℕ}
    (B : IntermediateField k L) (y : Fin m → L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hF : IsFiberSystem B y η Ψ)
    (O : Subalgebra P (MvPowerSeries (Fin m) P)) (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hΨ : ∀ h, Ψ h ∈ O)
    (hX : ∀ l, X l ∈ O) (E : Type u) [NormedField E] [IsUltrametricDist E] (ψ : O →+* E) (m' : ℕ)
    (z' : Fin m' → E) (T : E →+* MvPowerSeries (Fin m ⊕ Fin m') E)
    (hψ : ∀ f : O, ‖ψ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) P))
    (_hPB : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun l => ψ ⟨X l, hX l⟩) z')) (hT : IsTaylorMap (Sum.elim (fun l => ψ ⟨X l, hX l⟩) z') T) :
    (∀ f : O, Desingularization.NonarchimedeanAnalysis.VarsSubset (Set.range Sum.inl) (T (ψ f))) ∧ (∀ h, ‖ψ ⟨Ψ h, hΨ h⟩‖ = ‖η h‖) ∧
    ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (ξ : E →+* Q) (i : P →ₐ[k] Q)
      (g : Q ≃ₐ[k] Q), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q → IsIsometric ξ → IsIsometric g → (∀ c, ξ (ψ (algebraMap P O c)) = i c) →
      (∀ h, g (i (η h)) = ξ (ψ ⟨Ψ h, hΨ h⟩)) →
      ∃ (η₁ : L →ₐ[k] Q) (Ψ₁ : L →ₐ[k] MvPowerSeries (Fin m) Q), (∀ h, η₁ h = ξ (ψ ⟨Ψ h, hΨ h⟩)) ∧
        (∀ h I, coeff I (Ψ₁ h) = ξ (coeff (Finsupp.mapDomain Sum.inl I) (T (ψ ⟨Ψ h, hΨ h⟩)))) ∧
        IsFiberSystem B y η₁ Ψ₁ := by
  have : IsAlgClosed P := hP.ac
  have : CompleteSpace P := Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.completeSpace_of_sphericallyComplete hP.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E p :=
    charP_of_injective_ringHom (((ψ.comp (algebraMap P O)).comp (algebraMap k P)).injective) p
  refine ⟨fun f => varsSubset_range_inl_isTaylorMap p hO hX ψ z' hT f, fun h => ?_, ?_⟩
  · rw [hψ]; exact supNorm_eq_of_isContractingPolydisc hF.ctr h
  intro Q _ _ _ ξ i g hQ hξ hg hξi hgη
  have hi : IsIsometric i := fun c => by
    rw [← hξi, hξ, hψ, coe_algebraMap_subalgebra, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
  let i' : P →ₐ[k] Q := (g : Q →ₐ[k] Q).comp i
  have hi' : IsIsometric i' := fun c => by
    show ‖g (i c)‖ = ‖c‖; rw [hg, hi]
  obtain ⟨Ψ'', hΨ'', hfib''⟩ := Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.exists_isFiberSystem_map hF Q i' hi'
  let ΨO : L →+* O := (Ψ : L →+* MvPowerSeries (Fin m) P).codRestrict O.toSubsemiring hΨ
  let R : L →+* MvPowerSeries (Fin m) Q := (map ξ).comp
    (((killCompl (R := E) (Function.Embedding.inl (α := Fin m) (β := Fin m'))).toRingHom).comp
      (T.comp (ψ.comp ΨO)))
  have hR : ∀ h, R h = map ξ (killCompl Function.Embedding.inl (T (ψ ⟨Ψ h, hΨ h⟩))) :=
    fun h => rfl
  have hcomm : ∀ c : k, (⟨Ψ (algebraMap k L c), hΨ _⟩ : O) = algebraMap P O (algebraMap k P c) :=
    fun c => Subtype.ext (by
      rw [coe_algebraMap_subalgebra]; show Ψ (algebraMap k L c) = _; rw [AlgHom.commutes, algebraMap_mvPowerSeries_apply])
  let Ψ₁ : L →ₐ[k] MvPowerSeries (Fin m) Q :=
    { R with
      commutes' := fun c => by
        show R (algebraMap k L c) = _
        rw [hR, hcomm c, isTaylorMap_apply_algebraMap p ψ hT, killCompl_C, map_C, hξi, AlgHom.commutes,
          algebraMap_mvPowerSeries_apply] }
  have hΨ₁ : ∀ h, Ψ₁ h = map ξ (killCompl Function.Embedding.inl (T (ψ ⟨Ψ h, hΨ h⟩))) :=
    fun h => rfl
  have hctr : IsContractingPolydisc B (i'.comp η) Ψ₁ :=
    { const := fun h => by
        show constantCoeff (Ψ₁ h) = g (i (η h))
        rw [hΨ₁, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_killCompl,
          Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, hT.const, hgη]
      contr := fun h I => by
        show ‖coeff I (Ψ₁ h)‖ ≤ ‖g (i (η h))‖
        rw [hΨ₁, coeff_map, hξ, coeff_killCompl, hgη, hξ]
        exact hT.le _ _
      cst := fun b hb => by
        show Ψ₁ b = C (g (i (η b)))
        have hb' : (⟨Ψ b, hΨ b⟩ : O) = algebraMap P O (η b) :=
          Subtype.ext (by rw [coe_algebraMap_subalgebra]; exact hF.ctr.cst b hb)
        rw [hΨ₁, hb', isTaylorMap_apply_algebraMap p ψ hT, killCompl_C, map_C, hgη, hb'] }
  have hjO : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => Ψ (y a)) ∈ O := (hO _).2 (hasBoundedCoeffs_jacobian fun x => hasBoundedCoeffs_of_isContractingPolydisc hF.ctr _)
  let M : Matrix (Fin m) (Fin m) O := Matrix.of fun a b => pderivAddHom hO b ⟨Ψ (y a), hΨ _⟩
  have hj : (⟨Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => Ψ (y a)), hjO⟩ : O) = M.det := by
    apply Subtype.ext
    show _ = (O.val : O →+* MvPowerSeries (Fin m) P) M.det
    rw [RingHom.map_det]; rfl
  have hlin1 : (jacobianAtOrigin fun a => Ψ₁ (y a)) = ξ (ψ ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => Ψ (y a)), hjO⟩) := by
    rw [hj, ← RingHom.comp_apply, RingHom.map_det]
    unfold jacobianAtOrigin
    congr 1
    ext a b
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, M, RingHom.comp_apply]
    rw [hΨ₁, coeff_map, coeff_killCompl, Finsupp.embDomain_single]
    congr 1
    exact coeff_single_inl_isTaylorMap_eq_pderivAddHom p hO hX ψ z' hT b _
  have hC := hasConstantNorm_jacobian_of_isFiberSystem hL hP hF
  have hnorm : ‖jacobianAtOrigin fun a => Ψ₁ (y a)‖ = ‖jacobianAtOrigin fun a => Ψ (y a)‖ := by
    rw [hlin1, hξ, hψ]
    show Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Ψ (y a)) = _
    rw [supNorm_eq_norm_constantCoeff_of_hasConstantNorm hC, constantCoeff_jacobian]
  have hnorm'' : ‖jacobianAtOrigin fun a => Ψ'' (y a)‖ = ‖jacobianAtOrigin fun a => Ψ (y a)‖ := by
    simp only [hΨ'']; rw [jacobianAtOrigin_map]; exact hi' _
  refine ⟨i'.comp η, Ψ₁, fun h => hgη h, fun h I => ?_, ?_⟩
  · rw [hΨ₁, coeff_map, coeff_killCompl, Finsupp.embDomain_eq_mapDomain]; rfl
  · exact (Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.norm_jacobianAtOrigin_le_and_isFiberSystem hfib'' Ψ₁ hctr).2
      (by rw [hnorm, hnorm''])

end

section
open Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem denseOrbit_of_card_lt_normResidueField (hTM : TensorNormMultiplicative.{u}) (hUE : SmallExtensionEmbeds.{u})
    (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u})
    {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {m : ℕ} (hm : 0 < m)
    (B : IntermediateField k L) (y : Fin m → L) (η : L →ₐ[k] P)
    (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)
    (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hAtt : SupNormAttained Ψ) (hfib : IsFiberSystem B y η Ψ) (hCC : NormCoeffLt η Ψ)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q) (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q)
    (hi : IsIsometric i) (hcard : #(MvPowerSeries (Fin m) P) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q))
    (Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q) (hΨ' : ∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) :
    DenseOrbit B (i.comp η) Ψ' := by
  classical
  intro r c h
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : IsAlgClosed P := hbig.ac
  haveI : IsAlgClosed Q := hQ.ac
  haveI : PerfectRing P p := PerfectField.toPerfectRing p
  obtain ⟨G⟩ := hGaussField m P hbig
  haveI : CharP G.E p := charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p
  have hΨb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h) := fun h => ⟨_, hfib.ctr.contr h⟩
  have hΨO : ∀ h, Ψ h ∈ G.O := fun h => (G.O_eq _).2 (hΨb h)
  let ΨO : L →+* G.O := (Ψ : L →+* MvPowerSeries (Fin m) P).codRestrict G.O hΨO
  have hΨOv : ∀ h, ΨO h = ⟨Ψ h, hΨO h⟩ := fun h => rfl
  have hcoeAlg : ∀ a : P, ((algebraMap P G.O a : G.O) : MvPowerSeries (Fin m) P) = C a := by
    intro a; rw [Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply]; rfl
  let iE : P →+* G.E := G.ψ.comp (algebraMap P G.O)
  have hiE : IsIsometric iE := fun a => by
    show ‖G.ψ (algebraMap P G.O a)‖ = ‖a‖
    rw [G.iso, hcoeAlg, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
  obtain ⟨d, y', D, -, h1, ho, hD⟩ := exists_orthonormal_family_of_sphericallyComplete hbig.sph hbig.onto G.O G.O_eq G.E G.ψ G.iso (spanRange Ψ)
    hAtt (fun s => Ψ (h s)) (fun s => Submodule.subset_span ⟨h s, rfl⟩) (fun s => hΨb _)
  let yO : Fin d → G.O := fun b => ⟨y' b, (G.O_eq _).2 ⟨1, h1 b⟩⟩
  let c' : Fin d → Q := fun b => ∑ s, c s * i (D s b)
  have hsumO : ∀ c0 : Fin d → P, ((∑ b, c0 b • yO b : G.O) : MvPowerSeries (Fin m) P) =
      ∑ b, c0 b • y' b := by
    intro c0; simp [yO]
  have hx : ∀ (c0 : Fin d → P) s, ‖c0 s‖ ≤ ‖∑ s', iE (c0 s') * G.ψ (yO s')‖ := by
    intro c0 s
    have e1 : ∑ s', iE (c0 s') * G.ψ (yO s') = G.ψ (∑ s', c0 s' • yO s') := by
      simp only [map_sum, Algebra.smul_def, map_mul, iE, RingHom.coe_comp, Function.comp_apply]
    rw [e1, G.iso, hsumO]
    obtain ⟨J, hJ'⟩ := ho c0 s
    exact hJ'.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun b _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨1, h1 b⟩) J)
  haveI : Infinite (MvPowerSeries (Fin m) P) := by
    haveI := infinite_finsupp_fin hm
    refine Infinite.of_injective (fun I : Fin m →₀ ℕ => (MvPowerSeries.monomial I (1 : P) : MvPowerSeries (Fin m) P))
      fun I J hImageEq => ?_
    have := congrArg (coeff I) hImageEq
    simp only at this
    rw [coeff_monomial, coeff_monomial, if_pos rfl] at this
    split_ifs at this with h'
    · exact h'
    · exact absurd this one_ne_zero
  have hPκ : #P ≤ #(MvPowerSeries (Fin m) P) :=
    Cardinal.mk_le_of_injective (f := fun a : P => (C a : MvPowerSeries (Fin m) P)) fun a b hab => by
      simpa using congrArg (coeff 0) hab
  have hωκ : ℵ₀ ≤ #(MvPowerSeries (Fin m) P) := Cardinal.aleph0_le_mk _
  obtain ⟨ξ, hξ, hξc, hξo⟩ := exists_isometric_ringHom_extending_norm_le ⟨hbig.ac, hbig.sph, hbig.onto⟩ ⟨hQ.ac, hQ.sph, hQ.onto⟩
    hTM hUE G.E iE hiE (i : P →+* Q) hi (fun b => G.ψ (yO b)) hx c' _ (mk_field_le_mk_mvPowerSeries hm G) hPκ hωκ hcard
  have hΨalg : ∀ a : k, ΨO (algebraMap k L a) = algebraMap P G.O (algebraMap k P a) := by
    intro a; apply Subtype.ext
    show Ψ (algebraMap k L a) = _
    rw [hcoeAlg, Ψ.commutes, MvPowerSeries.algebraMap_apply]
  let η₁ : L →ₐ[k] Q :=
    { toRingHom := ξ.comp (G.ψ.comp ΨO)
      commutes' := fun a => by
        show ξ (G.ψ (ΨO (algebraMap k L a))) = algebraMap k Q a
        rw [hΨalg]; exact (hξc _).trans (i.commutes a) }
  have hnear : ∀ h' : L, h' ≠ 0 → ‖η₁ h' - (i.comp η) h'‖ < ‖(i.comp η) h'‖ := by
    intro h' hh
    have e1 : (i.comp η) h' = ξ (iE (η h')) := (hξc _).symm
    have e2 : η₁ h' - (i.comp η) h' = ξ (G.ψ (ΨO h' - algebraMap P G.O (η h'))) := by
      rw [e1, map_sub, map_sub]; rfl
    rw [e2, hξ, G.iso]
    have e3 : ((ΨO h' - algebraMap P G.O (η h') : G.O) : MvPowerSeries (Fin m) P) =
        Ψ h' - C (η h') := by
      rw [AddSubgroupClass.coe_sub, hcoeAlg]; rfl
    rw [e3, AlgHom.comp_apply, hi]
    exact supNorm_sub_C_lt_norm hfib.ctr hAtt hCC hh
  obtain ⟨ρ, hρG, hρη⟩ := exists_algEquiv_trivialOnGraded_comp_eq hQ.sph hL (i.comp η) η₁ hnear
  have hρiso : IsIsometric ρ := Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds.isIsometric_of_trivialOnGraded ρ hρG
  have hX : ∀ l, (X l : MvPowerSeries (Fin m) P) ∈ G.O := fun l => (G.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)
  have huX : ∀ l, G.ψ ⟨X l, hX l⟩ = G.ψ (G.u l) :=
    fun l => congrArg G.ψ (Subtype.ext (G.u_eq l).symm)
  have hOrthonormalPBasis : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun l => G.ψ ⟨X l, hX l⟩) (Fin.elim0 : Fin 0 → G.E)) := by
    have := isOrthonormalPBasis_comp G.opb (Equiv.sumEmpty (Fin m) (Fin 0))
    convert this using 1
    funext j
    rcases j with l | j
    · simp [huX]
    · exact j.elim0
  have hTay : IsTaylorMap (Sum.elim (fun l => G.ψ ⟨X l, hX l⟩) (Fin.elim0 : Fin 0 → G.E)) (taylorSumFinZero G.taylor) :=
    isTaylorMap_taylorSumFinZero _ G.taylor G.constantCoeff_taylor (fun l => by rw [huX]; exact G.taylor_coordinate l) G.norm_coeff_taylor_le
  obtain ⟨-, -, hgen⟩ := exists_isFiberSystem_of_isTaylorMap hL B y η Ψ hbig hfib G.O G.O_eq hΨO hX G.E G.ψ 0 Fin.elim0
    (taylorSumFinZero G.taylor) G.iso hOrthonormalPBasis hTay
  obtain ⟨η₁', Ψ₁, hη₁', hΨ₁c, hΨ₁F⟩ := hgen Q ξ i ρ hQ hξ hρiso hξc (fun h' => hρη h')
  have hη₁eq : η₁' = η₁ := AlgHom.ext fun h' => hη₁' h'
  rw [hη₁eq] at hΨ₁F
  let i' : P →ₐ[k] Q := (ρ : Q ≃ₐ[k] Q).toAlgHom.comp i
  have hi' : IsIsometric i' := fun a => by
    show ‖ρ (i a)‖ = ‖a‖
    rw [hρiso, hi]
  obtain ⟨Ψρ, hΨρ, hΨρF⟩ := Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.exists_isFiberSystem_map hfib Q i' hi'
  have hi'η : i'.comp η = η₁ := AlgHom.ext fun h' => hρη h'
  rw [hi'η] at hΨρF
  have hGh : FixesAndPreservesSupNorm B (i.comp η) Ψ' ρ := by
    refine ⟨hρG, fun b hb => ?_, fun r₀ c₀ h₀ => ?_⟩
    · rw [hρη]
      show ξ (G.ψ (ΨO b)) = i (η b)
      have : ΨO b = algebraMap P G.O (η b) := by
        apply Subtype.ext; show Ψ b = _; rw [hcoeAlg, hfib.ctr.cst b hb]
      rw [this]; exact hξc _
    · have hMaxContactCover := supNorm_sum_smul_taylor_eq_supNorm_map hbig.sph hbig.onto G Ψ hΨb hAtt (i : P →+* Q) hi ξ hξ hξc
        (fun h' => Ψ₁ h') (fun h' I => by rw [hΨ₁c, coeff_mapDomain_inl_taylorSumFinZero]) (fun s => ρ (c₀ s)) h₀
      have hfibeq := supNorm_sum_smul_eq_of_isFiberSystem hΨ₁F hΨρF (fun s => ρ (c₀ s)) h₀
      have hmapρ : ∑ s, ρ (c₀ s) • Ψρ (h₀ s) = map (ρ : Q →+* Q) (∑ s, c₀ s • Ψ' (h₀ s)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ext I
        simp [coeff_map, hΨρ, hΨ', coeff_smul, i']
      calc Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, ρ (c₀ s) • Ψ' (h₀ s))
          = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, ρ (c₀ s) • map (i : P →+* Q) (Ψ (h₀ s))) := by simp only [hΨ']
        _ = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, ρ (c₀ s) • Ψ₁ (h₀ s)) := hMaxContactCover.symm
        _ = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, ρ (c₀ s) • Ψρ (h₀ s)) := hfibeq.symm
        _ = Desingularization.NonarchimedeanAnalysis.supNorm (map (ρ : Q →+* Q) (∑ s, c₀ s • Ψ' (h₀ s))) := by rw [hmapρ]
        _ = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c₀ s • Ψ' (h₀ s)) := supNorm_map_of_isometry (ρ : Q →+* Q) (fun x => hρiso x) _
  refine ⟨ρ, hGh, ?_⟩
  have hΨOD : ∀ s, ΨO (h s) = ∑ b, D s b • yO b :=
    fun s => Subtype.ext (by rw [hsumO]; exact hD s)
  have hval1 : ∑ s, c s * ρ ((i.comp η) (h s)) = ∑ b, c' b * ξ (G.ψ (yO b)) := by
    simp only [hρη]
    show ∑ s, c s * ξ (G.ψ (ΨO (h s))) = _
    simp only [hΨOD, map_sum, Algebra.smul_def, map_mul]
    have e : ∀ s b, ξ (G.ψ (algebraMap P G.O (D s b))) = i (D s b) := fun s b => hξc _
    simp only [e]
    have := sum_smul_sum_smul_eq (Q := Q) (M := Q) c (fun s b => i (D s b)) (fun b => ξ (G.ψ (yO b)))
    simpa [smul_eq_mul] using this
  have hval2 : ∑ s, c s • Ψ' (h s) = ∑ b, c' b • map (i : P →+* Q) (y' b) := by
    have e : ∀ s, Ψ' (h s) = ∑ b, i (D s b) • map (i : P →+* Q) (y' b) := by
      intro s; rw [hΨ', hD s, map_sum]; simp only [Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds.map_smul]; rfl
    simp only [e]; exact sum_smul_sum_smul_eq c (fun s b => i (D s b)) _
  rw [hval1, hval2]
  have hy1 : ∀ b J, ‖coeff J (map (i : P →+* Q) (y' b))‖ ≤ 1 := fun b J => by
    rw [coeff_map]; exact (hi _).le.trans (h1 b J)
  have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ b, c' b • map (i : P →+* Q) (y' b)) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun b _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨1, hy1 b⟩
  have hξy : ∀ b, ‖ξ (G.ψ (yO b))‖ ≤ 1 := fun b => by
    rw [hξ, G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (h1 b)
  apply le_antisymm
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun b _ => ?_
    rw [norm_mul]
    obtain ⟨J, hJ⟩ := exists_norm_le_coeff_sum_map_of_isometry (i : P →+* Q) hi y' h1 ho c' b
    calc ‖c' b‖ * ‖ξ (G.ψ (yO b))‖ ≤ ‖c' b‖ * 1 :=
          mul_le_mul_of_nonneg_left (hξy b) (norm_nonneg _)
      _ = ‖c' b‖ := mul_one _
      _ ≤ _ := hJ.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hbd J)
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) ?_
    refine coeffNormLe_sum _ (norm_nonneg _) _ fun b _ => ?_
    exact ((show CoeffNormLe 1 (map (i : P →+* Q) (y' b)) from hy1 b).smul (c' b)).mono
      (by rw [mul_one]; exact hξo b)

end

theorem denseOrbitOfCoeffSubfield_of_gaussFieldExists {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) (hReductionRelation : ExistsReductionRelation.{u} p)
    (hTM : Desingularization.LogResolution.FiberSystems.TensorNormMultiplicative.{u}) (hUE : Desingularization.LogResolution.FiberSystems.SmallExtensionEmbeds.{u}) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) : DenseOrbitOfCoeffSubfield k p := by
  intro L P _ _ _ _ _ m l tb y η Ψ hbig hpb hfib _ hAP hJ hCC Q _ _ _ i hQ hi hcard Ψ' hΨ'
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hxSp, hxC⟩ := hJ
    exact ⟨fun a => map (i : P →+* Q) (x a), fun a => Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds.map_mem_spanRange i Ψ Ψ' hΨ' (hxSp a),
      Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds.reductionsAlgIndependent_map (i : P →+* Q) hi hxC⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · intro r c h
      refine ⟨AlgEquiv.refl, ⟨fun a ha => by simpa using norm_pos_iff.2 ha, fun b _ => rfl,
        fun r c h => rfl⟩, ?_⟩
      have hsup : ∀ f : MvPowerSeries (Fin 0) Q, Desingularization.NonarchimedeanAnalysis.supNorm f = ‖coeff 0 f‖ := by
        intro f; unfold Desingularization.NonarchimedeanAnalysis.supNorm; rw [ciSup_unique]; rfl
      rw [hsup, map_sum]
      refine congrArg norm (Finset.sum_congr rfl fun s _ => ?_)
      rw [coeff_smul, hΨ', coeff_map, coeff_zero_eq_constantCoeff_apply, hfib.ctr.const]
      rfl
    · exact denseOrbit_of_card_lt_normResidueField hTM hUE hGaussField hL hm _ y η Ψ hbig
        (supNormAttained_of_hasTriviallyValuedCoeffSubfield hGaussField hReductionRelation tb y η Ψ hbig hpb hfib.ctr hAP hJ) hfib hCC Q i hQ hi hcard Ψ' hΨ'

section
open Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

private theorem sum_mul_mul_eq_sum_mul_sub_add_sum {R : Type*} [CommRing R] {r d : ℕ} (l q a : Fin r → R) (pp : Fin r → Fin d → R)
    (b : Fin d → R) : ∑ j, l j * (q j * a j) =
      ∑ j, l j * (q j * a j - ∑ i, pp j i * b i) + ∑ i, (∑ j, l j * pp j i) * b i := by
  have h1 : ∑ i, (∑ j, l j * pp j i) * b i = ∑ j, l j * ∑ i, pp j i * b i := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

variable {p m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P)

theorem embedding_aeval {n : ℕ} (ξO : Fin n → G.O) (G0 : MvPolynomial (Fin n) P) :
    G.ψ (MvPolynomial.aeval ξO G0) = MvPolynomial.eval (fun i => G.ψ (ξO i)) (G0.map (hullBaseEmbedding G)) := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]; rfl

theorem embedding_aeval_map_subtype {n : ℕ} (ξO : Fin n → G.O) (G0 : MvPolynomial (Fin n) (normValuationSubring P)) :
    G.ψ (MvPolynomial.aeval ξO (G0.map (normValuationSubring P).subtype)) =
      MvPolynomial.eval (fun i => G.ψ (ξO i)) (G0.map ((hullBaseEmbedding G).comp (normValuationSubring P).subtype)) := by
  rw [embedding_aeval, MvPolynomial.map_map]

theorem coe_aeval {n : ℕ} (ξO : Fin n → G.O) (G0 : MvPolynomial (Fin n) P) :
    ((MvPolynomial.aeval ξO G0 : G.O) : MvPowerSeries (Fin m) P) =
      MvPolynomial.aeval (fun i => (ξO i : MvPowerSeries (Fin m) P)) G0 :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval ξO G.O.val) G0

omit [IsUltrametricDist P] in
private theorem norm_eval_lt_one_of_norm_coeff_lt_one {E : Type u} [NormedField E] [IsUltrametricDist E] {n : ℕ} (w : Fin n → E)
    (hw : ∀ i, ‖w i‖ ≤ 1) (G1 : MvPolynomial (Fin n) E) (hc : ∀ I, ‖G1.coeff I‖ < 1) :
    ‖MvPolynomial.eval w G1‖ < 1 := by
  rw [MvPolynomial.eval_eq]
  refine norm_sum_lt_one _ _ fun I _ => ?_
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans_lt (hc I)
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw i)

omit [IsUltrametricDist P] in
private theorem norm_eval_le_one_of_norm_coeff_le_one {E : Type u} [NormedField E] [IsUltrametricDist E] {n : ℕ} (w : Fin n → E)
    (hw : ∀ i, ‖w i‖ ≤ 1) (G1 : MvPolynomial (Fin n) E) (hc : ∀ I, ‖G1.coeff I‖ ≤ 1) :
    ‖MvPolynomial.eval w G1‖ ≤ 1 := by
  rw [MvPolynomial.eval_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun I _ => ?_
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hc I)
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw i)

end

section
open Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem exists_bound_of_linearIndependentOverPolynomials {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) (hRF : ResidueFieldFiniteOverGauss.{u} p)
    {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P] {m l : ℕ}
    (tb : Fin l → L) (y : Fin m → L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y))
    (hctr : IsContractingPolydisc (IntermediateField.adjoin k (Set.range tb)) η Ψ)
    (hAP : HasTriviallyValuedCoeffSubfield k p (IntermediateField.adjoin k (Set.range tb)) η Ψ)
    (ξ : Fin m → MvPowerSeries (Fin m) P) (hξ : ∀ i, ξ i ∈ spanRange Ψ) (hcw : ReductionsAlgIndependent ξ) :
    ∃ D, ∀ r (z : Fin r → reducedSpanSubalgebra Ψ),
      LinearIndependentOverPolynomials (F := Desingularization.NonarchimedeanAnalysis.NormResidueField P) (fun i => (⟨reduction (ξ i), reduction_mem_reducedSpanSubalgebra Ψ (hξ i) (hcw.1 i)⟩ : reducedSpanSubalgebra Ψ)) z → r ≤ D := by
  classical
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have : CompleteSpace P := Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion.completeSpace_of_sphericallyComplete hbig.sph
  obtain ⟨G⟩ := hGaussField m P hbig
  have : CharP G.E p := charP_of_injective_ringHom (hullBaseEmbedding G).injective p
  have hO : ∀ h, Ψ h ∈ G.O := fun h => (G.O_eq _).2 ⟨_, hctr.contr h⟩
  obtain ⟨κM, e, ss, hpbs, hfg, hal1, ρ0, hρ0, hlnk⟩ := exists_isPBasis_subfield_of_isContractingPolydisc G hctr hO hAP
  let D : DenseModelData p (hullBaseRange G) L := DenseModelData.ofSinglePBasis κM e ss hpbs hfg l m tb y hpb (hullSeriesHom G Ψ hO)
    (fun i => by rw [hullSeriesHom_apply_of_mem G hctr hO _ (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)]; exact ⟨_, rfl⟩)
    (hullApproxHom G η κM) (fun c => ⟨_, rfl⟩) hal1 ρ0 hρ0 hlnk
  have hbd : ∀ s ∈ spanRange Ψ, s ∈ G.O := fun s hs => (G.O_eq s).2 (IntegralCoefficientBounds.hasBoundedCoeffs_of_mem_spanRange hctr.contr hs)
  have hF : ∀ s (hs : s ∈ spanRange Ψ), G.ψ ⟨s, hbd s hs⟩ ∈ D.completedCompositum := fun s hs =>
    subset_closure (embedding_mem_closure_of_mem_spanRange G hctr hO s hs _)
  have hnI : ∀ s (hs : s ∈ spanRange Ψ), CoeffNormLeOne s → ‖G.ψ ⟨s, hbd s hs⟩‖ ≤ 1 := fun s hs hI => by
    rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hI
  let ξO : Fin m → G.O := fun i => ⟨ξ i, hbd _ (hξ i)⟩
  let w : Fin m → G.E := fun i => G.ψ (ξO i)
  have hw1 : ∀ i, ‖w i‖ ≤ 1 := fun i => hnI _ (hξ i) (hcw.1 i)
  have hGauss : Desingularization.LogResolution.DeckTransformations.IsGaussVariables (hullBaseRange G) w := by
    refine ⟨hw1, fun Gp hGp I => ?_⟩
    have hr : Gp ∈ Set.range (MvPolynomial.map (hullBaseEmbedding G)) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨J, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
      exact hGp J
    obtain ⟨G0, rfl⟩ := hr
    have e1 : MvPolynomial.eval w (G0.map (hullBaseEmbedding G)) = G.ψ (MvPolynomial.aeval ξO G0) :=
      (embedding_aeval G ξO G0).symm
    rw [e1, G.iso, MvPolynomial.coeff_map, norm_hullBaseEmbedding]
    obtain ⟨J, hJ⟩ := hcw.2 G0 I
    refine hJ.trans ?_
    calc ‖coeff J (MvPolynomial.aeval ξ G0)‖ = ‖coeff J ((MvPolynomial.aeval ξO G0 : G.O) : MvPowerSeries (Fin m) P)‖ := by
          rw [coe_aeval]
      _ ≤ _ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ((G.O_eq _).1 (MvPolynomial.aeval ξO G0).2) J
  obtain ⟨d, b, hb, hrep⟩ := hRF G.E (hullBaseRange G) (isClosed_hullBaseRange G) L D w
    (fun i => ⟨hF _ (hξ i), hw1 i⟩) hGauss
  refine ⟨d, fun r z hz => ?_⟩
  by_contra hrd
  push Not at hrd
  choose zz hzS hzI hzr using fun j => (z j).2
  let zO : Fin r → G.O := fun j => ⟨zz j, hbd _ (hzS j)⟩
  let a : Fin r → G.E := fun j => G.ψ (zO j)
  have ha1 : ∀ j, ‖a j‖ ≤ 1 := fun j => hnI _ (hzS j) (hzI j)
  have hrep' : ∀ a ∈ D.completedCompositum, ‖a‖ ≤ 1 → ∃ (Q : MvPolynomial (Fin m) G.E) (Pp : Fin d → MvPolynomial (Fin m) G.E),
      (∀ I, Q.coeff I ∈ hullBaseRange G ∧ ‖Q.coeff I‖ ≤ 1) ∧ (∃ I, ‖Q.coeff I‖ = 1) ∧
      (∀ i I, (Pp i).coeff I ∈ hullBaseRange G ∧ ‖(Pp i).coeff I‖ ≤ 1) ∧
      ‖MvPolynomial.eval w Q * a - ∑ i, MvPolynomial.eval w (Pp i) * b i‖ < 1 := hrep
  choose Q Pp hQc hQu hPc hlt using fun j => hrep' (a j) (hF _ (hzS j)) (ha1 j)
  let f : normValuationSubring P →+* G.E := (hullBaseEmbedding G).comp (normValuationSubring P).subtype
  have hpull : ∀ Gp : MvPolynomial (Fin m) G.E, (∀ I, Gp.coeff I ∈ hullBaseRange G ∧ ‖Gp.coeff I‖ ≤ 1) →
      ∃ G0 : MvPolynomial (Fin m) (normValuationSubring P), G0.map f = Gp := by
    intro Gp hGp
    have hr : Gp ∈ Set.range (MvPolynomial.map f) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨J, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
      obtain ⟨c', hc'⟩ := (hGp J).1
      refine ⟨⟨c', mem_normValuationSubring.2 ?_⟩, hc'⟩
      rw [← norm_hullBaseEmbedding G, hc']; exact (hGp J).2
    exact hr
  choose Q0 hQ0 using fun j => hpull (Q j) (hQc j)
  choose P0 hP0 using fun j i => hpull (Pp j i) (hPc j i)
  let v : Fin r → (Fin d → MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) := fun j i => (P0 j i).map (IsLocalRing.residue (normValuationSubring P))
  have hnli : ¬ LinearIndependent (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) v := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_fin] at h1
    omega
  obtain ⟨g, hg0, j0, hj0⟩ := Fintype.not_linearIndependent_iff.1 hnli
  choose Λ hΛ using fun j => MvPolynomial.map_surjective _ IsLocalRing.residue_surjective (g j)
  have hΛ' : ∀ j, (Λ j).map (IsLocalRing.residue (normValuationSubring P)) = g j := hΛ
  let TO : G.O := ∑ j, MvPolynomial.aeval ξO ((Λ j * Q0 j).map (normValuationSubring P).subtype) * zO j
  have hTint : ∀ j, CoeffNormLeOne (MvPolynomial.aeval ξ ((Λ j * Q0 j).map (normValuationSubring P).subtype) * zz j) := fun j =>
    coeffNormLeOne_mul (reduction_aeval (fun i => hcw.1 i) _).1 (hzI j)
  have hTcoe : (TO : MvPowerSeries (Fin m) P) = ∑ j, MvPolynomial.aeval ξ ((Λ j * Q0 j).map (normValuationSubring P).subtype) * zz j := by
    rw [show ((TO : G.O) : MvPowerSeries (Fin m) P) = G.O.val TO from rfl, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    exact congrArg₂ (· * ·) (coe_aeval G ξO _) rfl
  have hlam1 : ∀ j, ‖MvPolynomial.eval w ((Λ j).map f)‖ ≤ 1 := fun j =>
    norm_eval_le_one_of_norm_coeff_le_one w hw1 _ fun I => by
      rw [MvPolynomial.coeff_map, RingHom.comp_apply, norm_hullBaseEmbedding]; exact mem_normValuationSubring.1 ((Λ j).coeff I).2
  have hψT : G.ψ TO = ∑ j, MvPolynomial.eval w ((Λ j).map f) * (MvPolynomial.eval w (Q j) * a j) := by
    simp only [TO, map_sum, map_mul, embedding_aeval_map_subtype]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hQ0 j, mul_assoc]
  have hS : ∀ i, (∑ j, Λ j * P0 j i).map (IsLocalRing.residue (normValuationSubring P)) = 0 := by
    intro i
    have h1 := congrFun hg0 i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at h1
    rw [map_sum]; simp only [map_mul, hΛ]; exact h1
  have hSw : ∀ i, ∑ j, MvPolynomial.eval w ((Λ j).map f) * MvPolynomial.eval w (Pp j i) =
      MvPolynomial.eval w ((∑ j, Λ j * P0 j i).map f) := by
    intro i; rw [map_sum, map_sum]; simp only [map_mul, hP0]
  have hnT : ‖G.ψ TO‖ < 1 := by
    rw [hψT, sum_mul_mul_eq_sum_mul_sub_add_sum _ _ _ (fun j i => MvPolynomial.eval w (Pp j i)) b]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · refine norm_sum_lt_one _ _ fun j _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hlam1 j)).trans_lt (hlt j)
    · refine norm_sum_lt_one _ _ fun i _ => ?_
      rw [norm_mul, hSw]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hb i).2).trans_lt ?_
      refine norm_eval_lt_one_of_norm_coeff_lt_one w hw1 _ fun I => ?_
      rw [MvPolynomial.coeff_map, RingHom.comp_apply, norm_hullBaseEmbedding]
      show ‖(((∑ j, Λ j * P0 j i).coeff I : normValuationSubring P) : P)‖ < 1
      rw [← residue_eq_zero_iff_norm_lt_one]
      have h2 := congrArg (MvPolynomial.coeff I) (hS i)
      rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at h2
  have hsupT : ∀ I, ‖coeff I (TO : MvPowerSeries (Fin m) P)‖ < 1 := fun I =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ((G.O_eq _).1 TO.2) I).trans_lt (by rw [← G.iso]; exact hnT)
  have hredT := (reduction_eq_zero_iff (by rw [hTcoe]; exact (reduction_sum Finset.univ _ hTint).1)).2 hsupT
  rw [hTcoe, (reduction_sum Finset.univ _ hTint).2] at hredT
  have hval := (linearIndependentOverPolynomials_coe_iff (reducedSpanSubalgebra Ψ) _ z).2 hz
  have h0 := hval (fun j => g j * (Q0 j).map (IsLocalRing.residue (normValuationSubring P))) (by
    rw [← hredT]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [reduction_mul (reduction_aeval (fun i => hcw.1 i) _).1 (hzI j), (reduction_aeval (fun i => hcw.1 i) _).2, hzr j,
      map_mul (MvPolynomial.map (IsLocalRing.residue (normValuationSubring P))), hΛ' j, map_mul (MvPolynomial.aeval _)]
    try rfl) j0
  have hQne : (Q0 j0).map (IsLocalRing.residue (normValuationSubring P)) ≠ 0 := by
    obtain ⟨I, hI⟩ := hQu j0
    intro h
    have h1 := congrArg (MvPolynomial.coeff I) h
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, residue_eq_zero_iff_norm_lt_one] at h1
    have h2 := congrArg (MvPolynomial.coeff I) (hQ0 j0)
    rw [MvPolynomial.coeff_map, RingHom.comp_apply] at h2
    rw [← h2, norm_hullBaseEmbedding] at hI
    exact absurd hI (ne_of_lt h1)
  exact mul_ne_zero hj0 hQne h0

end

section
open Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

set_option maxHeartbeats 1600000 in
theorem existsReductionGeneratorsOfCoeffSubfield_of_gaussFieldExists {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) (hReductionRelation : ExistsReductionRelation.{u} p)
    (hRF : ResidueFieldFiniteOverGauss.{u} p) (hU : UnipotentDenseOrbitIsPolynomial.{u} p) : ExistsReductionGeneratorsOfCoeffSubfield k p := by
  intro L P _ _ _ _ _ m l tb y η Ψ hBig hpb hfib _ hAP hJ hDense
  classical
  have hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h) := fun h => ⟨‖η h‖, hfib.ctr.contr h⟩
  have hAttΨ : SupNormAttained Ψ := supNormAttained_of_hasTriviallyValuedCoeffSubfield hGaussField hReductionRelation tb y η Ψ hBig hpb hfib.ctr hAP hJ
  have hc : ∀ h, constantCoeff (Ψ h) = η h := hfib.ctr.const
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField P) p := charP_normResidueField p
  have : IsAlgClosed P := hBig.ac
  have : IsAlgClosed (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := isAlgClosed_normResidueField
  have : IsDomain (MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) := NoZeroDivisors.to_isDomain _
  have : IsDomain (reducedSpanSubalgebra Ψ) := inferInstance
  obtain ⟨ξ, hξS, hcw⟩ := hJ
  let ξA : Fin m → reducedSpanSubalgebra Ψ := fun i => ⟨reduction (ξ i), reduction_mem_reducedSpanSubalgebra Ψ (hξS i) (hcw.1 i)⟩
  have hξA : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ξA :=
    AlgebraicIndependent.of_comp (reducedSpanSubalgebra Ψ).val (algebraicIndependent_reduction_of_norm_coeff_le hcw.1 hcw.2)
  obtain ⟨D, hD⟩ := exists_bound_of_linearIndependentOverPolynomials hGaussField hRF tb y η Ψ hBig hpb hfib.ctr hAP ξ hξS hcw
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range ξA)) (reducedSpanSubalgebra Ψ) :=
    ⟨isAlgebraic_of_bounded_independent ξA hξA D hD⟩
  obtain ⟨r0, b, -, hmax⟩ := exists_spanning_family_of_bounded_independent (F := Desingularization.NonarchimedeanAnalysis.NormResidueField P) ξA Set.univ D
    (fun r z _ h => hD r z h)
  choose zb hzbS hzbI hzbr using fun i => (b i).2
  obtain ⟨h0, N, hN⟩ := exists_seq_mem_spanBelow Ψ (m + r0) (Fin.append ξ zb) (fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hξS j
    · rw [Fin.append_right]; exact hzbS j)
  obtain ⟨a, htri, hspan⟩ := exists_flag_reducedSpanSubalgebra hb hAttΨ h0
  set Γ := (reductionAutHom hb hAttΨ).range with hΓ
  set Ah := Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio N) with hAhdef
  have hspAh : ∀ w ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio N), w ∈ Ah := fun w hw =>
    Algebra.span_le_adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) _ hw
  have hξAh : ∀ i, ξA i ∈ Ah := fun i => hspAh _ (hspan N (ξA i)
    ⟨ξ i, by simpa using hN (Fin.castAdd r0 i), hcw.1 i, rfl⟩)
  have hbAh : ∀ i, b i ∈ Ah := fun i => hspAh _ (hspan N (b i)
    ⟨zb i, by simpa using hN (Fin.natAdd m i), hzbI i, hzbr i⟩)
  have hle : Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range ξA) ≤ Ah :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hξAh i)
  have haev : ∀ q, MvPolynomial.aeval ξA q ∈ Ah := fun q =>
    hle (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨q, rfl⟩)
  have hfrac : ∀ f : reducedSpanSubalgebra Ψ, ∃ q ∈ Ah, q ≠ 0 ∧ q * f ∈ Ah := by
    intro f
    obtain ⟨q, hq0, c, hqc⟩ := hmax f trivial
    refine ⟨MvPolynomial.aeval ξA q, haev q,
      fun h => hq0 ((injective_iff_map_eq_zero _).1 hξA q h), ?_⟩
    rw [hqc]
    exact Subalgebra.sum_mem _ fun i _ => Ah.mul_mem (haev _) (hbAh i)
  have hstab : ∀ g ∈ Γ, ∀ d ∈ Ah, g d ∈ Ah := by
    intro g hg d hd
    induction hd using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      exact hspAh _ (apply_mem_span_Iio_of_mem Γ a htri N g hg (Submodule.subset_span ⟨s, hs, rfl⟩))
    | algebraMap c => rw [AlgEquiv.commutes]; exact Ah.algebraMap_mem c
    | add x y _ _ h1 h2 => rw [map_add]; exact Ah.add_mem h1 h2
    | mul x y _ _ h1 h2 => rw [map_mul]; exact Ah.mul_mem h1 h2
  have hfam : ∀ f : reducedSpanSubalgebra Ψ, ∃ (a' : ℕ → reducedSpanSubalgebra Ψ) (N' : ℕ),
      (∀ g ∈ Γ, ∀ s, g (a' s) - a' s ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a' '' Set.Iio s)) ∧
        f ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a' '' Set.Iio N') := by
    intro f
    obtain ⟨x, hx, hxi, hxf⟩ := f.2
    obtain ⟨h', N', hN'⟩ := exists_seq_mem_spanBelow Ψ 1 (fun _ => x) (fun _ => hx)
    obtain ⟨a', htri', hspan'⟩ := exists_flag_reducedSpanSubalgebra hb hAttΨ h'
    exact ⟨a', N', htri', hspan' N' f ⟨x, hN' 0, hxi, hxf⟩⟩
  have hden := eq_zero_of_forall_constantCoeffAlgHom_eq_zero hb hAttΨ hc hDense
  have hAh : Ah = ⊤ := subalgebra_eq_top_of_stable Γ (constantCoeffAlgHom Ψ) hden Ah hstab hfam hfrac
  let aF : Fin N → reducedSpanSubalgebra Ψ := fun s => a s
  have hrange : Set.range aF = a '' Set.Iio N := by
    ext w; constructor
    · rintro ⟨s, rfl⟩; exact ⟨s, s.2, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, hs⟩, rfl⟩
  have hadj : Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range aF) = ⊤ := by rw [hrange]; exact hAh
  have htriF : ∀ g ∈ Γ, ∀ s : Fin N,
      g (aF s) - aF s ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (aF '' {s' | s' < s}) := by
    intro g hg s
    have e : aF '' {s' | s' < s} = a '' Set.Iio (s : ℕ) := by
      ext w; constructor
      · rintro ⟨s', hs', rfl⟩; exact ⟨s', hs', rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, lt_trans ht s.2⟩, show (⟨t, lt_trans ht s.2⟩ : Fin N) < s from ht, rfl⟩
    rw [e]; exact htri g hg s
  obtain ⟨m', x, hxind, hxadj⟩ := hU (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedSpanSubalgebra Ψ) Γ N aF (constantCoeffAlgHom Ψ) hadj htriF hden
  obtain rfl : m = m' := card_eq_of_adjoin_eq_top ξA hξA halg x hxind hxadj
  let x'' : Fin m → reducedSpanSubalgebra Ψ := fun l => x l - algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedSpanSubalgebra Ψ) (constantCoeffAlgHom Ψ (x l))
  have hadj'' : Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range x'') = ⊤ := by
    rw [eq_top_iff, ← hxadj]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨l, rfl⟩
    have : x l = x'' l + algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (reducedSpanSubalgebra Ψ) (constantCoeffAlgHom Ψ (x l)) := by simp [x'']
    rw [this]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin ⟨l, rfl⟩) (Subalgebra.algebraMap_mem _ _)
  have hx''ind : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) x'' := algebraicIndependent_of_adjoin_eq_top ξA hξA halg x'' hadj''
  have hx''o : ∀ l, constantCoeffAlgHom Ψ (x'' l) = 0 := fun l => by
    simp only [x'', map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  choose zl hzlS hzlI hzlr using fun l => (x'' l).2
  let hv : Fin m → MvPowerSeries (Fin m) P := fun l => zl l - C (constantCoeff (zl l))
  have hcc : ∀ l, ‖constantCoeff (zl l)‖ ≤ 1 := fun l => by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hzlI l 0
  have hvS : ∀ l, hv l ∈ spanRange Ψ := fun l => Submodule.sub_mem _ (hzlS l) (Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration.C_mem_spanRange Ψ _)
  have hv0 : ∀ l, constantCoeff (hv l) = 0 := fun l => by
    simp only [hv, map_sub, constantCoeff_C, sub_self]
  have hvI : ∀ l, CoeffNormLeOne (hv l) := fun l => coeffNormLeOne_sub (hzlI l) (coeffNormLeOne_C (hcc l))
  have hvred : ∀ l, reduction (hv l) = (x'' l : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) := by
    intro l
    have h1 := coeff_reduction (hzlI l) 0
    rw [hzlr l, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← constantCoeffAlgHom_apply, hx''o l] at h1
    have h2 : IsLocalRing.residue (normValuationSubring P) ⟨constantCoeff (zl l), mem_normValuationSubring.2 (hcc l)⟩ = 0 := by
      rw [h1]; congr 1
    simp only [hv]
    rw [reduction_sub (hzlI l) (coeffNormLeOne_C (hcc l)), reduction_C (hcc l), h2, map_zero, sub_zero, hzlr l]
  have hind' : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (fun l => reduction (hv l)) := by
    have e : (fun l => reduction (hv l)) = (reducedSpanSubalgebra Ψ).val ∘ x'' := funext hvred
    rw [e]; exact hx''ind.map' Subtype.val_injective
  refine ⟨hv, fun l => ⟨hvS l, hv0 l⟩, ⟨hvI, exists_norm_coeff_le_of_algebraicIndependent_reduction hvI hind'⟩, fun z hz hz0 => ?_⟩
  obtain ⟨I, hI⟩ := hAttΨ z hz
  have hzb := Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration.hasBoundedCoeffs_of_mem_spanRange Ψ hb hz
  have hpos := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos hzb hz0
  set c := coeff I z with hcdef
  have hcn : ‖c‖ = Desingularization.NonarchimedeanAnalysis.supNorm z := hI
  have hc0 : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hcn; linarith
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hz'S : c⁻¹ • z ∈ spanRange Ψ := Submodule.smul_mem _ _ hz
  have hz'I : CoeffNormLeOne (c⁻¹ • z) := fun J => by
    rw [coeff_smul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hcn ▸ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hzb J) (norm_nonneg _)
  have hw : (⟨reduction (c⁻¹ • z), reduction_mem_reducedSpanSubalgebra Ψ hz'S hz'I⟩ : reducedSpanSubalgebra Ψ) ∈
      Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range x'') := by rw [hadj'']; trivial
  rw [Algebra.adjoin_range_eq_range_aeval] at hw
  obtain ⟨Gb, hGb⟩ := hw
  obtain ⟨G0, rfl⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective Gb
  obtain ⟨hGI, hGred⟩ := reduction_aeval hvI G0
  set G1 := G0.map (normValuationSubring P).subtype
  have hred1 : reduction (MvPolynomial.aeval hv G1) = reduction (c⁻¹ • z) := by
    rw [hGred]
    have e : (fun l => reduction (hv l)) = fun l => ((x'' l : reducedSpanSubalgebra Ψ) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :=
      funext hvred
    have h3 : ((MvPolynomial.aeval x'' (G0.map (IsLocalRing.residue (normValuationSubring P))) : reducedSpanSubalgebra Ψ) :
        MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = reduction (c⁻¹ • z) := congrArg Subtype.val hGb
    rw [e, ← h3]
    exact (algHom_apply_aeval (reducedSpanSubalgebra Ψ).val x'' _).symm
  have hdS : c⁻¹ • z - MvPolynomial.aeval hv G1 ∈ spanRange Ψ :=
    Submodule.sub_mem _ hz'S (aeval_mem_spanRange Ψ hvS G1)
  have hlt : Desingularization.NonarchimedeanAnalysis.supNorm (c⁻¹ • z - MvPolynomial.aeval hv G1) < 1 :=
    supNorm_lt_one_of_forall_norm_coeff_lt_one hAttΨ hdS ((reduction_eq_iff hz'I hGI).1 hred1.symm)
  refine ⟨c • G1, ?_⟩
  have e2 : z - MvPolynomial.aeval hv (c • G1) = c • (c⁻¹ • z - MvPolynomial.aeval hv G1) := by
    rw [_root_.map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  rw [e2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul c (Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration.hasBoundedCoeffs_of_mem_spanRange Ψ hb hdS), ← hcn]
  calc ‖c‖ * Desingularization.NonarchimedeanAnalysis.supNorm (c⁻¹ • z - MvPolynomial.aeval hv G1) < ‖c‖ * 1 :=
        mul_lt_mul_of_pos_left hlt hcpos
    _ = ‖c‖ := mul_one _

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

open scoped NNReal Cardinal
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.ThickLocalUniformization

section
variable {P E : Type u} [NormedField P] [NormedField E] [IsUltrametricDist E] (f : P →+* E)

private theorem norm_mul_sub_mul_le {a b a' b' : E} {r : ℝ} (ha : ‖a‖ ≤ 1) (hb' : ‖b'‖ ≤ 1)
    (h1 : ‖a - a'‖ ≤ r) (h2 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans h2
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb').trans h1

private theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (g g' : ι → E) {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) (hg' : ∀ i ∈ s, ‖g' i‖ ≤ 1) (hgg : ∀ i ∈ s, ‖g i - g' i‖ ≤ r) :
    ‖∏ i ∈ s, g i - ∏ i ∈ s, g' i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hgs : ‖∏ i ∈ s, g' i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i hi => hg' i (Finset.mem_insert_of_mem hi))
    exact norm_mul_sub_mul_le (hg j (Finset.mem_insert_self j s)) hgs (hgg j (Finset.mem_insert_self j s))
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) (fun i hi => hg' i (Finset.mem_insert_of_mem hi))
        (fun i hi => hgg i (Finset.mem_insert_of_mem hi)))

private theorem norm_prod_pow_sub_prod_pow_le {n : ℕ} (u u' : Fin n → E) (hu : ∀ i, ‖u i‖ ≤ 1) (hu' : ∀ i, ‖u' i‖ ≤ 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (huu : ∀ i, ‖u i - u' i‖ ≤ θ) (d : Fin n →₀ ℕ) (s : Finset (Fin n)) :
    ‖∏ i ∈ s, u i ^ d i - ∏ i ∈ s, u' i ^ d i‖ ≤ θ := by
  refine norm_prod_sub_prod_le _ _ _ hθ (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_)
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu i)
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu' i)
  · have := norm_prod_sub_prod_le (Finset.range (d i)) (fun _ => u i) (fun _ => u' i) hθ (fun _ _ => hu i)
      (fun _ _ => hu' i) (fun _ _ => huu i)
    simpa using this

theorem norm_eval₂_sub_eval₂_le {n : ℕ} (hf : ∀ c, ‖f c‖ = ‖c‖) (u u' : Fin n → E) (hu : ∀ i, ‖u i‖ ≤ 1)
    (hu' : ∀ i, ‖u' i‖ ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ) (huu : ∀ i, ‖u i - u' i‖ ≤ θ)
    (A : MvPolynomial (Fin n) P) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ I, ‖A.coeff I‖ ≤ M) :
    ‖MvPolynomial.eval₂ f u A - MvPolynomial.eval₂ f u' A‖ ≤ θ * M := by
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hθ hM) fun I _ => ?_
  rw [← mul_sub, norm_mul, hf, mul_comm]
  exact mul_le_mul (norm_prod_pow_sub_prod_pow_le u u' hu hu' hθ huu I _) (hA I) (norm_nonneg _) hθ

def IsGaussVariables {n : ℕ} (u : Fin n → E) : Prop :=
  (∀ i, ‖u i‖ ≤ 1) ∧ ∀ (A : MvPolynomial (Fin n) P) I, ‖A.coeff I‖ ≤ ‖MvPolynomial.eval₂ f u A‖

private theorem norm_eq_of_norm_sub_lt {a b : E} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h1 : ‖b‖ ≤ max ‖a‖ ‖b - a‖ := by
    have := IsUltrametricDist.norm_add_le_max a (b - a); rwa [add_sub_cancel] at this
  have h2 : ‖a‖ ≤ max ‖b‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max b (a - b); rwa [add_sub_cancel] at this
  rw [norm_sub_rev] at h1
  rcases lt_trichotomy ‖b‖ ‖a‖ with hlt | heq | hgt
  · exact absurd h2 (not_le.2 (max_lt hlt h))
  · exact heq
  · exact absurd h1 (not_le.2 (max_lt hgt (h.trans hgt)))

theorem norm_eval₂_eq_of_isGaussVariables_of_norm_sub_le {n : ℕ} (hf : ∀ c, ‖f c‖ = ‖c‖) {u u' : Fin n → E} (hu : IsGaussVariables f u)
    (hu' : ∀ i, ‖u' i‖ ≤ 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (huu : ∀ i, ‖u i - u' i‖ ≤ θ)
    (A : MvPolynomial (Fin n) P) :
    ‖MvPolynomial.eval₂ f u' A‖ = ‖MvPolynomial.eval₂ f u A‖ ∧
      ‖MvPolynomial.eval₂ f u A - MvPolynomial.eval₂ f u' A‖ ≤ θ * ‖MvPolynomial.eval₂ f u A‖ := by
  have hsub := norm_eval₂_sub_eval₂_le f hf u u' hu.1 hu' hθ0 huu A (norm_nonneg _) (hu.2 A)
  refine ⟨?_, hsub⟩
  rcases eq_or_ne (MvPolynomial.eval₂ f u A) 0 with h0 | h0
  · have hA : A = 0 := by
      ext I; have := hu.2 A I; rw [h0, norm_zero] at this; simpa using norm_le_zero_iff.1 this
    subst hA; simp
  · exact norm_eq_of_norm_sub_lt ((hsub.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 h0) hθ1)))

theorem isGaussVariables_of_norm_sub_le {n : ℕ} (hf : ∀ c, ‖f c‖ = ‖c‖) {u u' : Fin n → E} (hu : IsGaussVariables f u)
    (hu' : ∀ i, ‖u' i‖ ≤ 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (huu : ∀ i, ‖u i - u' i‖ ≤ θ) :
    IsGaussVariables f u' :=
  ⟨hu', fun A I => (hu.2 A I).trans (norm_eval₂_eq_of_isGaussVariables_of_norm_sub_le f hf hu hu' hθ0 hθ1 huu A).1.ge⟩

theorem norm_eval₂_div_sub_le_of_isGaussVariables {n : ℕ} (hf : ∀ c, ‖f c‖ = ‖c‖) {u u' : Fin n → E} (hu : IsGaussVariables f u)
    (hu' : ∀ i, ‖u' i‖ ≤ 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (huu : ∀ i, ‖u i - u' i‖ ≤ θ)
    (A B : MvPolynomial (Fin n) P) (hB : MvPolynomial.eval₂ f u B ≠ 0) :
    MvPolynomial.eval₂ f u' B ≠ 0 ∧
    ‖MvPolynomial.eval₂ f u A / MvPolynomial.eval₂ f u B - MvPolynomial.eval₂ f u' A / MvPolynomial.eval₂ f u' B‖ ≤
      θ * ‖MvPolynomial.eval₂ f u A / MvPolynomial.eval₂ f u B‖ := by
  obtain ⟨hA1, hA2⟩ := norm_eval₂_eq_of_isGaussVariables_of_norm_sub_le f hf hu hu' hθ0 hθ1 huu A
  obtain ⟨hB1, hB2⟩ := norm_eval₂_eq_of_isGaussVariables_of_norm_sub_le f hf hu hu' hθ0 hθ1 huu B
  set a := MvPolynomial.eval₂ f u A
  set a' := MvPolynomial.eval₂ f u' A
  set b := MvPolynomial.eval₂ f u B
  set b' := MvPolynomial.eval₂ f u' B
  have hb' : b' ≠ 0 := by intro h; rw [h, norm_zero] at hB1; exact hB (norm_eq_zero.1 hB1.symm)
  refine ⟨hb', ?_⟩
  have e : a / b - a' / b' = (a * (b' - b) + (a - a') * b) / (b * b') := by field_simp; ring
  rw [e, norm_div, norm_mul, hB1, norm_div]
  have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hB
  rw [div_le_iff₀ (mul_pos hbpos hbpos)]
  have hnum : ‖a * (b' - b) + (a - a') * b‖ ≤ θ * ‖a‖ * ‖b‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_sub_rev]
      calc ‖a‖ * ‖b - b'‖ ≤ ‖a‖ * (θ * ‖b‖) := mul_le_mul_of_nonneg_left hB2 (norm_nonneg _)
        _ = θ * ‖a‖ * ‖b‖ := by ring
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hA2 (norm_nonneg _)
  calc _ ≤ θ * ‖a‖ * ‖b‖ := hnum
    _ = θ * (‖a‖ / ‖b‖) * (‖b‖ * ‖b‖) := by field_simp

end

section
open Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

@[reducible] noncomputable def hullNormedAlgebra {p m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P) : NormedAlgebra P G.E :=
  { (hullBaseEmbedding G).toAlgebra with
    norm_smul_le := fun c x => by
      show ‖hullBaseEmbedding G c * x‖ ≤ ‖c‖ * ‖x‖
      rw [norm_mul, norm_hullBaseEmbedding] }

private theorem exists_norm_div_sub_aeval_div_lt {P E : Type u} [NormedField P] [NormedField E] [IsUltrametricDist E]
    [NormedAlgebra P E] {n : ℕ} (z : Fin n → E) (R : Subalgebra P E)
    (hR : ∀ x ∈ R, x ≠ 0 → ∃ A : MvPolynomial (Fin n) P, ‖x - MvPolynomial.aeval z A‖ < ‖x‖)
    {a b : E} (ha : a ∈ R) (hb : b ∈ R) (hx : a / b ≠ 0) :
    ∃ A B : MvPolynomial (Fin n) P, MvPolynomial.aeval z B ≠ 0 ∧
      ‖a / b - MvPolynomial.aeval z A / MvPolynomial.aeval z B‖ < ‖a / b‖ := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hb0 : b ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨A, hA⟩ := hR a ha ha0
  obtain ⟨Bp, hB⟩ := hR b hb hb0
  set a' := MvPolynomial.aeval z A
  set b' := MvPolynomial.aeval z Bp
  have hb'n : ‖b'‖ = ‖b‖ := norm_eq_of_norm_sub_lt hB
  have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hb'0 : b' ≠ 0 := by intro h; rw [h, norm_zero] at hb'n; linarith
  refine ⟨A, Bp, hb'0, ?_⟩
  have e : a / b - a' / b' = (a * (b' - b) + (a - a') * b) / (b * b') := by field_simp; ring
  rw [e, norm_div, norm_mul, hb'n, norm_div]
  have hN : ‖a * (b' - b) + (a - a') * b‖ < ‖a‖ * ‖b‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_sub_rev]; exact mul_lt_mul_of_pos_left hB (norm_pos_iff.2 ha0)
    · rw [norm_mul]; exact mul_lt_mul_of_pos_right hA hbpos
  rw [div_lt_div_iff₀ (mul_pos hbpos hbpos) hbpos]
  nlinarith

set_option maxHeartbeats 1600000 in
theorem exists_mvPolynomial_supNorm_sub_aeval_lt {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p)
    (hDM : ExistsSeparableDenseModel.{u} p) (hRPB : ExistsRingPBasisGenerators.{u} p) (hS : ImmediateAlgebraicMemClosure.{u} p) (hP3 : ApproxByPolynomialsOfLeadingForms.{u})
    {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P] {m l : ℕ}
    (tb : Fin l → L) (y : Fin m → L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y))
    (hctr : IsContractingPolydisc (IntermediateField.adjoin k (Set.range tb)) η Ψ)
    (hAP : HasTriviallyValuedCoeffSubfield k p (IntermediateField.adjoin k (Set.range tb)) η Ψ)
    (hv : Fin m → MvPowerSeries (Fin m) P) (hgen : IsReductionGenerators Ψ hv) (xs : MvPowerSeries (Fin m) P)
    (hxs : xs ∈ spanRange Ψ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Gp : MvPolynomial (Fin m) P, Desingularization.NonarchimedeanAnalysis.supNorm (xs - MvPolynomial.aeval hv Gp) < ε := by
  classical
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have : CompleteSpace P := Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion.completeSpace_of_sphericallyComplete hbig.sph
  have hM : IsMaximalValuedField P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  obtain ⟨G⟩ := hGaussField m P hbig
  have : CharP G.E p := charP_of_injective_ringHom (hullBaseEmbedding G).injective p
  letI := hullNormedAlgebra G
  have hamap : ∀ c : P, algebraMap P G.E c = hullBaseEmbedding G c := fun c => rfl
  have hO : ∀ h, Ψ h ∈ G.O := fun h => (G.O_eq _).2 ⟨_, hctr.contr h⟩
  obtain ⟨κM, e, ss, hpbs, hfg, hal1, ρ0, hρ0, hlnk⟩ := exists_isPBasis_subfield_of_isContractingPolydisc G hctr hO hAP
  let D : DenseModelData p (hullBaseRange G) L := DenseModelData.ofSinglePBasis κM e ss hpbs hfg l m tb y hpb (hullSeriesHom G Ψ hO)
    (fun i => by rw [hullSeriesHom_apply_of_mem G hctr hO _ (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)]; exact ⟨_, rfl⟩)
    (hullApproxHom G η κM) (fun c => ⟨_, rfl⟩) hal1 ρ0 hρ0 hlnk
  set x := hullSeriesHom G Ψ hO with hxdef
  set S0 : Subfield G.E := Subfield.closure ((hullBaseRange G : Set G.E) ∪ Set.range x) with hS0
  set T : Subfield G.E := S0.topologicalClosure with hT
  have hTEqCompositum : (T : Set G.E) = D.completedCompositum := rfl
  have hK'T : ∀ c : P, hullBaseEmbedding G c ∈ T := fun c =>
    S0.le_topologicalClosure (Subfield.subset_closure (Or.inl ⟨c, rfl⟩))
  have hxT : ∀ g, x g ∈ T := fun g => S0.le_topologicalClosure (Subfield.subset_closure (Or.inr ⟨g, rfl⟩))
  have hbd : ∀ s ∈ spanRange Ψ, s ∈ G.O := fun s hs => (G.O_eq s).2 (IntegralCoefficientBounds.hasBoundedCoeffs_of_mem_spanRange hctr.contr hs)
  have hspT : ∀ s (hs : s ∈ spanRange Ψ), G.ψ ⟨s, hbd s hs⟩ ∈ T := fun s hs =>
    S0.le_topologicalClosure (embedding_mem_closure_of_mem_spanRange G hctr hO s hs _)
  have hevT : ∀ (u : Fin m → G.E), (∀ i, u i ∈ T) → ∀ A : MvPolynomial (Fin m) P,
      MvPolynomial.eval₂ (hullBaseEmbedding G) u A ∈ T := by
    intro u hu A
    induction A using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.eval₂_C]; exact hK'T a
    | add A B hA hB => rw [MvPolynomial.eval₂_add]; exact T.add_mem hA hB
    | mul_X A i hA => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact T.mul_mem hA (hu i)
  obtain ⟨M, h, -, hτ, hfr, τA, hτA, hτpb⟩ := hRPB L κM ss hpbs hfg
    (fun i => Sum.elim tb y (finSumFinEquiv.symm i)) (isPBasis_comp_equiv finSumFinEquiv.symm hpb) ∅
  have hgood : D.IsRingPBasisGenerators h := by
    refine ⟨fun i => ?_, fun i => ?_, hfr, fun j => τA (finSumFinEquiv j), fun j => ?_,
      isPBasis_comp_equiv finSumFinEquiv hτpb⟩
    · obtain ⟨i', hi'⟩ := hτ (finSumFinEquiv (Sum.inl i)); exact ⟨i', by rw [hi']; simp only [Equiv.symm_apply_apply]; rfl⟩
    · obtain ⟨i', hi'⟩ := hτ (finSumFinEquiv (Sum.inr i)); exact ⟨i', by rw [hi']; simp only [Equiv.symm_apply_apply]; rfl⟩
    · show (τA (finSumFinEquiv j) : L) = Sum.elim tb y j
      rw [hτA]; exact congrArg (Sum.elim tb y) (Equiv.symm_apply_apply _ _)
  obtain ⟨h', z', hh', hz', hxcl⟩ := hDM G.E (hullBaseRange G) (isClosed_hullBaseRange G) L D M h hgood 1 one_pos
  set LN : IntermediateField P G.E :=
    IntermediateField.adjoin P (Set.range (x ∘ y) ∪ Set.range h' ∪ Set.range z') with hLN
  have hxyLN : ∀ l', x (y l') ∈ LN := fun l' => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨l', rfl⟩))
  have hKxyLN : ∀ c ∈ D.adjoinImageCoords, c ∈ LN := by
    intro c hc
    refine (Subfield.closure_le (t := LN.toSubfield)).2 ?_ hc
    rintro _ (⟨a, rfl⟩ | ⟨l', rfl⟩)
    · rw [← hamap]; exact LN.algebraMap_mem a
    · exact hxyLN l'
  have hxLN : ∀ g, x g ∈ closure (LN : Set G.E) := by
    intro g
    refine closure_mono ?_ (hxcl g)
    intro t ht
    refine (Subfield.closure_le (t := LN.toSubfield)).2 ?_ ht
    rintro _ ((hk | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hKxyLN _ hk
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have hTLN : ∀ a ∈ T, a ∈ closure (LN : Set G.E) := by
    have hsub : S0 ≤ LN.toSubfield.topologicalClosure := by
      rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨g, rfl⟩)
      · exact LN.toSubfield.le_topologicalClosure (by rw [← hamap]; exact LN.algebraMap_mem a)
      · exact hxLN g
    intro a ha
    have : (T : Set G.E) ⊆ closure (LN : Set G.E) := by
      show closure (S0 : Set G.E) ⊆ _
      exact closure_minimal hsub (Subfield.isClosed_topologicalClosure _)
    exact this ha
  have hRCT : ∀ t ∈ D.completedRingCompositum, t ∈ T := by
    intro t ht
    refine closure_mono ?_ ht
    intro s hs
    exact (Subring.closure_le (t := S0.toSubring)).2 Subfield.subset_closure hs
  have hLNT : ∀ t ∈ LN, t ∈ T := by
    intro t ht
    refine (IntermediateField.adjoin_le_iff.2 ?_ : LN ≤ T.toIntermediateField fun c => hK'T c) ht
    rintro _ ((⟨l', rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hxT _
    · exact hRCT _ (hh' i).1
    · exact hRCT _ (hz' i).1
  have hvSp : ∀ i, hv i ∈ spanRange Ψ := fun i => (hgen.1 i).1
  let v : Fin m → G.E := fun i => G.ψ ⟨hv i, hbd _ (hvSp i)⟩
  have hv1 : ∀ i, ‖v i‖ ≤ 1 := fun i => by rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hgen.2.1.1 i)
  have hvG : IsGaussVariables (hullBaseEmbedding G) v := by
    refine ⟨hv1, fun A I => ?_⟩
    have e1 : MvPolynomial.eval₂ (hullBaseEmbedding G) v A =
        G.ψ (MvPolynomial.aeval (fun i => (⟨hv i, hbd _ (hvSp i)⟩ : G.O)) A) := by
      rw [embedding_aeval, MvPolynomial.eval_map]
    rw [e1, G.iso, coe_aeval]
    obtain ⟨J, hJ⟩ := hgen.2.1.2 A I
    refine hJ.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ?_ J)
    have := (G.O_eq _).1 (MvPolynomial.aeval (fun i => (⟨hv i, hbd _ (hvSp i)⟩ : G.O)) A).2
    rwa [coe_aeval] at this
  have hvLN : ∀ i, v i ∈ closure (LN : Set G.E) := fun i => hTLN _ (hspT _ (hvSp i))
  have hcl2 : ∀ i, ∃ t ∈ (LN : Set G.E), dist (v i) t < 1 / 2 := fun i =>
    Metric.mem_closure_iff.1 (hvLN i) _ (by norm_num)
  choose v' hv'LN hvv' using hcl2
  have hvv'n : ∀ i, ‖v i - v' i‖ ≤ 1 / 2 := fun i => by rw [← dist_eq_norm]; exact (hvv' i).le
  have hv'1 : ∀ i, ‖v' i‖ ≤ 1 := fun i => by
    have := IsUltrametricDist.norm_add_le_max (v i) (v' i - v i)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le (hv1 i) ((hvv'n i).trans (by norm_num)))
  have hv'G : IsGaussVariables (hullBaseEmbedding G) v' :=
    isGaussVariables_of_norm_sub_le (hullBaseEmbedding G) (norm_hullBaseEmbedding G) hvG hv'1 (by norm_num) (by norm_num) hvv'n
  let NA : NormedAlgebra P LN :=
    { (inferInstance : Algebra P LN) with
      norm_smul_le := fun c t => by
        rw [Algebra.smul_def, norm_mul]
        exact le_of_eq (by
          rw [show ‖algebraMap P LN c‖ = ‖hullBaseEmbedding G c‖ from rfl, norm_hullBaseEmbedding]) }
  letI := NA
  let yL : Fin m → LN := fun i => ⟨v' i, hv'LN i⟩
  have hcoeA : ∀ A : MvPolynomial (Fin m) P,
      ((MvPolynomial.aeval yL A : LN) : G.E) = MvPolynomial.eval₂ (hullBaseEmbedding G) v' A := by
    intro A
    have h1 := Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration.algHom_apply_aeval (F := P) (IntermediateField.val LN) yL A
    rw [show ((MvPolynomial.aeval yL A : LN) : G.E) = IntermediateField.val LN (MvPolynomial.aeval yL A)
      from rfl, h1, MvPolynomial.aeval_def]
    rfl
  have hz1 : ∀ a, ‖yL a‖ ≤ 1 := fun a => hv'1 a
  have hg' : ∀ (A : MvPolynomial (Fin m) P) I, ‖A.coeff I‖ ≤ ‖MvPolynomial.aeval yL A‖ := fun A I => by
    rw [show ‖MvPolynomial.aeval yL A‖ = ‖((MvPolynomial.aeval yL A : LN) : G.E)‖ from rfl, hcoeA]
    exact hv'G.2 A I
  have hzind : AlgebraicIndependent P yL := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro A hA; ext I; have := hg' A I; rw [hA, norm_zero] at this; simpa using norm_le_zero_iff.1 this
  have memL : ∀ A : MvPolynomial (Fin m) P,
      MvPolynomial.aeval yL A ∈ IntermediateField.adjoin P (Set.range yL) := fun A =>
    IntermediateField.algebra_adjoin_le_adjoin P _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨A, rfl⟩)
  let w : Fin m → LN := fun i => ⟨x (y i), hxyLN i⟩
  set F1L : IntermediateField P LN := IntermediateField.adjoin P (Set.range w) with hF1L
  have hK1 : ∀ c (hc : c ∈ D.adjoinImageCoords), (⟨c, hKxyLN c hc⟩ : LN) ∈ F1L := by
    intro c hc
    induction hc using Subfield.closure_induction with
    | mem c hc =>
      rcases hc with hc | ⟨i, rfl⟩
      · obtain ⟨a, rfl⟩ := hc
        exact F1L.algebraMap_mem a
      · exact IntermediateField.subset_adjoin P _ ⟨i, rfl⟩
    | one => exact F1L.one_mem
    | add a b _ _ ha hb => exact F1L.add_mem ha hb
    | neg a _ ha => exact F1L.neg_mem ha
    | inv a _ ha => exact F1L.inv_mem ha
    | mul a b _ _ ha hb => exact F1L.mul_mem ha hb
  have hintK : ∀ g, IsIntegral D.adjoinImageCoords g → ∀ hg : g ∈ LN, IsIntegral F1L (⟨g, hg⟩ : LN) := by
    intro g hI hg
    obtain ⟨f, hfm, hfe⟩ := hI
    let φ : D.adjoinImageCoords →+* F1L :=
      { toFun := fun c => ⟨⟨c, hKxyLN c c.2⟩, hK1 c c.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine ⟨f.map φ, hfm.map φ, ?_⟩
    have hc : (IntermediateField.val LN).toRingHom.comp ((algebraMap F1L LN).comp φ) = algebraMap D.adjoinImageCoords G.E :=
      RingHom.ext fun c => rfl
    have e1 := Polynomial.hom_eval₂ f ((algebraMap F1L LN).comp φ) (IntermediateField.val LN).toRingHom ⟨g, hg⟩
    rw [hc] at e1
    apply Subtype.val_injective
    rw [Polynomial.eval₂_map]
    exact e1.trans hfe
  have hw : ∀ t : LN, IsAlgebraic F1L t := by
    rintro ⟨t, ht⟩
    induction ht using IntermediateField.adjoin_induction with
    | mem t ht =>
      rcases ht with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact isAlgebraic_algebraMap (⟨w i, IntermediateField.subset_adjoin P _ ⟨i, rfl⟩⟩ : F1L)
      · exact (hintK _ (hh' i).2.2.isIntegral _).isAlgebraic
      · exact (hintK _ (hz' i).2.2.isIntegral _).isAlgebraic
    | algebraMap a => exact isAlgebraic_algebraMap (algebraMap P F1L a)
    | add a b _ _ ha hb => exact ha.add hb
    | inv a _ ha => exact ha.inv
    | mul a b _ _ ha hb => exact ha.mul hb
  have halg : ∀ t : LN, IsAlgebraic (IntermediateField.adjoin P (Set.range yL)) t := isAlgebraic_adjoin_of_algebraicIndependent hw hzind
  have hle : tensorSubalgebra Ψ ≤ G.O := fun s hs => hbd s hs
  let ψAl : tensorSubalgebra Ψ →ₐ[P] G.E :=
    { toRingHom := G.ψ.comp (Subalgebra.inclusion hle).toRingHom
      commutes' := fun c => rfl }
  set R := ψAl.range with hRdef
  have hψAl : ∀ t : tensorSubalgebra Ψ, ψAl t = G.ψ ⟨t, hle t.2⟩ := fun t => rfl
  have hevv : ∀ A : MvPolynomial (Fin m) P,
      MvPolynomial.aeval v A = G.ψ (MvPolynomial.aeval (fun i => (⟨hv i, hbd _ (hvSp i)⟩ : G.O)) A) := by
    intro A; rw [embedding_aeval, MvPolynomial.eval_map, MvPolynomial.aeval_def]; rfl
  have hRimm : ∀ a ∈ R, a ≠ 0 → ∃ A : MvPolynomial (Fin m) P, ‖a - MvPolynomial.aeval v A‖ < ‖a‖ := by
    rintro _ ⟨t, rfl⟩ ht
    have ht0 : (t : MvPowerSeries (Fin m) P) ≠ 0 := fun h => ht (by rw [show t = 0 from Subtype.ext h, map_zero])
    obtain ⟨A, hA⟩ := hgen.2.2 t t.2 ht0
    refine ⟨A, ?_⟩
    rw [hevv]
    show ‖G.ψ ⟨t, hle t.2⟩ - _‖ < ‖G.ψ ⟨t, hle t.2⟩‖
    rw [← map_sub, G.iso, G.iso]
    have e2 : (((⟨t, hle t.2⟩ : G.O) - MvPolynomial.aeval (fun i => (⟨hv i, hbd _ (hvSp i)⟩ : G.O)) A : G.O) :
        MvPowerSeries (Fin m) P) = t - MvPolynomial.aeval hv A := by
      rw [AddSubgroupClass.coe_sub, coe_aeval]
    rw [e2]; exact hA
  have hR : ∀ t : LN, t ≠ 0 → ∃ c ∈ IntermediateField.adjoin P (Set.range yL), ‖t - c‖ < ‖t‖ := by
    intro t ht
    have ht0 : (t : G.E) ≠ 0 := fun h => ht (Subtype.ext h)
    have htpos : 0 < ‖(t : G.E)‖ := norm_pos_iff.2 ht0
    have htT : (t : G.E) ∈ closure (S0 : Set G.E) := hLNT _ t.2
    obtain ⟨q, hqS, hq⟩ := Metric.mem_closure_iff.1 htT _ htpos
    rw [dist_eq_norm] at hq
    have hqn : ‖q‖ = ‖(t : G.E)‖ := norm_eq_of_norm_sub_lt hq
    have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hqn; linarith
    have hSR : Subring.closure ((hullBaseRange G : Set G.E) ∪ Set.range x) ≤ R.toSubring := by
      rw [Subring.closure_le]
      rintro _ (hc | ⟨g, rfl⟩)
      · obtain ⟨c, rfl⟩ := hc
        exact ⟨algebraMap P (tensorSubalgebra Ψ) c, ψAl.commutes c⟩
      · exact ⟨⟨Ψ g, Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion.mem_spanRange Ψ g⟩, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hqS
    obtain ⟨A, B, hB0, hAB⟩ := exists_norm_div_sub_aeval_div_lt v R hRimm (hSR ha) (hSR hb) hq0
    obtain ⟨hB0', hmv⟩ := norm_eval₂_div_sub_le_of_isGaussVariables (hullBaseEmbedding G) (norm_hullBaseEmbedding G) hvG hv'1 (by norm_num) (by norm_num) hvv'n
      A B hB0
    refine ⟨MvPolynomial.aeval yL A / MvPolynomial.aeval yL B, div_mem (memL A) (memL B), ?_⟩
    rw [show ‖t - MvPolynomial.aeval yL A / MvPolynomial.aeval yL B‖ =
      ‖(t : G.E) - ((MvPolynomial.aeval yL A : LN) : G.E) / ((MvPolynomial.aeval yL B : LN) : G.E)‖ from rfl,
      hcoeA, hcoeA]
    have hcn : ‖MvPolynomial.eval₂ (hullBaseEmbedding G) v A / MvPolynomial.eval₂ (hullBaseEmbedding G) v B‖ = ‖a / b‖ :=
      norm_eq_of_norm_sub_lt hAB
    have h3 : ‖MvPolynomial.eval₂ (hullBaseEmbedding G) v A / MvPolynomial.eval₂ (hullBaseEmbedding G) v B -
        MvPolynomial.eval₂ (hullBaseEmbedding G) v' A / MvPolynomial.eval₂ (hullBaseEmbedding G) v' B‖ < ‖(t : G.E)‖ := by
      refine hmv.trans_lt ?_
      rw [hcn, hqn]; linarith
    have e3 : (t : G.E) - MvPolynomial.eval₂ (hullBaseEmbedding G) v' A / MvPolynomial.eval₂ (hullBaseEmbedding G) v' B =
        ((t : G.E) - a / b) + (a / b - MvPolynomial.eval₂ (hullBaseEmbedding G) v A / MvPolynomial.eval₂ (hullBaseEmbedding G) v B) +
        (MvPolynomial.eval₂ (hullBaseEmbedding G) v A / MvPolynomial.eval₂ (hullBaseEmbedding G) v B -
          MvPolynomial.eval₂ (hullBaseEmbedding G) v' A / MvPolynomial.eval₂ (hullBaseEmbedding G) v' B) := by ring
    rw [e3]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h3)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · exact hq
    · exact hAB.trans_le hqn.le
  have hstab := hS P LN m yL hM hz1 hg' halg hR
  have hvT : ∀ i, v i ∈ T := fun i => hspT _ (hvSp i)
  have hstep : ∀ a ∈ T, ∃ A B : MvPolynomial (Fin m) P, MvPolynomial.eval₂ (hullBaseEmbedding G) v B ≠ 0 ∧
      ‖a - MvPolynomial.eval₂ (hullBaseEmbedding G) v A / MvPolynomial.eval₂ (hullBaseEmbedding G) v B‖ ≤ 1 / 2 * ‖a‖ := by
    intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · exact ⟨0, 1, by simp, by simp⟩
    have hapos := norm_pos_iff.2 ha0
    obtain ⟨t, htLN, hat⟩ := Metric.mem_closure_iff.1 (hTLN a ha) (‖a‖ / 2) (by positivity)
    obtain ⟨c, hc, hct⟩ := Metric.mem_closure_iff.1 (hstab ⟨t, htLN⟩) (‖a‖ / 2) (by positivity)
    obtain ⟨A, B, hB, rfl⟩ := Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration.exists_eq_aeval_div_aeval_of_mem_adjoin yL c hc
    have hr : ((MvPolynomial.aeval yL A / MvPolynomial.aeval yL B : LN) : G.E) =
        MvPolynomial.eval₂ (hullBaseEmbedding G) v' A / MvPolynomial.eval₂ (hullBaseEmbedding G) v' B := by
      rw [IntermediateField.coe_div, hcoeA, hcoeA]
    have hB' : MvPolynomial.eval₂ (hullBaseEmbedding G) v' B ≠ 0 := by
      rw [← hcoeA]; exact fun h => hB (Subtype.ext h)
    rw [dist_eq_norm] at hat hct
    rw [show ‖(⟨t, htLN⟩ : LN) - MvPolynomial.aeval yL A / MvPolynomial.aeval yL B‖ =
      ‖t - ((MvPolynomial.aeval yL A / MvPolynomial.aeval yL B : LN) : G.E)‖ from rfl, hr] at hct
    set r := MvPolynomial.eval₂ (hullBaseEmbedding G) v' A / MvPolynomial.eval₂ (hullBaseEmbedding G) v' B with hrdef
    have har : ‖a - r‖ < ‖a‖ / 2 := by
      rw [show a - r = (a - t) + (t - r) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hat hct)
    have hrn : ‖r‖ = ‖a‖ := norm_eq_of_norm_sub_lt (har.trans (by linarith))
    obtain ⟨hBv, hmv⟩ := norm_eval₂_div_sub_le_of_isGaussVariables (hullBaseEmbedding G) (norm_hullBaseEmbedding G) hv'G hv1 (θ := 1 / 2) (by norm_num) (by norm_num)
      (fun i => by rw [norm_sub_rev]; exact hvv'n i) A B hB'
    refine ⟨A, B, hBv, ?_⟩
    rw [show a - MvPolynomial.eval₂ (hullBaseEmbedding G) v A / MvPolynomial.eval₂ (hullBaseEmbedding G) v B =
      (a - r) + (r - MvPolynomial.eval₂ (hullBaseEmbedding G) v A / MvPolynomial.eval₂ (hullBaseEmbedding G) v B) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by linarith) ?_)
    rw [← hrn]; exact hmv
  have hiter : ∀ N : ℕ, ∀ a ∈ T, ∃ A B : MvPolynomial (Fin m) P, MvPolynomial.eval₂ (hullBaseEmbedding G) v B ≠ 0 ∧
      ‖a - MvPolynomial.eval₂ (hullBaseEmbedding G) v A / MvPolynomial.eval₂ (hullBaseEmbedding G) v B‖ ≤ (1 / 2) ^ N * ‖a‖ := by
    intro N
    induction N with
    | zero => intro a _; exact ⟨0, 1, by simp, by simp⟩
    | succ N ih =>
      intro a ha
      obtain ⟨A1, B1, hB1, h1⟩ := hstep a ha
      have hc1T : MvPolynomial.eval₂ (hullBaseEmbedding G) v A1 / MvPolynomial.eval₂ (hullBaseEmbedding G) v B1 ∈ T :=
        T.div_mem (hevT v hvT A1) (hevT v hvT B1)
      obtain ⟨A2, B2, hB2, h2⟩ := ih _ (T.sub_mem ha hc1T)
      refine ⟨A1 * B2 + A2 * B1, B1 * B2, by rw [MvPolynomial.eval₂_mul]; exact mul_ne_zero hB1 hB2, ?_⟩
      have e : MvPolynomial.eval₂ (hullBaseEmbedding G) v (A1 * B2 + A2 * B1) / MvPolynomial.eval₂ (hullBaseEmbedding G) v (B1 * B2) =
          MvPolynomial.eval₂ (hullBaseEmbedding G) v A1 / MvPolynomial.eval₂ (hullBaseEmbedding G) v B1 +
            MvPolynomial.eval₂ (hullBaseEmbedding G) v A2 / MvPolynomial.eval₂ (hullBaseEmbedding G) v B2 := by
        simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul]; field_simp
      rw [e, ← sub_sub]
      calc _ ≤ (1 / 2) ^ N * ‖a - MvPolynomial.eval₂ (hullBaseEmbedding G) v A1 / MvPolynomial.eval₂ (hullBaseEmbedding G) v B1‖ := h2
        _ ≤ (1 / 2) ^ N * (1 / 2 * ‖a‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / 2) ^ (N + 1) * ‖a‖ := by ring
  have memv : ∀ A : MvPolynomial (Fin m) P,
      MvPolynomial.aeval v A ∈ IntermediateField.adjoin P (Set.range v) := fun A =>
    IntermediateField.algebra_adjoin_le_adjoin P _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨A, rfl⟩)
  set xE := G.ψ ⟨xs, hbd xs hxs⟩ with hxE
  have hxR : xE ∈ R := ⟨⟨xs, hxs⟩, rfl⟩
  have hvR : ∀ a, ‖v a‖ ≤ 1 ∧ v a ∈ R := fun a => ⟨hv1 a, ⟨⟨hv a, hvSp a⟩, rfl⟩⟩
  have hxcl' : xE ∈ closure (IntermediateField.adjoin P (Set.range v) : Set G.E) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hxT : xE ∈ T := hspT xs hxs
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (‖xE‖ + 1) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨A, B, hB, hAB⟩ := hiter N xE hxT
    refine ⟨MvPolynomial.aeval v A / MvPolynomial.aeval v B, div_mem (memv A) (memv B), ?_⟩
    rw [dist_eq_norm]
    refine hAB.trans_lt ?_
    have h1 : (1 / 2 : ℝ) ^ N * ‖xE‖ ≤ (1 / 2) ^ N * (‖xE‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine h1.trans_lt ?_
    rwa [lt_div_iff₀ (by positivity)] at hN
  obtain ⟨Gp, hGp⟩ := hP3 P G.E m v R hvR hbig.onto (fun A I => hvG.2 A I) hRimm xE hxR hxcl' ε hε
  refine ⟨Gp, ?_⟩
  rw [hevv, hxE, ← map_sub, G.iso] at hGp
  have e2 : (((⟨xs, hbd xs hxs⟩ : G.O) - MvPolynomial.aeval (fun i => (⟨hv i, hbd _ (hvSp i)⟩ : G.O)) Gp : G.O) :
      MvPowerSeries (Fin m) P) = xs - MvPolynomial.aeval hv Gp := by
    rw [AddSubgroupClass.coe_sub, coe_aeval]
  rwa [e2] at hGp

end

section
open Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem existsHullOfCoeffSubfield_of_gaussFieldExists {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p)
    (hDM : ExistsSeparableDenseModel.{u} p) (hRPB : ExistsRingPBasisGenerators.{u} p) (hS : ImmediateAlgebraicMemClosure.{u} p) (hP3 : ApproxByPolynomialsOfLeadingForms.{u}) : ExistsHullOfCoeffSubfield k p := by
  intro L P _ _ _ _ _ m l tb y η Ψ hbig hpb hfib _ hAP hcc hatt hv hgen
  set B := IntermediateField.adjoin k (Set.range tb) with hBdef
  classical
  have _ : CompleteSpace P := Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion.completeSpace_of_sphericallyComplete hbig.sph
  have hs : IsIntegralVanishingAtZero hv := ⟨fun l => hgen.2.1.1 l, fun l => (hgen.1 l).2⟩
  have hc : ReductionsAlgIndependent hv := hgen.2.1
  have hctr := hfib.ctr
  have hex : ∀ h, ∃ f : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted f ∧ subst hv f = Ψ h := fun h =>
    exists_isRestricted_subst_eq_of_approx hs hc ⟨_, hctr.contr h⟩
      (fun ε hε => exists_mvPolynomial_supNorm_sub_aeval_lt hGaussField hDM hRPB hS hP3 tb y η Ψ hbig hpb hctr hAP hv hgen (Ψ h) (Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion.mem_spanRange Ψ h) ε hε)
  set ex := expansionAlgHom hs hc hex
  have hspec : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h) ∧ subst hv (ex h) = Ψ h := isRestricted_expansion_and_subst_eq hex
  have hη0 : ∀ h : L, h ≠ 0 → η h ≠ 0 := fun h hh => by
    intro e; exact hh ((map_eq_zero_iff η (η : L →+* P).injective).1 e)
  have hcls : ∀ h : L, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (ex h)‖ < ‖η h‖ := by
    intro h hh I hI
    have hd : Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h - C (η h)) := isRestricted_sub (hspec h).1 (Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion.isRestricted_C _)
    have hsd : subst hv (ex h - C (η h)) = Ψ h - C (η h) := by
      rw [subst_sub hs.hasSubst, (hspec h).2, Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion.subst_C hs]
    have hmem : Ψ h - C (η h) ∈ spanRange Ψ := by
      refine sub_mem (Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion.mem_spanRange Ψ h) ?_
      have : (C (η h) : MvPowerSeries (Fin m) P) = η h • (1 : MvPowerSeries (Fin m) P) := by
        rw [smul_eq_C_mul, mul_one]
      rw [this]; exact Submodule.smul_mem _ _ (one_mem_spanRange Ψ)
    obtain ⟨I0, hI0⟩ := hatt _ hmem
    have hlt : Desingularization.NonarchimedeanAnalysis.supNorm (Ψ h - C (η h)) < ‖η h‖ := by
      rw [← hI0]
      rcases eq_or_ne I0 0 with rfl | hI0'
      · rw [coeff_zero_eq_constantCoeff_apply, map_sub, hctr.const h, constantCoeff_C, sub_self,
          norm_zero]
        exact norm_pos_iff.2 (hη0 h hh)
      · rw [map_sub, coeff_C, if_neg hI0', sub_zero]; exact hcc h hh I0 hI0'
    have e1 : coeff I (ex h) = coeff I (ex h - C (η h)) := by rw [map_sub, coeff_C, if_neg hI, sub_zero]
    rw [e1]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hd) I).trans_lt ?_
    rw [← supNorm_subst hs hc hd, hsd]; exact hlt
  have hctr' : IsContractingPolydisc B η ex := by
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · rw [← constantCoeff_subst_of_constantCoeff_eq_zero hs.zero, (hspec h).2, hctr.const h]
    · refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (hspec h).1) I).trans ?_
      rw [← supNorm_subst hs hc (hspec h).1, (hspec h).2]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hctr.contr h)
    · exact expansion_eq hs hc hex (Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion.isRestricted_C _) (by rw [Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion.subst_C hs, hctr.cst b hb])
  have hjac : ‖jacobianAtOrigin hv‖ = 1 := by
    have hid : IsContractingPolydisc B ((AlgHom.id k P).comp η) ex := by rw [AlgHom.id_comp]; exact hctr'
    obtain ⟨τ, hτ, hτe⟩ := hfib.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) ex hid
    have hmap : ∀ f : MvPowerSeries (Fin m) P, map ((AlgHom.id k P : P →+* P)) f = f := fun f => by
      ext I; simp [coeff_map]
    have hτ0 : ∀ l, constantCoeff (τ l) = 0 := fun l => (hτ l).2
    have hσ0 : ∀ l, constantCoeff (subst hv (τ l)) = 0 := fun l => by
      rw [constantCoeff_subst_of_constantCoeff_eq_zero hs.zero, hτ0]
    have hΨ : ∀ a, Ψ (y a) = subst (fun l => subst hv (τ l)) (Ψ (y a)) := fun a => by
      rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hτ0) hs.hasSubst, ← hmap (Ψ (y a)),
        ← hτe, (hspec _).2, hmap]
    have e1 : jacobianAtOrigin (fun a => Ψ (y a)) = jacobianAtOrigin (fun a => Ψ (y a)) * (jacobianAtOrigin τ * jacobianAtOrigin hv) := by
      conv_lhs => rw [show (fun a => Ψ (y a)) = fun a => subst (fun l => subst hv (τ l)) (Ψ (y a))
        from funext hΨ]
      rw [Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion.jacobianAtOrigin_subst hσ0, Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion.jacobianAtOrigin_subst hs.zero]
    have e2 : jacobianAtOrigin τ * jacobianAtOrigin hv = 1 := by
      have := hfib.et
      have e3 : jacobianAtOrigin (fun a => Ψ (y a)) * (jacobianAtOrigin τ * jacobianAtOrigin hv - 1) = 0 := by
        rw [mul_sub, mul_one, ← e1, sub_self]
      exact sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left this)
    have n1 := norm_jacobianAtOrigin_le_one (fun l => (hτ l).1)
    have n2 := norm_jacobianAtOrigin_le_one hs.int
    have n3 : ‖jacobianAtOrigin τ‖ * ‖jacobianAtOrigin hv‖ = 1 := by rw [← norm_mul, e2, norm_one]
    nlinarith [norm_nonneg (jacobianAtOrigin τ), norm_nonneg (jacobianAtOrigin hv)]
  exact ⟨⟨hv, fun l => (hgen.1 l).1, fun l => (hgen.1 l).2, hgen.2.1.1, hjac, ex,
    fun h => (hspec h).1, fun h => (hspec h).2, hcls⟩, rfl⟩

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
