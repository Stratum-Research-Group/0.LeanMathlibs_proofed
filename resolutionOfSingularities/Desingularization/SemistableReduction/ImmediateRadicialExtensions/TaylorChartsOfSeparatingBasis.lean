import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TaylorCharts

open scoped NNReal
open IntermediateField
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isTranscendenceBasis_of_isSeparatingTranscendenceBasis {n : ℕ} {τ : Fin n → K} (h : IsSeparatingTranscendenceBasis k τ) : IsTranscendenceBasis k τ := by
  have hF : Algebra.IsAlgebraic (adjoin k (Set.range τ)) K :=
    ⟨fun g => (h.2 g).isIntegral.isAlgebraic⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range τ)) K := (isAlgebraic_adjoin_iff_top).1 hF
  exact h.1.isTranscendenceBasis_iff_isAlgebraic.2 this

lemma card_eq_of_isSeparatingTranscendenceBasis {n n' : ℕ} {τ : Fin n → K} {τ' : Fin n' → K} (h : IsSeparatingTranscendenceBasis k τ)
    (h' : IsSeparatingTranscendenceBasis k τ') : n = n' := by
  have := (isTranscendenceBasis_of_isSeparatingTranscendenceBasis h).cardinalMk_eq (isTranscendenceBasis_of_isSeparatingTranscendenceBasis h')
  simpa using this

section
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] (v : Valuation K ℝ≥0) {n : ℕ} (τ : Fin n → K)
  {c : ℝ≥0} (hc : 1 ≤ c) (hopb : IsAlmostOrthogonalPBasis v p τ c)
include hc hopb

theorem exists_sum_monomial_mul_pow_pow_eq : ∀ (N : ℕ) (h : K), ∃ (ι : Type) (_ : Fintype ι) (E : ι → Fin n → ℕ) (g : ι → K),
    h = ∑ s, (∏ i, τ i ^ E s i) * g s ^ p ^ N ∧
      ∀ s, v ((∏ i, τ i ^ E s i) * g s ^ p ^ N) ≤ c ^ p ^ N * v h := by
  intro N
  induction N with
  | zero =>
    intro h
    refine ⟨Unit, inferInstance, fun _ _ => 0, fun _ => h, by simp, fun _ => ?_⟩
    simp only [pow_zero, Finset.prod_const_one, one_mul, pow_one]
    exact le_mul_of_one_le_left (by positivity) hc
  | succ N ih =>
    intro h
    obtain ⟨ι, hι, E, g, hsum, hbd⟩ := ih h
    choose a ha hab using fun s => hopb.2 (g s)
    refine ⟨ι × (Fin n → Fin p), inferInstance, fun x i => E x.1 i + (x.2 i : ℕ) * p ^ N,
      fun x => a x.1 x.2, ?_, fun x => ?_⟩
    · conv_lhs => rw [hsum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hg : g s ^ p ^ N = ∑ I, (basisMonomial τ I) ^ p ^ N * a s I ^ p ^ (N + 1) := by
        rw [ha s, sum_pow_char_pow]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [mul_pow, ← pow_mul, ← pow_succ']
      rw [hg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp only [basisMonomial, ← Finset.prod_pow, ← mul_assoc, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
    · obtain ⟨s, I⟩ := x
      have h1 := hab s I
      have h2 := hbd s
      simp only
      have e : (∏ i, τ i ^ (E s i + (I i : ℕ) * p ^ N)) * a s I ^ p ^ (N + 1) =
          (∏ i, τ i ^ E s i) * (basisMonomial τ I * a s I ^ p) ^ p ^ N := by
        rw [mul_pow, ← mul_assoc]
        congr 1
        · rw [basisMonomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_mul, ← pow_add]
        · rw [← pow_mul, pow_succ']
      rw [e, map_mul, map_pow]
      calc v (∏ i, τ i ^ E s i) * v (basisMonomial τ I * a s I ^ p) ^ p ^ N
          ≤ v (∏ i, τ i ^ E s i) * (c * v (g s)) ^ p ^ N := by gcongr
        _ = c ^ p ^ N * v ((∏ i, τ i ^ E s i) * g s ^ p ^ N) := by
            rw [map_mul, map_pow, mul_pow]; ring
        _ ≤ c ^ p ^ N * (c ^ p ^ N * v h) := by gcongr
        _ = c ^ (p ^ N + p ^ N) * v h := by rw [pow_add]; ring
        _ ≤ c ^ p ^ (N + 1) * v h := by
            gcongr
            rw [pow_succ]; nlinarith [hp.out.two_le, Nat.one_le_pow N p hp.out.pos]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime]
  [CharP K p] [CharP P p]

lemma norm_apply_le_of_dLe {η Q : K → P} {d : ℝ} (hd : d < 1) (h : Desingularization.NonarchimedeanAnalysis.DistLE η Q d) (x : K) :
    ‖Q x‖ ≤ ‖η x‖ := by
  have h1 := IsUltrametricDist.norm_add_le_max (Q x - η x) (η x)
  rw [sub_add_cancel] at h1
  refine h1.trans (max_le ?_ le_rfl)
  exact (h x).trans (mul_le_of_le_one_left (norm_nonneg _) hd.le)

theorem algHom_eq_of_near_of_apply_basis_eq (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (hη : ∀ g, ‖η g‖ = v g) {n : ℕ}
    (τ : Fin n → K) {c : ℝ≥0} (hc : 1 ≤ c) (hopb : IsAlmostOrthogonalPBasis v p τ c) (Q Q' : K →ₐ[k] P) {d : ℝ}
    (hd0 : 0 ≤ d) (hdc : d * c < 1) (hQ : Desingularization.NonarchimedeanAnalysis.DistLE (⇑η) (⇑Q) d) (hQ' : Desingularization.NonarchimedeanAnalysis.DistLE (⇑η) (⇑Q') d)
    (hτ : ∀ i, Q (τ i) = Q' (τ i)) : Q = Q' := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hd1 : d < 1 := lt_of_le_of_lt (le_mul_of_one_le_right hd0 hc1) hdc
  ext h
  by_contra hne
  have hx : 0 < ‖Q h - Q' h‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hbound : ∀ N, ‖Q h - Q' h‖ ≤ (d * c) ^ p ^ N * v h := by
    intro N
    obtain ⟨ι, _, E, g, hsum, hbd⟩ := exists_sum_monomial_mul_pow_pow_eq v τ hc hopb N h
    have hdiff : Q h - Q' h = ∑ s, Q (∏ i, τ i ^ E s i) * (Q (g s) - Q' (g s)) ^ p ^ N := by
      conv_lhs => rw [hsum]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : Q (∏ i, τ i ^ E s i) = Q' (∏ i, τ i ^ E s i) := by simp [map_prod, map_pow, hτ]
      rw [map_mul, map_mul, this, map_pow, map_pow, ← mul_sub, sub_pow_char_pow]
    rw [hdiff]
    refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ (by positivity) fun s _ => ?_
    have hg : ‖Q (g s) - Q' (g s)‖ ≤ d * v (g s) := by
      have := IsUltrametricDist.norm_add_le_max (Q (g s) - η (g s)) (η (g s) - Q' (g s))
      rw [sub_add_sub_cancel] at this
      refine this.trans (max_le ?_ ?_)
      · rw [← hη]; exact hQ (g s)
      · rw [norm_sub_rev, ← hη]; exact hQ' (g s)
    have hb := hbd s
    rw [map_mul, map_pow] at hb
    rw [norm_mul, norm_pow]
    calc ‖Q (∏ i, τ i ^ E s i)‖ * ‖Q (g s) - Q' (g s)‖ ^ p ^ N
        ≤ v (∏ i, τ i ^ E s i) * (d * v (g s)) ^ p ^ N := by
          gcongr
          · exact (norm_apply_le_of_dLe hd1 hQ _).trans (hη _).le
      _ = d ^ p ^ N * ((v (∏ i, τ i ^ E s i) * v (g s) ^ p ^ N : ℝ≥0) : ℝ) := by
          push_cast; ring
      _ ≤ d ^ p ^ N * ((c ^ p ^ N * v h : ℝ≥0) : ℝ) := by gcongr
      _ = (d * c) ^ p ^ N * v h := by push_cast; ring
  have hdc0 : 0 ≤ d * c := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hx (by positivity : (0:ℝ) < v h + 1)) hdc
  have h1 := hbound m
  have h2 : (d * c) ^ p ^ m ≤ (d * c) ^ m :=
    pow_le_pow_of_le_one hdc0 hdc.le (Nat.lt_pow_self hp.out.one_lt).le
  have h3 : (d * c) ^ m * v h < ‖Q h - Q' h‖ := by
    rw [lt_div_iff₀ (by positivity)] at hm
    nlinarith [NNReal.coe_nonneg (v h), pow_nonneg hdc0 m]
  nlinarith [NNReal.coe_nonneg (v h)]

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.TaylorCharts
