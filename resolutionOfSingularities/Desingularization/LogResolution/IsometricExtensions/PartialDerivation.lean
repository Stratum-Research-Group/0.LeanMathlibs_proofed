import Desingularization.LogResolution.IsometricExtensions.PowerApproximation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {p : ℕ} [hp : Fact p.Prime] [CharP E p]

lemma norm_natCast_eq_one {i : ℕ} (h0 : 0 < i) (hi : i < p) : ‖(i : E)‖ = 1 := by
  have hcop : Nat.Coprime i p :=
    (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => by
      exact absurd (Nat.le_of_dvd h0 h) (by omega)))
  have hb := Nat.gcd_eq_gcd_ab i p
  rw [hcop] at hb
  have h1 : ((i.gcdA p : ℤ) : E) * (i : E) = 1 := by
    have := congrArg (fun z : ℤ => (z : E)) hb
    simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      CharP.cast_eq_zero] at this
    linear_combination -this
  have ha := IsUltrametricDist.norm_intCast_le_one E (i.gcdA p)
  have hn := IsUltrametricDist.norm_natCast_le_one E i
  have := congrArg norm h1
  rw [norm_mul, norm_one] at this
  by_contra hne
  have hlt : ‖(i : E)‖ < 1 := lt_of_le_of_ne hn hne
  nlinarith [norm_nonneg ((i.gcdA p : ℤ) : E), norm_nonneg (i : E)]

variable {K : Subfield E} {δ : E →+ E} {u : E} {r : ℝ}

lemma apply_pow_succ_of_leibniz (hδm : ∀ x y, δ (x * y) = x * δ y + y * δ x) (hu : δ u = 1) (i : ℕ) :
    δ (u ^ (i + 1)) = ((i + 1 : ℕ) : E) * u ^ i := by
  induction i with
  | zero => simp [hu]
  | succ i ih => rw [pow_succ, hδm, ih, hu]; push_cast; ring

lemma apply_one_eq_zero_of_leibniz (hδm : ∀ x y, δ (x * y) = x * δ y + y * δ x) : δ 1 = 0 := by
  have := hδm 1 1; simp at this; exact this

theorem coeff_eq_zero_of_sum_mul_pow_eq_zero_of_leibniz (hδm : ∀ x y, δ (x * y) = x * δ y + y * δ x) (hu : δ u = 1)
    (hK : ∀ s ∈ K, δ s ∈ K) (hr : ∀ s ∈ K, ‖δ s‖ ≤ r * ‖s‖) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu1 : ‖u‖ ≤ 1) : ∀ n, n ≤ p → ∀ d : ℕ → E, (∀ i, d i ∈ K) →
      ∑ i ∈ Finset.range n, d i * u ^ i = 0 → ∀ i < n, d i = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ i hi; omega
  | succ n ih =>
    intro hn d hd hsum
    suffices hdn : d n = 0 by
      rw [Finset.sum_range_succ, hdn, zero_mul, add_zero] at hsum
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact ih (by omega) d hd hsum i h
      · rw [h]; exact hdn
    by_contra hdn
    set e : ℕ → E := fun i => d i / d n
    have he : ∀ i, e i ∈ K := fun i => div_mem (hd i) (hd n)
    have hen : e n = 1 := div_self hdn
    have hsum' : ∑ i ∈ Finset.range (n + 1), e i * u ^ i = 0 := by
      have : ∑ i ∈ Finset.range (n + 1), e i * u ^ i =
          (∑ i ∈ Finset.range (n + 1), d i * u ^ i) / d n := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [e]; ring
      rw [this, hsum, zero_div]
    have hder : ∑ i ∈ Finset.range n, (δ (e i) + ((i + 1 : ℕ) : E) * e (i + 1)) * u ^ i = 0 := by
      have h1 := congrArg δ hsum'
      rw [map_sum, map_zero] at h1
      have h2 : ∀ i, δ (e i * u ^ i) = δ (e i) * u ^ i + e i * δ (u ^ i) := fun i => by
        rw [hδm]; ring
      simp only [h2, Finset.sum_add_distrib] at h1
      rw [Finset.sum_range_succ, hen, apply_one_eq_zero_of_leibniz hδm, zero_mul, add_zero,
        Finset.sum_range_succ' (fun i => e i * δ (u ^ i)), pow_zero, apply_one_eq_zero_of_leibniz hδm, mul_zero,
        add_zero] at h1
      simp only [apply_pow_succ_of_leibniz hδm hu] at h1
      rw [← h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hcoef := ih (by omega) (fun i => δ (e i) + ((i + 1 : ℕ) : E) * e (i + 1))
      (fun i => add_mem (hK _ (he i)) (mul_mem (natCast_mem K _) (he _))) hder
    have hchain : ∀ i ≤ n, ‖e i‖ ≤ r ^ i * ‖e 0‖ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ihi =>
        intro hi
        have h1 := hcoef i (by omega)
        have h2 : ((i + 1 : ℕ) : E) * e (i + 1) = - δ (e i) := by linear_combination h1
        have h3 : ‖e (i + 1)‖ = ‖δ (e i)‖ := by
          have := congrArg norm h2
          rwa [norm_mul, norm_natCast_eq_one (by omega) (by omega), one_mul, norm_neg] at this
        rw [h3, pow_succ]
        calc ‖δ (e i)‖ ≤ r * ‖e i‖ := hr _ (he i)
          _ ≤ r * (r ^ i * ‖e 0‖) := mul_le_mul_of_nonneg_left (ihi (by omega)) hr0
          _ = r ^ i * r * ‖e 0‖ := by ring
    have h0eq : e 0 = -∑ i ∈ Finset.range n, e (i + 1) * u ^ (i + 1) := by
      rw [Finset.sum_range_succ'] at hsum'
      simp only [pow_zero, mul_one] at hsum'
      linear_combination hsum'
    have hle : ‖e 0‖ ≤ r * ‖e 0‖ := by
      conv_lhs => rw [h0eq, norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [norm_mul, norm_pow]
      calc ‖e (i + 1)‖ * ‖u‖ ^ (i + 1) ≤ r ^ (i + 1) * ‖e 0‖ * 1 :=
            mul_le_mul (hchain _ (by omega)) (pow_le_one₀ (norm_nonneg _) hu1) (by positivity)
              (by positivity)
        _ ≤ r * ‖e 0‖ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right (by
              calc r ^ (i + 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1.le (by omega)
                _ = r := pow_one r) (norm_nonneg _)
    have he0 : e 0 = 0 := by
      have : ‖e 0‖ = 0 := by nlinarith [norm_nonneg (e 0)]
      exact norm_eq_zero.1 this
    have := hchain n le_rfl
    rw [hen, he0, norm_zero, mul_zero, norm_one] at this
    linarith

end

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

lemma coeff_single_one_mul {R : Type u} [CommRing R] (a : Fin j) (f g : MvPowerSeries (Fin j) R) :
    coeff (Finsupp.single a 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single a 1) g + coeff (Finsupp.single a 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff_apply]

variable (G) in
noncomputable def partialDeriv (a : Fin j) : G.E →+ G.E where
  toFun x := coeff (Finsupp.single a 1) (G.taylor x)
  map_zero' := by simp
  map_add' x y := by simp

lemma partialDeriv_apply (a : Fin j) (x : G.E) : partialDeriv G a x = coeff (Finsupp.single a 1) (G.taylor x) := rfl

lemma partialDeriv_mul (a : Fin j) (x y : G.E) : partialDeriv G a (x * y) = x * partialDeriv G a y + y * partialDeriv G a x := by
  simp only [partialDeriv_apply, map_mul, coeff_single_one_mul, constantCoeff_taylor]; ring

lemma partialDeriv_embedding_coordinate (a : Fin j) : partialDeriv G a (G.ψ (G.u a)) = 1 := by
  rw [partialDeriv_apply, G.taylor_coordinate, map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_add,
    coeff_X, if_pos rfl]

lemma norm_partialDeriv_le (a : Fin j) (x : G.E) : ‖partialDeriv G a x‖ ≤ ‖x‖ := G.norm_coeff_taylor_le x _

lemma constantCoeff_artinSchreierSubst (a : Fin j) {R : Type u} [NormedField R] (π : R) (m : Fin j) :
    constantCoeff (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j R) = 0 := by
  unfold artinSchreierSubst
  split_ifs
  · simp [hp.out.ne_zero]
  · simp

lemma coeff_single_one_artinSchreierSubst (a b : Fin j) {R : Type u} [NormedField R] (π : R) :
    coeff (Finsupp.single a 1) (artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j R) = if b = a then -(π ^ (p - 1)) else 0 := by
  classical
  unfold artinSchreierSubst
  split_ifs with h
  · subst h
    rw [map_sub, X_pow_eq, coeff_monomial, if_neg, coeff_C_mul, coeff_X, if_pos rfl]
    · ring
    · intro h2
      have := congrArg (fun f => f b) h2
      simp at this
      exact hp.out.one_lt.ne this
  · rw [coeff_X, if_neg]
    intro h2
    exact h (Finsupp.single_left_injective one_ne_zero h2.symm)

end

end Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz
