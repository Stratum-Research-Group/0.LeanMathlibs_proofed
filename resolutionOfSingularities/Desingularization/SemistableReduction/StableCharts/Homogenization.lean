import Desingularization.SemistableReduction.StableCharts.IntegerScaledMap
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions

section
variable {R : Type u} [CommRing R] {e M M' : ℕ}

noncomputable def homogenize (μ : R) (q : ℕ) (Lo : MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) :
    MvPolynomial (Fin M') (MvPolynomial (Fin M) R) :=
  ∑ d ∈ Lo.support, monomial d (∑ a ∈ (Lo.coeff d).support,
    monomial a ((Lo.coeff d).coeff a * μ ^ (q - (a.degree + d.degree))))

variable {F : Type u} [NormedField F]

theorem finsuppProd_mul_pow_eq_pow_degree_mul (c : F) (s : Fin e → F) (d : Fin e →₀ ℕ) :
    (d.prod fun n k => (c * s n) ^ k) = c ^ d.degree * d.prod fun n k => s n ^ k := by
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    Finsupp.degree_eq_sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem eval₂_homogenize_mul_point (μ : R) (q : ℕ) (Lo : MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (h : ∀ d ∈ Lo.support, ∀ a ∈ (Lo.coeff d).support, a.degree + d.degree ≤ q)
    (π : R →+* F) (s : Fin M → F) (s' : Fin M' → F) :
    eval₂ (Desingularization.HenselianFunctions.evalPoint π fun i => π μ * s i) (fun i => π μ * s' i) (homogenize μ q Lo) =
      π μ ^ q * eval₂ (Desingularization.HenselianFunctions.evalPoint π s) s' Lo := by
  conv_rhs => rw [Lo.as_sum]
  simp only [homogenize, eval₂_sum, eval₂_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  conv_rhs => rw [(Lo.coeff d).as_sum]
  simp only [Desingularization.HenselianFunctions.evalPoint, coe_eval₂Hom, eval₂_sum, eval₂_monomial, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, finsuppProd_mul_pow_eq_pow_degree_mul, finsuppProd_mul_pow_eq_pow_degree_mul]
  have hp : π μ ^ (q - (a.degree + d.degree)) * (π μ ^ a.degree * π μ ^ d.degree) = π μ ^ q := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel (h d hd a ha)]
  linear_combination ((π ((Lo.coeff d).coeff a)) * (a.prod fun n k => s n ^ k) *
    (d.prod fun n k => s' n ^ k)) * hp

theorem totalDegree_homogenize_lt (μ : R) {q : ℕ} (hq : 0 < q)
    (Lo : MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (h : ∀ d ∈ Lo.support, d.degree < q) : (homogenize μ q Lo).totalDegree < q := by
  refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_lt_iff hq]
  intro d hd
  refine lt_of_le_of_lt (totalDegree_monomial_le _ _) ?_
  have := h d hd
  rwa [Finsupp.degree] at this

end

section
variable {B : Type u} [CommRing B] {F : Type u} [NormedField F] [IsUltrametricDist F] {e : ℕ}

theorem nnnorm_finsuppProd_pow_le_pow_degree (s : Fin e → F) (M : ℝ≥0) (hM : ∀ l, ‖s l‖₊ ≤ M) (d : Fin e →₀ ℕ) :
    ‖d.prod fun n k => s n ^ k‖₊ ≤ M ^ d.degree := by
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.degree_eq_sum, nnnorm_prod,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun i _ => by
    rw [nnnorm_pow]; exact pow_le_pow_left₀ zero_le (hM i) _

theorem nnnorm_le_one_of_pow_add_eval₂_eq_zero (φ : B →+* F) (hφ : ∀ c, ‖φ c‖₊ ≤ 1) {q : ℕ} (Lo : Fin e → MvPolynomial (Fin e) B)
    (hdeg : ∀ l, ∀ d ∈ (Lo l).support, d.degree < q) (s' : Fin e → F)
    (hs' : ∀ l, s' l ^ q + eval₂ φ s' (Lo l) = 0) : ∀ l, ‖s' l‖₊ ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨l₀, hl₀⟩ := hc
  set M : ℝ≥0 := Finset.univ.sup fun l => ‖s' l‖₊
  have hM : ∀ l, ‖s' l‖₊ ≤ M := fun l =>
    Finset.le_sup (f := fun l => ‖s' l‖₊) (Finset.mem_univ l)
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨l₀, Finset.mem_univ _⟩
    fun l => ‖s' l‖₊
  have hM1 : 1 < M := lt_of_lt_of_le hl₀ (hM l₀)
  have hq : 0 < q := by
    by_contra hq0
    push Not at hq0
    have : q = 0 := by omega
    subst this
    have h1 := hs' l
    have h2 : eval₂ φ s' (Lo l) = 0 := by
      rw [(Lo l).as_sum, eval₂_sum]
      exact Finset.sum_eq_zero fun d hd => absurd (hdeg l d hd) (Nat.not_lt_zero _)
    rw [h2, pow_zero, add_zero] at h1
    exact one_ne_zero h1
  have hbound : ‖eval₂ φ s' (Lo l)‖₊ ≤ M ^ (q - 1) := by
    rw [(Lo l).as_sum, eval₂_sum]
    refine nnnorm_sum_le_of_forall_nnnorm_le _ _ _ fun d hd => ?_
    rw [eval₂_monomial, nnnorm_mul]
    calc ‖φ ((Lo l).coeff d)‖₊ * ‖d.prod fun n k => s' n ^ k‖₊ ≤ 1 * M ^ d.degree :=
          mul_le_mul' (hφ _) (nnnorm_finsuppProd_pow_le_pow_degree s' M hM d)
      _ ≤ M ^ (q - 1) := by
          rw [one_mul]; exact pow_le_pow_right₀ hM1.le (by have := hdeg l d hd; omega)
  have h1 : ‖s' l ^ q‖₊ = ‖eval₂ φ s' (Lo l)‖₊ := by
    rw [eq_neg_of_add_eq_zero_left (hs' l), nnnorm_neg]
  rw [nnnorm_pow, ← hl] at h1
  have : M ^ q ≤ M ^ (q - 1) := h1 ▸ hbound
  have h3 : M ^ (q - 1) < M ^ q := pow_lt_pow_right₀ hM1 (by omega)
  exact absurd this (not_le.2 h3)

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
