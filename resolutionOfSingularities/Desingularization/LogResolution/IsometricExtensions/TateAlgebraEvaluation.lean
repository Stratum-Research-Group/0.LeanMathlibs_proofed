import Desingularization.LogResolution.IsometricExtensions.TateAlgebra
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslationComposition

section
variable {σ τ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma eq_zero_of_forall_norm_le_mul {x : P} {B : ℝ} (h : ∀ ε : ℝ, 0 < ε → ‖x‖ ≤ ε * B) : x = 0 := by
  rw [← norm_le_zero_iff]
  by_contra hpos
  push Not at hpos
  rcases le_or_gt B 0 with hB | hB
  · have := h 1 one_pos; nlinarith
  · have := h (‖x‖ / (2 * B)) (by positivity)
    have e : ‖x‖ / (2 * B) * B = ‖x‖ / 2 := by field_simp
    linarith

lemma coeffNormLeOne_mul {f g : MvPowerSeries σ P} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f * g) := by
  classical
  intro I; simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I

lemma coeffNormLeOne_one : CoeffNormLeOne (1 : MvPowerSeries σ P) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma coeffNormLeOne_pow {f : MvPowerSeries σ P} (hf : CoeffNormLeOne f) (n : ℕ) : CoeffNormLeOne (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact coeffNormLeOne_one
  | succ n ih => rw [pow_succ]; exact coeffNormLeOne_mul ih hf

lemma coeffNormLeOne_prod {ι : Type*} (s : Finset ι) (g : ι → MvPowerSeries σ P) (hg : ∀ x, CoeffNormLeOne (g x)) :
    CoeffNormLeOne (∏ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact coeffNormLeOne_one
  | insert x s hx ih => rw [Finset.prod_insert hx]; exact coeffNormLeOne_mul (hg x) ih

lemma supNorm_le_of_forall_lt {f : MvPowerSeries σ P} {ε : ℝ} (hε : 0 < ε) (h : ∀ I, ‖coeff I f‖ < ε) :
    Desingularization.NonarchimedeanAnalysis.supNorm f ≤ ε := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le fun I => (h I).le

theorem map_mul_of_map_mul_mvPolynomial (Φ : MvPowerSeries σ P → MvPowerSeries τ P)
    (hadd : ∀ f g, Desingularization.NonarchimedeanAnalysis.IsRestricted f → Desingularization.NonarchimedeanAnalysis.IsRestricted g → Φ (f + g) = Φ f + Φ g)
    (hpoly : ∀ p q : MvPolynomial σ P, Φ ((p : MvPowerSeries σ P) * q) = Φ p * Φ q)
    (hbd : ∀ f, Desingularization.NonarchimedeanAnalysis.IsRestricted f → ∀ J, ‖coeff J (Φ f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f)
    {f g : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Φ (f * g) = Φ f * Φ g := by
  classical
  ext J
  rw [← sub_eq_zero, ← map_sub]
  refine eq_zero_of_forall_norm_le_mul (B := 4 * (Desingularization.NonarchimedeanAnalysis.supNorm g + Desingularization.NonarchimedeanAnalysis.supNorm f)) fun ε hε => ?_
  obtain ⟨p₀, hp, hp'⟩ := exists_mvPolynomial_norm_coeff_sub_lt hf hε
  obtain ⟨q₀, hq, -⟩ := exists_mvPolynomial_norm_coeff_sub_lt hg hε
  have hpr := isRestricted_coe (σ := σ) p₀
  have hqr := isRestricted_coe (σ := σ) q₀
  have hpq := hpoly p₀ q₀
  set p : MvPowerSeries σ P := (p₀ : MvPowerSeries σ P)
  set q : MvPowerSeries σ P := (q₀ : MvPowerSeries σ P)
  have hfp : Desingularization.NonarchimedeanAnalysis.IsRestricted (f - p) := isRestricted_sub hf hpr
  have hgq : Desingularization.NonarchimedeanAnalysis.IsRestricted (g - q) := isRestricted_sub hg hqr
  have e1 : f * g = (f - p) * g + (p * (g - q) + p * q) := by ring
  have h1 : Φ (f * g) = Φ ((f - p) * g) + (Φ (p * (g - q)) + Φ p * Φ q) := by
    rw [e1, hadd _ _ (isRestricted_mul hfp hg) (isRestricted_add (isRestricted_mul hpr hgq) (isRestricted_mul hpr hqr)),
      hadd _ _ (isRestricted_mul hpr hgq) (isRestricted_mul hpr hqr), hpq]
  have e2 : Φ f = Φ (f - p) + Φ p := by rw [← hadd _ _ hfp hpr, sub_add_cancel]
  have e3 : Φ g = Φ (g - q) + Φ q := by rw [← hadd _ _ hgq hqr, sub_add_cancel]
  have E : Φ (f * g) - Φ f * Φ g =
      Φ ((f - p) * g) + Φ (p * (g - q)) - Φ (f - p) * Φ g - Φ p * Φ (g - q) := by
    rw [h1, e2, e3]; ring
  rw [E]
  have hfB := IsRestricted.hasBoundedCoeffs hf
  have hgB := IsRestricted.hasBoundedCoeffs hg
  have sfp : Desingularization.NonarchimedeanAnalysis.supNorm (f - p) ≤ ε := supNorm_le_of_forall_lt hε hp
  have sgq : Desingularization.NonarchimedeanAnalysis.supNorm (g - q) ≤ ε := supNorm_le_of_forall_lt hε hq
  have sp : Desingularization.NonarchimedeanAnalysis.supNorm p ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => (hp' I).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hfB I)
  have n0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f
  have n1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg g
  have t1 : ‖coeff J (Φ ((f - p) * g))‖ ≤ ε * Desingularization.NonarchimedeanAnalysis.supNorm g :=
    (hbd _ (isRestricted_mul hfp hg) J).trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (IsRestricted.hasBoundedCoeffs hfp) hgB).trans
      (mul_le_mul_of_nonneg_right sfp n1))
  have t2 : ‖coeff J (Φ (p * (g - q)))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * ε :=
    (hbd _ (isRestricted_mul hpr hgq) J).trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (IsRestricted.hasBoundedCoeffs hpr) (IsRestricted.hasBoundedCoeffs hgq)).trans
      (mul_le_mul sp sgq (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) n0))
  have t3 : ‖coeff J (Φ (f - p) * Φ g)‖ ≤ ε * Desingularization.NonarchimedeanAnalysis.supNorm g :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le hε.le n1 (fun I => (hbd _ hfp I).trans sfp) (fun I => hbd _ hg I) J
  have t4 : ‖coeff J (Φ p * Φ (g - q))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * ε :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le n0 hε.le (fun I => (hbd _ hpr I).trans sp) (fun I => (hbd _ hgq I).trans sgq) J
  simp only [map_sub, map_add]
  have := norm_sub_le (coeff J (Φ ((f - p) * g)) + coeff J (Φ (p * (g - q))) - coeff J (Φ (f - p) * Φ g))
    (coeff J (Φ p * Φ (g - q)))
  have := norm_sub_le (coeff J (Φ ((f - p) * g)) + coeff J (Φ (p * (g - q)))) (coeff J (Φ (f - p) * Φ g))
  have := norm_add_le (coeff J (Φ ((f - p) * g))) (coeff J (Φ (p * (g - q))))
  nlinarith

theorem eq_of_eq_on_mvPolynomial (Φ Φ' : MvPowerSeries σ P → MvPowerSeries τ P)
    (hadd : ∀ f g, Desingularization.NonarchimedeanAnalysis.IsRestricted f → Desingularization.NonarchimedeanAnalysis.IsRestricted g → Φ (f + g) = Φ f + Φ g)
    (hadd' : ∀ f g, Desingularization.NonarchimedeanAnalysis.IsRestricted f → Desingularization.NonarchimedeanAnalysis.IsRestricted g → Φ' (f + g) = Φ' f + Φ' g)
    (hpoly : ∀ p : MvPolynomial σ P, Φ p = Φ' p)
    (hbd : ∀ f, Desingularization.NonarchimedeanAnalysis.IsRestricted f → ∀ J, ‖coeff J (Φ f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f)
    (hbd' : ∀ f, Desingularization.NonarchimedeanAnalysis.IsRestricted f → ∀ J, ‖coeff J (Φ' f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f)
    {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Φ f = Φ' f := by
  ext J
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_norm_le_mul (B := 2) fun ε hε => ?_
  obtain ⟨p₀, hp, -⟩ := exists_mvPolynomial_norm_coeff_sub_lt hf hε
  have hpr := isRestricted_coe (σ := σ) p₀
  have hp0 := hpoly p₀
  set p : MvPowerSeries σ P := (p₀ : MvPowerSeries σ P)
  have hfp : Desingularization.NonarchimedeanAnalysis.IsRestricted (f - p) := isRestricted_sub hf hpr
  have h1 := hadd _ _ hfp hpr
  have h2 := hadd' _ _ hfp hpr
  rw [sub_add_cancel] at h1 h2
  rw [h1, h2, hp0, map_add, map_add, add_sub_add_right_eq_sub]
  have sfp : Desingularization.NonarchimedeanAnalysis.supNorm (f - p) ≤ ε := supNorm_le_of_forall_lt hε hp
  have := norm_sub_le (coeff J (Φ (f - p))) (coeff J (Φ' (f - p)))
  linarith [hbd _ hfp J, hbd' _ hfp J]

end

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_monomialEval_le_one {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) (I : Fin m →₀ ℕ) : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I‖ ≤ 1 := by
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one hb I

lemma norm_evalTsum_le {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {f : MvPowerSeries (Fin m) P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum b f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialEval_le_one hb I)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I)

lemma evalTsum_coe (b : Fin m → P) (p : MvPolynomial (Fin m) P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (p : MvPowerSeries (Fin m) P) = MvPolynomial.eval b p := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_sum (s := p.support) (fun I hI => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hI, zero_mul])]
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.coeff_coe]; rfl

variable [CompleteSpace P]

lemma summable_coeff_mul_monomialEval {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {f : MvPowerSeries (Fin m) P}
    (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Summable fun I => coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε => (hf ε hε).subset fun I hI => by
    simp only [Set.mem_ofPred_eq] at hI ⊢
    rw [norm_mul] at hI
    exact hI.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialEval_le_one hb I))

lemma evalTsum_add {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {f g : MvPowerSeries (Fin m) P}
    (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.evalTsum b (f + g) = Desingularization.NonarchimedeanAnalysis.evalTsum b f + Desingularization.NonarchimedeanAnalysis.evalTsum b g := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, map_add, add_mul]
  exact (summable_coeff_mul_monomialEval hb hf).tsum_add (summable_coeff_mul_monomialEval hb hg)

lemma evalTsum_mul {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {f g : MvPowerSeries (Fin m) P}
    (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.evalTsum b (f * g) = Desingularization.NonarchimedeanAnalysis.evalTsum b f * Desingularization.NonarchimedeanAnalysis.evalTsum b g := by
  have := map_mul_of_map_mul_mvPolynomial (σ := Fin m) (τ := Fin m) (fun f => C (Desingularization.NonarchimedeanAnalysis.evalTsum b f))
    (fun f g hf hg => by rw [evalTsum_add hb hf hg, map_add])
    (fun p q => by rw [← MvPolynomial.coe_mul, evalTsum_coe, evalTsum_coe, evalTsum_coe, map_mul, map_mul])
    (fun f hf J => by
      rw [coeff_C]; split_ifs
      · exact norm_evalTsum_le hb (IsRestricted.hasBoundedCoeffs hf)
      · rw [norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hf hg
  rw [← map_mul] at this
  exact C_injective this

noncomputable def evalTateRingHom (b : Fin m → P) (hb : ∀ l, ‖b l‖ ≤ 1) : tateAlgebra (Fin m) P →+* P where
  toFun f := Desingularization.NonarchimedeanAnalysis.evalTsum b (f : MvPowerSeries (Fin m) P)
  map_one' := by
    change Desingularization.NonarchimedeanAnalysis.evalTsum b (1 : MvPowerSeries (Fin m) P) = 1
    rw [← MvPolynomial.coe_one, evalTsum_coe, map_one]
  map_mul' f g := evalTsum_mul hb f.2 g.2
  map_zero' := by
    change Desingularization.NonarchimedeanAnalysis.evalTsum b (0 : MvPowerSeries (Fin m) P) = 0
    rw [← MvPolynomial.coe_zero, evalTsum_coe, map_zero]
  map_add' f g := evalTsum_add hb f.2 g.2

lemma evalTateRingHom_apply (b : Fin m → P) (hb : ∀ l, ‖b l‖ ≤ 1) (f : tateAlgebra (Fin m) P) :
    evalTateRingHom b hb f = Desingularization.NonarchimedeanAnalysis.evalTsum b (f : MvPowerSeries (Fin m) P) := rfl

end

end Desingularization.LogResolution.FiberSystems.TranslationComposition
