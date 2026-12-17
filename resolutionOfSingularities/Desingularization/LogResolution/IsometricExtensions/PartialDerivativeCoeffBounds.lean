import Desingularization.LogResolution.IsometricExtensions.HullOfGenerators
import Desingularization.CompleteValuedFields.AdmissibleSubst
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslationComposition

section
variable {P : Type u} [NormedField P]

lemma coeff_formalPartialDeriv {σ : Type} (b : σ) (f : MvPowerSeries σ P) (I : σ →₀ ℕ) :
    coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = ((I b + 1 : ℕ) : P) * coeff (I + Finsupp.single b 1) f := rfl

lemma formalPartialDeriv_eq_pderiv {σ : Type} (b : σ) (f : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f = MvPowerSeries.pderiv (R := P) b f := by
  ext I; rw [coeff_formalPartialDeriv, MvPowerSeries.coeff_pderiv, mul_comm]; push_cast; rfl

lemma constantCoeff_formalPartialDeriv {σ : Type} (b : σ) (f : MvPowerSeries σ P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = coeff (Finsupp.single b 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalPartialDeriv]; simp

lemma constantCoeff_jacobian {j : ℕ} (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) = jacobianAtOrigin F := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian jacobianAtOrigin
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [constantCoeff_formalPartialDeriv]

lemma jacobianAtOrigin_map {σ : Type} [Fintype σ] [DecidableEq σ] {Q : Type u} [NormedField Q] (g : P →+* Q)
    (F : σ → MvPowerSeries σ P) : jacobianAtOrigin (fun a => map g (F a)) = g (jacobianAtOrigin F) := by
  unfold jacobianAtOrigin
  rw [RingHom.map_det]
  congr 1

lemma exists_eq_single_of_degree_eq_one {σ : Type} {d : σ →₀ ℕ} (h : d.degree = 1) : ∃ c, d = Finsupp.single c 1 := by
  classical
  have h1 : Multiset.card (Finsupp.toMultiset d) = 1 := by
    rw [Finsupp.card_toMultiset]; rw [Finsupp.degree] at h; exact h
  obtain ⟨c, hc⟩ := Multiset.card_eq_one.1 h1
  refine ⟨c, ?_⟩
  rw [← Finsupp.toMultiset_toFinsupp d, hc]; simp

end

section
variable {P : Type u} [NormedField P] {σ : Type} [Fintype σ] [DecidableEq σ]

lemma degree_le_order_prod_pow {τ : σ → MvPowerSeries σ P} (hτ : ∀ i, constantCoeff (τ i) = 0) (d : σ →₀ ℕ) :
    (d.degree : ℕ∞) ≤ order (d.prod fun s e => τ s ^ e) := by
  unfold Finsupp.prod
  refine le_trans ?_ (le_order_prod _ _)
  have : (d.degree : ℕ∞) = ∑ i ∈ d.support, ((d i : ℕ) : ℕ∞) := by
    show ((∑ i ∈ d.support, d i : ℕ) : ℕ∞) = _
    push_cast; rfl
  rw [this]
  exact Finset.sum_le_sum fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (hτ s)

lemma coeff_single_one_prod_pow_eq_zero {τ : σ → MvPowerSeries σ P} (hτ : ∀ i, constantCoeff (τ i) = 0)
    (d : σ →₀ ℕ) (b : σ) (hd : d.degree ≠ 1) :
    coeff (Finsupp.single b 1) (d.prod fun s e => τ s ^ e) = 0 := by
  by_cases h0 : d.degree = 0
  · rw [Finsupp.degree_eq_zero_iff] at h0
    subst h0
    simp [coeff_one]
  · apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ (degree_le_order_prod_pow hτ d)
    rw [Finsupp.degree_single]
    exact_mod_cast (by omega : 1 < d.degree)

lemma coeff_single_one_subst {τ : σ → MvPowerSeries σ P} (hτ : ∀ i, constantCoeff (τ i) = 0)
    (f : MvPowerSeries σ P) (b : σ) :
    coeff (Finsupp.single b 1) (subst τ f) =
      ∑ c, coeff (Finsupp.single c 1) f * coeff (Finsupp.single b 1) (τ c) := by
  have hs : HasSubst τ := hasSubst_of_constantCoeff_zero hτ
  rw [coeff_subst hs, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun c => Finsupp.single c 1)]
  · rw [Finset.sum_image (fun x _ y _ h => Finsupp.single_left_injective one_ne_zero h)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [Finsupp.prod_single_index, smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    by_contra hne
    apply hd
    have : d.degree ≠ 1 := fun h1 => by
      obtain ⟨c, hc⟩ := exists_eq_single_of_degree_eq_one h1
      exact hne ⟨c, hc.symm⟩
    rw [coeff_single_one_prod_pow_eq_zero hτ d b this, smul_zero]

theorem jacobianAtOrigin_subst {τ : σ → MvPowerSeries σ P} (hτ : ∀ i, constantCoeff (τ i) = 0)
    (F : σ → MvPowerSeries σ P) : jacobianAtOrigin (fun a => subst τ (F a)) = jacobianAtOrigin F * jacobianAtOrigin τ := by
  unfold jacobianAtOrigin
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp [Matrix.mul_apply, coeff_single_one_subst hτ]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

lemma norm_eq_of_sub_lt {x y : P} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h1 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (x - y) y
  have h2 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  rw [norm_sub_rev] at h2
  have a1 : ‖x‖ ≤ ‖y‖ := h1.trans (max_le h.le le_rfl)
  have a2 : ‖y‖ ≤ ‖x‖ := by
    rcases le_max_iff.1 h2 with h5 | h5
    · linarith
    · exact h5
  exact le_antisymm a1 a2

lemma norm_coeff_formalPartialDeriv_le {σ : Type} (b : σ) (f : MvPowerSeries σ P) (I : σ →₀ ℕ) :
    ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f)‖ ≤ ‖coeff (I + Finsupp.single b 1) f‖ := by
  rw [coeff_formalPartialDeriv, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one P _)

lemma norm_coeff_subst_le {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, CoeffNormLeOne (a s)) {f : MvPowerSeries σ P} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C) (e : τ →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ C := by
  classical
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f e)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  refine mul_le_of_le_one_right hC ?_ |>.trans' (mul_le_mul_of_nonneg_right (hf d) (norm_nonneg _))
  have key : ∀ (s : Finset σ) (g : σ → MvPowerSeries τ P), (∀ x, CoeffNormLeOne (g x)) →
      ∀ J, ‖coeff J (∏ x ∈ s, g x)‖ ≤ 1 := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => intro J; rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp
    | insert x s hx ih =>
      intro J; rw [Finset.prod_insert hx]
      simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one (hg x) ih J
  have hpow : ∀ x (n : ℕ), CoeffNormLeOne (a x ^ n) := by
    intro x n; induction n with
    | zero => intro J; rw [pow_zero, coeff_one]; split_ifs <;> simp
    | succ n ih => intro J; rw [pow_succ]; simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one ih (ha x) J
  exact key d.support (fun x => a x ^ d x) (fun x => hpow x (d x)) e

end

end Desingularization.LogResolution.FiberSystems.TranslationComposition
