import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesProperties

universe u

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

open Filter Topology

namespace SubstSeries

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω]

theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (u v : ι → Ω) (δ : ℝ) (hδ : 0 ≤ δ)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) (huv : ∀ i, ‖u i - v i‖ ≤ δ) :
    ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hδ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hQ : ‖∏ i ∈ s, v i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hv i)
    have e : u a * ∏ i ∈ s, u i - v a * ∏ i ∈ s, v i =
        u a * (∏ i ∈ s, u i - ∏ i ∈ s, v i) + (u a - v a) * ∏ i ∈ s, v i := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖u a‖ * ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ ≤ 1 * δ :=
            mul_le_mul (hu a) ih (norm_nonneg _) zero_le_one
        _ = δ := one_mul δ
    · rw [norm_mul]
      calc ‖u a - v a‖ * ‖∏ i ∈ s, v i‖ ≤ δ * 1 :=
            mul_le_mul (huv a) hQ (norm_nonneg _) hδ
        _ = δ := mul_one δ

theorem norm_pow_sub_pow_le (x w : Ω) (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hx : ‖x‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : ‖x - w‖ ≤ δ) : ‖x ^ n - w ^ n‖ ≤ δ := by
  have := norm_prod_sub_prod_le (Finset.range n) (fun _ => x) (fun _ => w) δ hδ (fun _ => hx) (fun _ => hw)
    (fun _ => h)
  simpa [Finset.prod_const, Finset.card_range] using this

theorem norm_prod_pow_le_one {ι : Type*} [Fintype ι] (z : ι → Ω) (hz : ∀ i, ‖z i‖ ≤ 1) (m : ι →₀ ℕ) :
    ‖∏ i, z i ^ m i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
    (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz i))

theorem norm_prod_pow_le_norm_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → Ω) (hz : ∀ i, ‖z i‖ ≤ 1)
    (m : ι →₀ ℕ) (j : ι) : ‖∏ i, z i ^ m i‖ ≤ ‖z j‖ ^ m j := by
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), norm_pow]
  refine mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) ?_
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
    (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz i))

theorem norm_prod_pow_sub_prod_pow_le {a : ℕ} (z z' : Fin a → Ω) (m : Fin a →₀ ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hz' : ∀ i, ‖z' i‖ ≤ 1) (h : ∀ i, ‖z' i - z i‖ ≤ δ) :
    ‖∏ i, z' i ^ m i - ∏ i, z i ^ m i‖ ≤ δ :=
  norm_prod_sub_prod_le _ _ _ δ hδ
    (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz' i))
    (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz i))
    (fun i => norm_pow_sub_pow_le _ _ _ δ hδ (hz' i) (hz i) (h i))

theorem tendsto_prod_pow_cofinite_zero {k : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1) :
    Tendsto (fun n : Fin k →₀ ℕ => ∏ i, y i ^ n i) cofinite (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hN : ∀ i, ∃ N : ℕ, ‖y i‖ ^ N < ε := fun i => exists_pow_lt_of_lt_one hε (hy i)
  choose N hN using hN
  rw [Filter.eventually_cofinite]
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm N)).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hn
  simp only [Set.mem_Iic]
  rw [Finsupp.le_def]
  intro i
  by_contra hlt0
  have hlt : N i < n i := by simpa using (not_le.1 hlt0)
  have h1 := norm_prod_pow_le_norm_pow y (fun j => (hy j).le) n i
  have h2 : ‖y i‖ ^ n i ≤ ‖y i‖ ^ N i := pow_le_pow_of_le_one (norm_nonneg _) (hy i).le hlt.le
  linarith [hN i]

variable [CompleteSpace Ω]

theorem summable_mul_prod_pow_of_bounded {k : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1) (c : (Fin k →₀ ℕ) → Ω) (C : ℝ)
    (hc : ∀ n, ‖c n‖ ≤ C) : Summable fun n => c n * ∏ i, y i ^ n i := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  have ht := ((tendsto_prod_pow_cofinite_zero y hy).norm).const_mul C
  rw [norm_zero, mul_zero] at ht
  refine squeeze_zero_norm (fun n => ?_) ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)

theorem norm_tsum_le_of_norm_le {ι : Type*} (f : ι → Ω) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) : ‖∑' i, f i‖ ≤ C :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC h

variable {F₁ : Subfield Ω}

theorem norm_coe_le_one (hF : IsCoefficientField F₁) (x : F₁) : ‖(x : Ω)‖ ≤ 1 := by
  by_cases h : (x : Ω) = 0
  · rw [h, norm_zero]; exact zero_le_one
  · exact (hF.1 _ x.2 h).le

theorem coeff_substPoint {k a : ℕ} (y : Fin k → Ω) (G : MvPowerSeries (Fin k ⊕ Fin a) F₁) (m : Fin a →₀ ℕ) :
    MvPowerSeries.coeff m (substPoint F₁ y G) = ∑' n : Fin k →₀ ℕ,
      ((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G : F₁) : Ω) * ∏ i, y i ^ n i :=
  rfl

theorem coeff_mapCoeffField {a : ℕ} (H : MvPowerSeries (Fin a) F₁) (m : Fin a →₀ ℕ) :
    MvPowerSeries.coeff m (mapCoeffField F₁ H) = ((MvPowerSeries.coeff m H : F₁) : Ω) := by
  simp [mapCoeffField, MvPowerSeries.coeff_map]

theorem norm_coeff_substPoint_le_one (hF : IsCoefficientField F₁) {k a : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (G : MvPowerSeries (Fin k ⊕ Fin a) F₁) (m : Fin a →₀ ℕ) :
    ‖MvPowerSeries.coeff m (substPoint F₁ y G)‖ ≤ 1 := by
  rw [coeff_substPoint]
  refine norm_tsum_le_of_norm_le _ 1 zero_le_one (fun n => ?_)
  rw [norm_mul]
  exact mul_le_one₀ (norm_coe_le_one hF _) (norm_nonneg _) (norm_prod_pow_le_one y (fun i => (hy i).le) n)

theorem exists_norm_coeff_le_of_memSubstSeries (hF : IsCoefficientField F₁) {a : ℕ} (f : MvPowerSeries (Fin a) Ω) (hf : MemSubstSeries F₁ f) :
    ∃ C : ℝ, ∀ m, ‖MvPowerSeries.coeff m f‖ ≤ C := by
  obtain ⟨c, g, ⟨k, y, G, hy, rfl⟩, rfl⟩ := hf
  refine ⟨‖c‖, fun m => ?_⟩
  rw [map_smul, smul_eq_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_coeff_substPoint_le_one hF y hy G m)

theorem summable_mul_prod_pow_mul_of_bounded {a : ℕ} (z : Fin a → Ω) (hz : ∀ i, ‖z i‖ < 1) (F G : (Fin a →₀ ℕ) → Ω) (C D : ℝ)
    (hF : ∀ n, ‖F n‖ ≤ C) (hG : ∀ n, ‖G n‖ ≤ D) :
    Summable fun x : (Fin a →₀ ℕ) × (Fin a →₀ ℕ) =>
      (F x.1 * ∏ i, z i ^ x.1 i) * (G x.2 * ∏ i, z i ^ x.2 i) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  have hp1 : ∀ n : Fin a →₀ ℕ, ‖∏ i, z i ^ n i‖ ≤ 1 := fun n => norm_prod_pow_le_one z (fun i => (hz i).le) n
  have ht : Tendsto (fun n : Fin a →₀ ℕ => ‖∏ i, z i ^ n i‖) cofinite (𝓝 0) := by
    simpa using (tendsto_prod_pow_cofinite_zero z hz).norm
  have hh : Tendsto (fun x : (Fin a →₀ ℕ) × (Fin a →₀ ℕ) => ‖∏ i, z i ^ x.1 i‖ * ‖∏ i, z i ^ x.2 i‖)
      cofinite (𝓝 0) := by
    rw [← Filter.coprod_cofinite]
    apply Filter.Tendsto.sup
    · refine squeeze_zero (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (fun x => mul_le_of_le_one_right (norm_nonneg _) (hp1 _)) ?_
      exact ht.comp tendsto_comap
    · refine squeeze_zero (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (fun x => mul_le_of_le_one_left (norm_nonneg _) (hp1 _)) ?_
      exact ht.comp tendsto_comap
  have hh' := hh.const_mul (C * D)
  rw [mul_zero] at hh'
  refine squeeze_zero_norm (fun x => ?_) hh'
  rw [norm_mul, norm_mul, norm_mul]
  calc ‖F x.1‖ * ‖∏ i, z i ^ x.1 i‖ * (‖G x.2‖ * ‖∏ i, z i ^ x.2 i‖)
      = (‖F x.1‖ * ‖G x.2‖) * (‖∏ i, z i ^ x.1 i‖ * ‖∏ i, z i ^ x.2 i‖) := by ring
    _ ≤ (C * D) * (‖∏ i, z i ^ x.1 i‖ * ‖∏ i, z i ^ x.2 i‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hF _) (hG _) (norm_nonneg _) ((norm_nonneg _).trans (hF x.1)))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end SubstSeries

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {F₁ : Subfield Ω}

theorem evalSummableRingHom (hF : IsCoefficientField F₁) : EvalSummableRingHom F₁ := by
  classical
  intro a z hz
  have hz' : ∀ i, ‖z i‖ < 1 := hz
  have hsum : ∀ f, MemSubstSeries F₁ f → Summable fun m : Fin a →₀ ℕ => MvPowerSeries.coeff m f * ∏ i, z i ^ m i := by
    intro f hf
    obtain ⟨C, hC⟩ := exists_norm_coeff_le_of_memSubstSeries hF f hf
    exact summable_mul_prod_pow_of_bounded z hz' _ C hC
  refine ⟨hsum, ?_, fun f g hf hg => ⟨?_, ?_⟩, fun c => ?_, fun i => ?_⟩
  · unfold eval
    rw [tsum_eq_single 0]
    · simp
    · intro m hm; simp [MvPowerSeries.coeff_one, hm]
  · unfold eval
    simp only [map_add, add_mul]
    exact (hsum f hf).tsum_add (hsum g hg)
  · unfold eval
    obtain ⟨C, hC⟩ := exists_norm_coeff_le_of_memSubstSeries hF f hf
    obtain ⟨D, hD⟩ := exists_norm_coeff_le_of_memSubstSeries hF g hg
    rw [(hsum f hf).tsum_mul_tsum_eq_tsum_sum_antidiagonal (hsum g hg)
      (summable_mul_prod_pow_mul_of_bounded z hz' _ _ C D hC hD)]
    refine tsum_congr fun m => ?_
    rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp]
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    ring
  · unfold eval
    rw [tsum_eq_single 0]
    · simp [MvPowerSeries.coeff_C]
    · intro m hm; simp [MvPowerSeries.coeff_C, hm]
  · unfold eval
    rw [tsum_eq_single (Finsupp.single i 1)]
    · rw [MvPowerSeries.coeff_X, if_pos rfl, one_mul, Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    · intro m hm; rw [MvPowerSeries.coeff_X, if_neg hm, zero_mul]

theorem evalLipschitzBoundNonneg (hF : IsCoefficientField F₁) : EvalLipschitzBoundNonneg F₁ := by
  intro a f hf z hz
  obtain ⟨k, y, G, hy, rfl⟩ := hf
  have hc := fun m => norm_coeff_substPoint_le_one hF y hy G (a := a) m
  have hzl : ∀ i, ‖z i‖ < 1 := hz
  have hz1 : ∀ i, ‖z i‖ ≤ 1 := fun i => (hzl i).le
  refine ⟨?_, ?_⟩
  · unfold eval
    refine norm_tsum_le_of_norm_le _ 1 zero_le_one (fun m => ?_)
    rw [norm_mul]; exact mul_le_one₀ (hc m) (norm_nonneg _) (norm_prod_pow_le_one z hz1 m)
  · intro z' hz' δ hδ hzz
    have hzl' : ∀ i, ‖z' i‖ < 1 := hz'
    unfold eval
    rw [← (summable_mul_prod_pow_of_bounded z' hzl' _ 1 hc).tsum_sub (summable_mul_prod_pow_of_bounded z hzl _ 1 hc)]
    refine norm_tsum_le_of_norm_le _ δ hδ (fun m => ?_)
    rw [← mul_sub, norm_mul]
    calc _ ≤ 1 * δ := mul_le_mul (hc m) (norm_prod_pow_sub_prod_pow_le z z' m δ hδ hz1 (fun i => (hzl' i).le) hzz)
            (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ

namespace SubstSeries

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {F₁ : Subfield Ω}

theorem exists_norm_le_of_norm_lt_one {k : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i, ‖y i‖ ≤ ρ := by
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · exact ⟨0, le_rfl, zero_lt_one, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i => ‖y i‖)
    exact ⟨‖y i₀‖, norm_nonneg _, hy i₀, hi₀⟩

theorem norm_coeff_substPoint_sub_coeff_le (hF : IsCoefficientField F₁) {k a : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ : ∀ i, ‖y i‖ ≤ ρ) (G : MvPowerSeries (Fin k ⊕ Fin a) F₁) (m : Fin a →₀ ℕ) :
    ‖MvPowerSeries.coeff m (substPoint F₁ y G) -
      ((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, m)) G : F₁) : Ω)‖ ≤ ρ := by
  classical
  have hs := summable_mul_prod_pow_of_bounded y hy
    (fun n => ((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G : F₁) : Ω)) 1
    (fun n => norm_coe_le_one hF _)
  rw [coeff_substPoint, hs.tsum_eq_add_tsum_ite 0]
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, add_sub_cancel_left]
  refine norm_tsum_le_of_norm_le _ ρ hρ0 (fun n => ?_)
  split_ifs with hn
  · simpa using hρ0
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra h
      exact hn (Finsupp.ext fun i => by simpa using (not_exists.1 h i))
    rw [norm_mul]
    calc _ ≤ 1 * ‖y i‖ ^ n i :=
          mul_le_mul (norm_coe_le_one hF _) (norm_prod_pow_le_norm_pow y (fun j => (hy j).le) n i) (norm_nonneg _)
            zero_le_one
      _ ≤ ρ := by rw [one_mul]; exact (pow_le_of_le_one (norm_nonneg _) (hy i).le hi).trans (hρ i)

theorem infinite_of_isCoefficientField [IsAlgClosed Ω] (hF : IsCoefficientField F₁) : Infinite F₁ := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let _ := Fintype.ofFinite F₁
  have hq2 : 1 < Fintype.card F₁ := Fintype.one_lt_card
  set q := Fintype.card F₁ with hq
  let p : Polynomial Ω := Polynomial.X ^ q - (Polynomial.X + 1)
  have hdeg : p.degree ≠ 0 := by
    have h1 : (Polynomial.X + 1 : Polynomial Ω).degree < (Polynomial.X ^ q : Polynomial Ω).degree := by
      rw [Polynomial.degree_X_pow, ← Polynomial.C_1, Polynomial.degree_X_add_C]; exact_mod_cast hq2
    rw [Polynomial.degree_sub_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]
    exact_mod_cast (by omega : q ≠ 0)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p hdeg
  have hα' : α ^ q - (α + 1) = 0 := by simpa [p] using hα
  have hα1 : ‖α‖ ≤ 1 := by
    by_contra h
    have h' : 1 < ‖α‖ := not_le.1 h
    have e : α ^ q = (α ^ q - (α + 1)) + (α + 1) := by ring
    have h2 : ‖α ^ q‖ ≤ ‖α‖ := by
      rw [e, hα', zero_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
      rw [norm_one]; exact h'.le
    rw [norm_pow] at h2
    have h3 : ‖α‖ ^ 1 < ‖α‖ ^ q := pow_lt_pow_right₀ h' hq2
    rw [pow_one] at h3; linarith
  obtain ⟨c, hcF, hc⟩ := hF.2 α hα1
  have hcq : c ^ q = c := by
    have h4 := congrArg (fun x : F₁ => (x : Ω)) (FiniteField.pow_card (⟨c, hcF⟩ : F₁))
    simpa using h4
  have hcn : ‖c‖ ≤ 1 := norm_coe_le_one hF ⟨c, hcF⟩
  have hpow : ‖α ^ q - c ^ q‖ ≤ ‖α - c‖ := norm_pow_sub_pow_le α c q _ (norm_nonneg _) hα1 hcn le_rfl
  have e1 : (1 : Ω) = (α ^ q - c ^ q) + (-(α - c)) + (-(α ^ q - (α + 1))) := by rw [hcq]; ring
  have h5 : ‖(1 : Ω)‖ < 1 := by
    rw [e1, hα', neg_zero, add_zero]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hpow.trans_lt hc) ?_)
    rw [norm_neg]; exact hc
  rw [norm_one] at h5; exact lt_irrefl _ h5

end SubstSeries

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {F₁ : Subfield Ω}

theorem nonzeroReductionSupNormOne (hF : IsCoefficientField F₁) : NonzeroReductionSupNormOne F₁ := by
  classical
  intro a f H hf hred hH ε hε
  obtain ⟨k, y, G, hy, rfl⟩ := hf
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_norm_le_of_norm_lt_one y hy
  have hgap : ∀ m, ‖MvPowerSeries.coeff m (substPoint F₁ y G) - ((MvPowerSeries.coeff m H : F₁) : Ω)‖ ≤ ρ := by
    intro m
    have h1 := norm_coeff_substPoint_sub_coeff_le hF y hy ρ hρ0 hρ G m
    have h2 := hred m
    rw [coeff_mapCoeffField] at h2
    set g0 : F₁ := MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, m)) G
    set cm := MvPowerSeries.coeff m (substPoint F₁ y G)
    have heq : g0 = MvPowerSeries.coeff m H := by
      by_contra hne
      have hn : ((g0 - MvPowerSeries.coeff m H : F₁) : Ω) ≠ 0 := by
        intro h0; apply hne; exact sub_eq_zero.1 (Subtype.ext h0)
      have h3 := hF.1 _ (g0 - MvPowerSeries.coeff m H).2 hn
      have e : ((g0 - MvPowerSeries.coeff m H : F₁) : Ω) = -(cm - g0) + (cm - MvPowerSeries.coeff m H) := by
        push_cast; ring
      have h4 : ‖((g0 - MvPowerSeries.coeff m H : F₁) : Ω)‖ < 1 := by
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h2)
        rw [norm_neg]; exact h1.trans_lt hρ1
      linarith
    rw [← heq]; exact h1
  have hex : ∃ j : ℕ, ∃ m : Fin a →₀ ℕ, ∑ i, m i = j ∧ MvPowerSeries.coeff m H ≠ 0 := by
    by_contra h
    apply hH; ext m
    by_contra hm
    exact h ⟨_, m, rfl, by simpa using hm⟩
  obtain ⟨m₀, hm₀d, hm₀⟩ := Nat.find_spec hex
  have hmin : ∀ m : Fin a →₀ ℕ, ∑ i, m i < Nat.find hex → MvPowerSeries.coeff m H = 0 := by
    intro m hm; by_contra hne; exact Nat.find_min hex hm ⟨m, rfl, hne⟩
  set d := Nat.find hex with hd
  let S : Finset (Fin a →₀ ℕ) := Finset.univ.finsuppAntidiag d
  have hS : ∀ m, m ∈ S ↔ ∑ i, m i = d := by intro m; simp [S, Finset.mem_finsuppAntidiag]
  have := infinite_of_isCoefficientField hF
  let P : MvPolynomial (Fin a) F₁ := ∑ m ∈ S, MvPolynomial.monomial m (MvPowerSeries.coeff m H)
  have hPev : ∀ c : Fin a → F₁,
      MvPolynomial.eval c P = ∑ m ∈ S, MvPowerSeries.coeff m H * ∏ i, c i ^ m i := by
    intro c; simp only [P, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod_fintype]; intro i; exact pow_zero _
  have hP0 : P ≠ 0 := by
    intro h
    have h6 := congrArg (MvPolynomial.coeff m₀) h
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero_apply,
      Finset.sum_ite_eq'] at h6
    rw [if_pos ((hS m₀).2 hm₀d)] at h6
    exact hm₀ h6
  obtain ⟨c, hc⟩ : ∃ c : Fin a → F₁, MvPolynomial.eval c P ≠ 0 := by
    by_contra h
    exact hP0 (MvPolynomial.funext fun x => by
      rw [map_zero]; by_contra hx; exact h ⟨x, hx⟩)
  have hQ1 : ‖((MvPolynomial.eval c P : F₁) : Ω)‖ = 1 :=
    hF.1 _ (MvPolynomial.eval c P).2 (fun h0 => hc (Subtype.ext h0))
  obtain ⟨π, hπ0, hπ1⟩ := NormedField.exists_norm_lt_one Ω
  set θ := max ρ (1 - ε) with hθ
  have hθ1 : θ < 1 := max_lt hρ1 (by linarith)
  have hθ0 : 0 ≤ θ := le_max_of_le_left hρ0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hπ0 hθ1
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, pow_zero] at hN; linarith
    · exact h
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq π (Nat.mul_pos (Nat.succ_pos d) hNpos)
  have hsM : ‖t‖ ^ ((d + 1) * N) = ‖π‖ := by rw [← norm_pow, ht]
  have hs0 : 0 < ‖t‖ := by
    rcases (norm_nonneg t).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow (Nat.mul_pos (Nat.succ_pos d) hNpos).ne'] at hsM; linarith
  have hs1 : ‖t‖ < 1 := by
    by_contra h
    have := one_le_pow₀ (n := (d + 1) * N) (not_lt.1 h)
    linarith
  have hu : θ < ‖t‖ ^ (d + 1) := by
    by_contra h
    have h7 := pow_le_pow_left₀ (pow_nonneg hs0.le _) (not_lt.1 h) N
    rw [← pow_mul, hsM] at h7; linarith
  have hsd : ‖t‖ ^ (d + 1) ≤ ‖t‖ ^ d := pow_le_pow_of_le_one hs0.le hs1.le (Nat.le_succ d)
  have hsd' : ‖t‖ ^ (d + 1) < ‖t‖ ^ d := pow_lt_pow_right_of_lt_one₀ hs0 hs1 (Nat.lt_succ_self d)
  let z : Fin a → Ω := fun i => t * (c i : Ω)
  have hcle : ∀ i, ‖(c i : Ω)‖ ≤ 1 := fun i => norm_coe_le_one hF (c i)
  have hzl : ∀ i, ‖z i‖ < 1 := fun i => by
    simp only [z, norm_mul]
    exact (mul_le_of_le_one_right hs0.le (hcle i)).trans_lt hs1
  have hz : z ∈ OpenUnitPolydisc a := hzl
  have hzm : ∀ m : Fin a →₀ ℕ, ∏ i, z i ^ m i = t ^ (∑ i, m i) * ∏ i, (c i : Ω) ^ m i := by
    intro m; simp only [z, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hz1 : ∀ m : Fin a →₀ ℕ, ‖∏ i, z i ^ m i‖ ≤ 1 := fun m => norm_prod_pow_le_one z (fun i => (hzl i).le) m
  have hzs : ∀ m : Fin a →₀ ℕ, ‖∏ i, z i ^ m i‖ ≤ ‖t‖ ^ (∑ i, m i) := by
    intro m; rw [hzm, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg hs0.le _) (norm_prod_pow_le_one _ hcle m)
  have hfc : ∀ m, ‖MvPowerSeries.coeff m (substPoint F₁ y G)‖ ≤ 1 := fun m => norm_coeff_substPoint_le_one hF y hy G m
  refine ⟨z, hz, ?_⟩
  let main : (Fin a →₀ ℕ) → Ω := fun m =>
    if m ∈ S then ((MvPowerSeries.coeff m H : F₁) : Ω) * ∏ i, z i ^ m i else 0
  have hmain : ∑' m, main m = t ^ d * ((MvPolynomial.eval c P : F₁) : Ω) := by
    rw [tsum_eq_sum (s := S) (fun m hm => if_neg hm), hPev]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [main, if_pos hm]
    rw [hzm, (hS m).1 hm]; ring
  have hsf := summable_mul_prod_pow_of_bounded z hzl _ 1 hfc
  have hsmain : Summable main := summable_of_ne_finset_zero (s := S) (fun m hm => if_neg hm)
  have hdiff : ‖eval (substPoint F₁ y G) z - t ^ d * ((MvPolynomial.eval c P : F₁) : Ω)‖ ≤
      max ρ (‖t‖ ^ (d + 1)) := by
    unfold eval
    rw [← hmain, ← hsf.tsum_sub hsmain]
    refine norm_tsum_le_of_norm_le _ _ (le_max_of_le_left hρ0) (fun m => ?_)
    by_cases hm : m ∈ S
    · simp only [main, if_pos hm]
      rw [← sub_mul, norm_mul]
      exact le_max_of_le_left ((mul_le_of_le_one_right (norm_nonneg _) (hz1 m)).trans (hgap m))
    · simp only [main, if_neg hm, sub_zero]
      rw [norm_mul]
      rcases lt_or_gt_of_ne (mt (hS m).2 hm) with hlt | hgt
      · have h8 := hgap m
        rw [hmin m hlt, ZeroMemClass.coe_zero, sub_zero] at h8
        exact le_max_of_le_left ((mul_le_of_le_one_right (norm_nonneg _) (hz1 m)).trans h8)
      · refine le_max_of_le_right ?_
        calc _ ≤ 1 * ‖t‖ ^ (∑ i, m i) := mul_le_mul (hfc m) (hzs m) (norm_nonneg _) zero_le_one
          _ ≤ ‖t‖ ^ (d + 1) := by
            rw [one_mul]; exact pow_le_pow_of_le_one hs0.le hs1.le hgt
  have hB : max ρ (‖t‖ ^ (d + 1)) < ‖t‖ ^ d :=
    max_lt ((le_max_left ρ (1 - ε)).trans_lt (hu.trans_le hsd)) hsd'
  have hnorm : ‖t ^ d * ((MvPolynomial.eval c P : F₁) : Ω)‖ = ‖t‖ ^ d := by
    rw [norm_mul, norm_pow, hQ1, mul_one]
  have hge : ‖t‖ ^ d ≤ ‖eval (substPoint F₁ y G) z‖ := by
    by_contra h
    have h9 : t ^ d * ((MvPolynomial.eval c P : F₁) : Ω) =
        eval (substPoint F₁ y G) z + -(eval (substPoint F₁ y G) z - t ^ d * ((MvPolynomial.eval c P : F₁) : Ω)) := by
      ring
    have h10 := IsUltrametricDist.norm_add_le_max (eval (substPoint F₁ y G) z)
      (-(eval (substPoint F₁ y G) z - t ^ d * ((MvPolynomial.eval c P : F₁) : Ω)))
    rw [← h9, norm_neg, hnorm] at h10
    exact absurd (h10.trans_lt (max_lt (not_le.1 h) (hdiff.trans_lt hB))) (lt_irrefl _)
  have : 1 - ε ≤ θ := le_max_right _ _
  linarith

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
