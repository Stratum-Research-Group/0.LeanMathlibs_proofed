import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesProperties
universe u

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

open Filter Topology Polynomial

namespace SubstSeries.MonicEquations

section

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {F₁ : Subfield Ω}

private theorem embedFirstVars_eq_rename {d a : ℕ} (h : d ≤ a) (c : MvPowerSeries (Fin d) Ω) :
    embedFirstVars h c = MvPowerSeries.rename (Fin.castLEEmb h) c := by
  rw [MvPowerSeries.rename_eq_subst]
  simp only [embedFirstVars, MvPowerSeries.coe_substAlgHom]
  rfl

private theorem embDomain_comapDomain_of_support_subset {σ τ : Type*} (E : σ ↪ τ) (x : τ →₀ ℕ)
    (hs : (x.support : Set τ) ⊆ Set.range E) :
    Finsupp.embDomain E (Finsupp.comapDomain E x E.injective.injOn) = x := by
  ext j
  by_cases hj : j ∈ Set.range E
  · obtain ⟨i, rfl⟩ := hj
    rw [Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ hj]
    by_contra hne
    exact hj (hs (by simpa using Ne.symm hne))

private theorem coeff_rename {σ τ R : Type*} [CommRing R] (E : σ ↪ τ) (p : MvPowerSeries σ R)
    (x : τ →₀ ℕ) [Decidable ((x.support : Set τ) ⊆ Set.range E)] :
    MvPowerSeries.coeff x (MvPowerSeries.rename E p) =
      if hs : (x.support : Set τ) ⊆ Set.range E then
        MvPowerSeries.coeff (Finsupp.comapDomain E x E.injective.injOn) p else 0 := by
  split_ifs with hs
  · have := MvPowerSeries.coeff_embDomain_rename E p (Finsupp.comapDomain E x E.injective.injOn)
    rwa [embDomain_comapDomain_of_support_subset E x hs] at this
  · apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨v, rfl⟩
    apply hs
    rw [← Finsupp.embDomain_eq_mapDomain, Finsupp.support_embDomain]
    intro j hj
    simp only [Finset.coe_map, Set.mem_image] at hj
    obtain ⟨i, _, rfl⟩ := hj
    exact ⟨i, rfl⟩

private theorem coeff_substPoint {k a : ℕ} (y : Fin k → Ω) (G : MvPowerSeries (Fin k ⊕ Fin a) F₁)
    (m : Fin a →₀ ℕ) :
    MvPowerSeries.coeff m (substPoint F₁ y G) = ∑' n : Fin k →₀ ℕ,
      ((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G : F₁) : Ω) * ∏ i, y i ^ n i :=
  rfl

theorem memSubstSeries_embedFirstVars {d a : ℕ} (h : d ≤ a) (c : MvPowerSeries (Fin d) Ω) (hc : MemSubstSeries F₁ c) :
    MemSubstSeries F₁ (embedFirstVars h c) := by
  classical
  obtain ⟨l, g, ⟨k, y, G, hy, rfl⟩, rfl⟩ := hc
  let e : Fin d ↪ Fin a := Fin.castLEEmb h
  let E : Fin k ⊕ Fin d ↪ Fin k ⊕ Fin a := Function.Embedding.sumMap (Function.Embedding.refl _) e
  refine ⟨l, substPoint F₁ y (MvPowerSeries.rename E G), ⟨k, y, _, hy, rfl⟩, ?_⟩
  rw [map_smul]
  congr 1
  ext m
  have hE : ∀ x, E x = Sum.map id e x := fun x => rfl
  have hsupp : ∀ n : Fin k →₀ ℕ, (↑(Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)).support : Set (Fin k ⊕ Fin a)) ⊆
      Set.range E ↔ (↑m.support : Set (Fin a)) ⊆ Set.range e := by
    intro n
    constructor
    · intro H j hj
      have : (Sum.inr j : Fin k ⊕ Fin a) ∈ (↑(Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)).support : Set (Fin k ⊕ Fin a)) := by
        simpa [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr] using hj
      obtain ⟨p, hp⟩ := H this
      rcases p with i | i
      · simp [hE] at hp
      · exact ⟨i, by simpa [hE] using hp⟩
    · intro H x hx
      rcases x with i | j
      · exact ⟨Sum.inl i, by simp [hE]⟩
      · have : j ∈ (↑m.support : Set (Fin a)) := by simpa [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr] using hx
        obtain ⟨i, hi⟩ := H this
        exact ⟨Sum.inr i, by simp [hE, hi]⟩
  have hcomap : ∀ (n : Fin k →₀ ℕ) (hm : (↑m.support : Set (Fin a)) ⊆ Set.range e),
      Finsupp.comapDomain E (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) E.injective.injOn =
        Finsupp.sumFinsuppEquivProdFinsupp.symm (n, Finsupp.comapDomain e m e.injective.injOn) := by
    intro n hm
    ext x
    rcases x with i | i
    · simp [Finsupp.comapDomain_apply, hE]
    · simp [Finsupp.comapDomain_apply, hE]
  rw [embedFirstVars_eq_rename, coeff_rename, coeff_substPoint]
  split_ifs with hs
  · rw [coeff_substPoint]
    congr 1
    funext n
    rw [coeff_rename, dif_pos ((hsupp n).2 hs), hcomap n hs]
  · symm
    refine (tsum_congr fun n => ?_).trans tsum_zero
    rw [coeff_rename, dif_neg (fun H => hs ((hsupp n).1 H))]
    simp

theorem eval_embedFirstVars {d a : ℕ} (h : d ≤ a) (c : MvPowerSeries (Fin d) Ω) (w : Fin a → Ω) :
    eval (embedFirstVars h c) w = eval c (fun i => w (Fin.castLE h i)) := by
  classical
  unfold eval
  rw [← (Finsupp.embDomain_injective (Fin.castLEEmb h)).tsum_eq]
  · congr 1
    funext m
    rw [embedFirstVars_eq_rename, MvPowerSeries.coeff_embDomain_rename]
    congr 1
    rw [← Finsupp.prod_fintype _ _ (fun i => pow_zero _), ← Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Finsupp.prod_embDomain]
    rfl
  · intro m hm
    by_contra hr
    apply hm
    simp only
    rw [embedFirstVars_eq_rename, MvPowerSeries.coeff_rename_eq_zero, zero_mul]
    rintro ⟨v, rfl⟩
    exact hr ⟨v, (Finsupp.embDomain_eq_mapDomain _ _)⟩

private theorem norm_prod_pow_le_one {ι : Type*} [Fintype ι] (z : ι → Ω) (hz : ∀ i, ‖z i‖ ≤ 1) (m : ι →₀ ℕ) :
    ‖∏ i, z i ^ m i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
    (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz i))

private theorem norm_prod_pow_le_norm_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → Ω) (hz : ∀ i, ‖z i‖ ≤ 1)
    (m : ι →₀ ℕ) (j : ι) : ‖∏ i, z i ^ m i‖ ≤ ‖z j‖ ^ m j := by
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), norm_pow]
  refine mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) ?_
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
    (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz i))

private theorem tendsto_prod_pow_cofinite_zero {k : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1) :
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

private theorem summable_mul_prod_pow_of_norm_le {k : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1) (c : (Fin k →₀ ℕ) → Ω) (C : ℝ)
    (hc : ∀ n, ‖c n‖ ≤ C) : Summable fun n => c n * ∏ i, y i ^ n i := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  have ht := ((tendsto_prod_pow_cofinite_zero y hy).norm).const_mul C
  rw [norm_zero, mul_zero] at ht
  refine squeeze_zero_norm (fun n => ?_) ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)

private theorem norm_tsum_le_of_forall_norm_le {ι : Type*} (f : ι → Ω) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) :
    ‖∑' i, f i‖ ≤ C :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC h

private theorem norm_coe_le_one_of_isCoefficientField (hF : IsCoefficientField F₁) (x : F₁) : ‖(x : Ω)‖ ≤ 1 := by
  by_cases h : (x : Ω) = 0
  · rw [h, norm_zero]; exact zero_le_one
  · exact (hF.1 _ x.2 h).le

private theorem norm_coeff_substPoint_le_one (hF : IsCoefficientField F₁) {k a : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (G : MvPowerSeries (Fin k ⊕ Fin a) F₁) (m : Fin a →₀ ℕ) :
    ‖MvPowerSeries.coeff m (substPoint F₁ y G)‖ ≤ 1 := by
  show ‖∑' n : Fin k →₀ ℕ, _‖ ≤ 1
  refine norm_tsum_le_of_forall_norm_le _ 1 zero_le_one (fun n => ?_)
  rw [norm_mul]
  exact mul_le_one₀ (norm_coe_le_one_of_isCoefficientField hF _) (norm_nonneg _) (norm_prod_pow_le_one y (fun i => (hy i).le) n)

private theorem exists_nonneg_lt_one_forall_norm_le {k : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i, ‖y i‖ ≤ ρ := by
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · exact ⟨0, le_rfl, zero_lt_one, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i => ‖y i‖)
    exact ⟨‖y i₀‖, norm_nonneg _, hy i₀, hi₀⟩

private theorem norm_coeff_substPoint_sub_coeff_le (hF : IsCoefficientField F₁) {k a : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ∀ i, ‖y i‖ ≤ ρ) (G : MvPowerSeries (Fin k ⊕ Fin a) F₁) (m : Fin a →₀ ℕ) :
    ‖MvPowerSeries.coeff m (substPoint F₁ y G) -
      ((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, m)) G : F₁) : Ω)‖ ≤ ρ := by
  classical
  have hs := summable_mul_prod_pow_of_norm_le y hy
    (fun n => ((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G : F₁) : Ω)) 1
    (fun n => norm_coe_le_one_of_isCoefficientField hF _)
  show ‖∑' n : Fin k →₀ ℕ, _ - _‖ ≤ ρ
  rw [hs.tsum_eq_add_tsum_ite 0]
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, add_sub_cancel_left]
  refine norm_tsum_le_of_forall_norm_le _ ρ hρ0 (fun n => ?_)
  split_ifs with hn
  · simpa using hρ0
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra h
      exact hn (Finsupp.ext fun i => by simpa using (not_exists.1 h i))
    rw [norm_mul]
    calc _ ≤ 1 * ‖y i‖ ^ n i :=
          mul_le_mul (norm_coe_le_one_of_isCoefficientField hF _) (norm_prod_pow_le_norm_pow y (fun j => (hy j).le) n i) (norm_nonneg _)
            zero_le_one
      _ ≤ ρ := by rw [one_mul]; exact (pow_le_of_le_one (norm_nonneg _) (hy i).le hi).trans (hρ i)

private theorem finsupp_fin_one_eq_single (m : Fin 1 →₀ ℕ) : m = Finsupp.single 0 (m 0) := by
  exact Finsupp.ext fun i => by fin_cases i; simp

theorem exists_norm_eval_le_or_eq_pow_of_memIntegralSubstSeries (hF : IsCoefficientField F₁) (f : MvPowerSeries (Fin 1) Ω) (hf : MemIntegralSubstSeries F₁ f) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ((∀ τ : Ω, ‖τ‖ < 1 → ‖eval f (fun _ => τ)‖ ≤ r) ∨
      ∃ κ : ℕ, ∀ τ : Ω, ‖τ‖ < 1 → r < ‖τ‖ ^ κ → ‖eval f (fun _ => τ)‖ = ‖τ‖ ^ κ) := by
  classical
  obtain ⟨k, y, G, hy, rfl⟩ := hf
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_nonneg_lt_one_forall_norm_le y hy
  set H : (Fin 1 →₀ ℕ) → F₁ := fun m =>
    MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, m)) G with hH
  have hc1 : ∀ m, ‖MvPowerSeries.coeff m (substPoint F₁ y G)‖ ≤ 1 := norm_coeff_substPoint_le_one hF y hy G
  have hcH : ∀ m, ‖MvPowerSeries.coeff m (substPoint F₁ y G) - (H m : Ω)‖ ≤ ρ :=
    norm_coeff_substPoint_sub_coeff_le hF y hy ρ hρ0 hρ G
  have hterm : ∀ (τ : Ω) (m : Fin 1 →₀ ℕ), ∏ i : Fin 1, (fun _ => τ) i ^ m i = τ ^ m 0 := by
    intro τ m; simp
  refine ⟨ρ, hρ0, hρ1, ?_⟩
  by_cases hz : ∀ m, H m = 0
  · left
    intro τ hτ
    refine norm_tsum_le_of_forall_norm_le _ ρ hρ0 (fun m => ?_)
    rw [norm_mul]
    have : ‖MvPowerSeries.coeff m (substPoint F₁ y G)‖ ≤ ρ := by simpa [hz m] using hcH m
    calc _ ≤ ρ * 1 := mul_le_mul this (norm_prod_pow_le_one _ (fun _ => hτ.le) m) (norm_nonneg _) hρ0
      _ = ρ := mul_one ρ
  · right
    push Not at hz
    have hex : ∃ n : ℕ, H (Finsupp.single 0 n) ≠ 0 := by
      obtain ⟨m, hm⟩ := hz
      exact ⟨m 0, by rwa [← finsupp_fin_one_eq_single m]⟩
    refine ⟨Nat.find hex, fun τ hτ hr => ?_⟩
    set κ := Nat.find hex with hκ
    set m0 : Fin 1 →₀ ℕ := Finsupp.single 0 κ with hm0
    have hmin : ∀ n < κ, H (Finsupp.single 0 n) = 0 := fun n hn => by
      simpa using Nat.find_min hex hn
    have hHm0 : H m0 ≠ 0 := Nat.find_spec hex
    have hnormH : ‖((H m0 : F₁) : Ω)‖ = 1 := hF.1 _ (H m0).2 (by simpa using hHm0)
    have hc0 : ‖MvPowerSeries.coeff m0 (substPoint F₁ y G)‖ = 1 := by
      have h := hcH m0
      have hlt : ‖MvPowerSeries.coeff m0 (substPoint F₁ y G) - (H m0 : Ω)‖ < ‖((H m0 : F₁) : Ω)‖ := by
        rw [hnormH]; exact lt_of_le_of_lt h hρ1
      have e : MvPowerSeries.coeff m0 (substPoint F₁ y G) =
          (H m0 : Ω) + (MvPowerSeries.coeff m0 (substPoint F₁ y G) - (H m0 : Ω)) := by ring
      rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hnormH]
    have hτpos : 0 < ‖τ‖ ^ κ := lt_of_le_of_lt hρ0 hr
    have hsum : Summable (fun m : Fin 1 →₀ ℕ =>
        MvPowerSeries.coeff m (substPoint F₁ y G) * ∏ i, (fun _ : Fin 1 => τ) i ^ m i) :=
      summable_mul_prod_pow_of_norm_le (fun _ => τ) (fun _ => hτ) _ 1 hc1
    show ‖∑' m : Fin 1 →₀ ℕ, MvPowerSeries.coeff m (substPoint F₁ y G) * ∏ i, (fun _ : Fin 1 => τ) i ^ m i‖ = _
    rw [hsum.tsum_eq_add_tsum_ite m0]
    set B := max ρ (‖τ‖ ^ (κ + 1)) with hBdef
    have hB : B < ‖τ‖ ^ κ := by
      refine max_lt hr ?_
      rw [pow_succ]; exact mul_lt_of_lt_one_right hτpos hτ
    have hLeadTermNorm : ‖MvPowerSeries.coeff m0 (substPoint F₁ y G) * ∏ i, (fun _ : Fin 1 => τ) i ^ m0 i‖ = ‖τ‖ ^ κ := by
      rw [hterm, norm_mul, norm_pow, hc0, one_mul]; simp [hm0]
    have hrest : ‖∑' m : Fin 1 →₀ ℕ, (if m = m0 then 0 else
        MvPowerSeries.coeff m (substPoint F₁ y G) * ∏ i, (fun _ : Fin 1 => τ) i ^ m i)‖ ≤ B := by
      refine norm_tsum_le_of_forall_norm_le _ B (le_max_of_le_left hρ0) (fun m => ?_)
      split_ifs with hm
      · rw [norm_zero]; exact le_max_of_le_left hρ0
      · rw [hterm, norm_mul, norm_pow]
        rcases lt_trichotomy (m 0) κ with h | h | h
        · have hHm : H m = 0 := by rw [finsupp_fin_one_eq_single m]; exact hmin _ h
          have : ‖MvPowerSeries.coeff m (substPoint F₁ y G)‖ ≤ ρ := by simpa [hHm] using hcH m
          calc _ ≤ ρ * 1 := mul_le_mul this (pow_le_one₀ (norm_nonneg _) hτ.le) (by positivity) hρ0
            _ = ρ := mul_one ρ
            _ ≤ B := le_max_left _ _
        · exact absurd (by rw [finsupp_fin_one_eq_single m, h]) hm
        · calc _ ≤ 1 * ‖τ‖ ^ (κ + 1) := mul_le_mul (hc1 m)
                (pow_le_pow_of_le_one (norm_nonneg _) hτ.le h) (by positivity) zero_le_one
            _ = ‖τ‖ ^ (κ + 1) := one_mul _
            _ ≤ B := le_max_right _ _
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hLeadTermNorm]; exact (lt_of_le_of_lt hrest hB).ne'),
      hLeadTermNorm, max_eq_left (hrest.trans hB.le)]

theorem exists_lt_norm_eq_max_of_sum_eq_zero (n : ℕ) (t : ℕ → Ω) (hs : ∑ j ∈ Finset.range (n + 1), t j = 0) (hn : t n ≠ 0) :
    ∃ i k, i < k ∧ k ≤ n ∧ ‖t i‖ = ‖t k‖ ∧ ∀ j ≤ n, ‖t j‖ ≤ ‖t i‖ := by
  classical
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1)) (fun j => ‖t j‖)
    ⟨n, Finset.self_mem_range_succ n⟩
  have hi0n : i0 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi0)
  have hmax' : ∀ j ≤ n, ‖t j‖ ≤ ‖t i0‖ := fun j hj =>
    hmax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hpos : 0 < ‖t i0‖ := lt_of_lt_of_le (norm_pos_iff.mpr hn) (hmax' n le_rfl)
  by_cases hex : ∃ k ≤ n, k ≠ i0 ∧ ‖t k‖ = ‖t i0‖
  · obtain ⟨k, hk, hne, heq⟩ := hex
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k, i0, h, hi0n, heq, fun j hj => heq ▸ hmax' j hj⟩
    · exact ⟨i0, k, h, hk, heq.symm, hmax'⟩
  · exfalso
    push Not at hex
    have hlt : ∀ j ∈ (Finset.range (n + 1)).erase i0, ‖t j‖ < ‖t i0‖ := by
      intro j hj
      have hj' := Finset.mem_erase.mp hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'.2)
      exact lt_of_le_of_ne (hmax' j hjn) (hex j hjn hj'.1)
    have hsum : ‖∑ j ∈ (Finset.range (n + 1)).erase i0, t j‖ < ‖t i0‖ := by
      rcases ((Finset.range (n + 1)).erase i0).eq_empty_or_nonempty with he | hne
      · rw [he, Finset.sum_empty, norm_zero]; exact hpos
      · obtain ⟨j, hj, hjle⟩ := Finset.exists_max_image _ (fun j => ‖t j‖) hne
        calc _ ≤ ‖t j‖ := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hjle
          _ < _ := hlt j hj
    rw [← Finset.add_sum_erase _ _ hi0] at hs
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hsum)
    rw [hs, norm_zero, max_eq_left hsum.le] at this
    exact hpos.ne this

private theorem norm_coeff_prod_X_sub_C_le_one_and_lt_one (s : Multiset Ω) (hs : ∀ ξ ∈ s, ‖ξ‖ < 1) :
    (∀ j, ‖((s.map fun a => X - C a).prod).coeff j‖ ≤ 1) ∧
      ∀ j < Multiset.card s, ‖((s.map fun a => X - C a).prod).coeff j‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨fun j => ?_, fun j hj => by simp at hj⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ih =>
    have ha : ‖a‖ < 1 := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h1, h2⟩ := ih (fun ξ hξ => hs ξ (Multiset.mem_cons_of_mem hξ))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    set P := (s.map fun a => X - C a).prod
    have hz : ‖((X - C a) * P).coeff 0‖ ≤ ‖a‖ := by
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_mul, norm_neg, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (h1 0)
    have hs' : ∀ j, ‖((X - C a) * P).coeff (j + 1)‖ ≤ max ‖P.coeff j‖ ‖a‖ := by
      intro j
      rw [coeff_X_sub_C_mul]
      have hsub : ∀ x y : Ω, ‖x - y‖ ≤ max ‖x‖ ‖y‖ := fun x y => by
        simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)
      refine (hsub _ _).trans (max_le_max le_rfl ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (h1 (j + 1))
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · cases j with
      | zero => exact hz.trans ha.le
      | succ j => exact (hs' j).trans (max_le (h1 j) ha.le)
    · cases j with
      | zero => exact lt_of_le_of_lt hz ha
      | succ j => exact lt_of_le_of_lt (hs' j) (max_lt (h2 j (by omega)) ha)

theorem norm_coeff_lt_one_of_norm_root_lt_one [IsAlgClosed Ω] (p : Polynomial Ω) (hp : p.Monic)
    (hr : ∀ ξ : Ω, p.eval ξ = 0 → ‖ξ‖ < 1) : ∀ j < p.natDegree, ‖p.coeff j‖ < 1 := by
  intro j hj
  have hcard : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hp' := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcard
  have hroots : ∀ ξ ∈ p.roots, ‖ξ‖ < 1 := fun ξ hξ => hr ξ ((mem_roots hp.ne_zero).mp hξ)
  have := (norm_coeff_prod_X_sub_C_le_one_and_lt_one p.roots hroots).2 j (hcard ▸ hj)
  rwa [hp'] at this

def MonicEquation (n : ℕ) (b : ℕ → MvPowerSeries (Fin 1) Ω) (x τ : Ω) : Prop :=
  x ^ n + ∑ j ∈ Finset.range n, eval (b j) (fun _ => τ) * x ^ j = 0

theorem exists_norm_pow_eq_norm_pow_of_monicEquation (hF : IsCoefficientField F₁) (hLip : EvalLipschitzBoundNonneg F₁) (n : ℕ) (hn : 0 < n) (b : ℕ → MvPowerSeries (Fin 1) Ω)
    (hb : ∀ j < n, MemIntegralSubstSeries F₁ (b j)) (hb1 : ∀ j < n, ∀ τ : Ω, ‖τ‖ < 1 → ‖eval (b j) (fun _ => τ)‖ < 1) :
    ∃ (K : ℕ) (r1 : ℝ), r1 < 1 ∧
      (∀ r0 : ℝ, r0 < 1 → ∃ ρ : ℝ, ρ < 1 ∧ ∀ x τ : Ω, ‖x‖ < 1 → ‖τ‖ ≤ r0 → MonicEquation n b x τ → ‖x‖ ^ n ≤ ρ) ∧
      ∀ x τ : Ω, ‖x‖ < 1 → ‖τ‖ < 1 → x ≠ 0 → r1 < ‖τ‖ → r1 < ‖x‖ → MonicEquation n b x τ →
        ∃ p m : ℕ, 0 < p ∧ p ≤ K ∧ 0 < m ∧ m ≤ n ∧ ‖x‖ ^ m = ‖τ‖ ^ p := by
  classical
  have hg : ∀ j, ∃ (r : ℝ) (κ : ℕ), 0 ≤ r ∧ r < 1 ∧ (j < n →
      ((∀ τ : Ω, ‖τ‖ < 1 → ‖eval (b j) (fun _ => τ)‖ ≤ r) ∨
        ∀ τ : Ω, ‖τ‖ < 1 → r < ‖τ‖ ^ κ → ‖eval (b j) (fun _ => τ)‖ = ‖τ‖ ^ κ)) := by
    intro j
    by_cases hj : j < n
    · obtain ⟨r, hr0, hr1, h⟩ := exists_norm_eval_le_or_eq_pow_of_memIntegralSubstSeries hF (b j) (hb j hj)
      rcases h with h | ⟨κ, h⟩
      · exact ⟨r, 0, hr0, hr1, fun _ => Or.inl h⟩
      · exact ⟨r, κ, hr0, hr1, fun _ => Or.inr h⟩
    · exact ⟨0, 0, le_rfl, zero_lt_one, fun h => absurd h hj⟩
  choose r κ hr0 hr1 hr using hg
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.2 hn.ne'
  obtain ⟨j0, hj0, hj0max⟩ := Finset.exists_max_image (Finset.range n) r hne
  set R := r j0 with hRdef
  have hR : ∀ j < n, r j ≤ R := fun j hj => hj0max j (Finset.mem_range.2 hj)
  set K := (Finset.range n).sup κ with hKdef
  have hK : ∀ j < n, κ j ≤ K := fun j hj => Finset.le_sup (f := κ) (Finset.mem_range.2 hj)
  set N := max K n with hNdef
  have hN : N ≠ 0 := (lt_of_lt_of_le hn (le_max_right K n)).ne'
  set r1 : ℝ := R ^ ((N : ℝ)⁻¹) with hr1def
  have hr1_0 : 0 ≤ r1 := Real.rpow_nonneg (hr0 j0) _
  have hr1_1 : r1 < 1 := Real.rpow_lt_one (hr0 j0) (hr1 j0) (by positivity)
  have hr1N : r1 ^ N = R := Real.rpow_inv_natCast_pow (hr0 j0) hN
  refine ⟨K, r1, hr1_1, ?_, ?_⟩
  · intro r0 hr0'
    obtain ⟨j1, hj1, hj1max⟩ :=
      Finset.exists_max_image (Finset.range n) (fun j => ‖eval (b j) (fun _ => (0 : Ω))‖) hne
    set B0 := ‖eval (b j1) (fun _ => (0 : Ω))‖ with hB0def
    have hB0 : B0 < 1 := hb1 j1 (Finset.mem_range.1 hj1) 0 (by simp)
    have hρ0 : 0 ≤ max B0 (max r0 0) := le_max_of_le_right (le_max_right _ _)
    refine ⟨max B0 (max r0 0), max_lt hB0 (max_lt hr0' zero_lt_one), fun x τ hx hτ hE => ?_⟩
    have hcoef : ∀ j < n, ‖eval (b j) (fun _ => τ)‖ ≤ max B0 (max r0 0) := by
      intro j hj
      have hz0 : (fun _ => (0 : Ω)) ∈ OpenUnitPolydisc 1 := fun _ => by simp
      have hzτ : (fun _ => τ) ∈ OpenUnitPolydisc 1 := fun _ => lt_of_le_of_lt hτ hr0'
      have hL := (hLip 1 (b j) (hb j hj) _ hz0).2 _ hzτ (max r0 0) (le_max_right _ _)
        (fun _ => by simp only [sub_zero]; exact hτ.trans (le_max_left _ _))
      have h0 : ‖eval (b j) (fun _ => (0 : Ω))‖ ≤ B0 := hj1max j (Finset.mem_range.2 hj)
      calc ‖eval (b j) (fun _ => τ)‖ = ‖eval (b j) (fun _ => (0 : Ω)) +
            (eval (b j) (fun _ => τ) - eval (b j) (fun _ => (0 : Ω)))‖ := by ring_nf
        _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ _ := max_le_max h0 hL
    have hxn : x ^ n = -∑ j ∈ Finset.range n, eval (b j) (fun _ => τ) * x ^ j :=
      eq_neg_of_add_eq_zero_left hE
    rw [← norm_pow, hxn, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ0 (fun j hj => ?_)
    rw [norm_mul, norm_pow]
    calc _ ≤ max B0 (max r0 0) * 1 := mul_le_mul (hcoef j (Finset.mem_range.1 hj))
          (pow_le_one₀ (norm_nonneg _) hx.le) (by positivity) hρ0
      _ = _ := mul_one _
  · intro x τ hx hτ hx0 hτr hxr hE
    set t : ℕ → Ω := fun j => (if j = n then 1 else eval (b j) (fun _ => τ)) * x ^ j with htdef
    have hts : ∑ j ∈ Finset.range (n + 1), t j = 0 := by
      rw [Finset.sum_range_succ]
      have e1 : ∑ j ∈ Finset.range n, t j = ∑ j ∈ Finset.range n, eval (b j) (fun _ => τ) * x ^ j :=
        Finset.sum_congr rfl (fun j hj => by simp [htdef, (Finset.mem_range.1 hj).ne])
      have htn' : t n = x ^ n := by simp [htdef]
      rw [e1, htn', add_comm]; exact hE
    have htn : t n ≠ 0 := by simp [htdef, hx0]
    obtain ⟨i, k, hik, hkn, heq, hmax⟩ := exists_lt_norm_eq_max_of_sum_eq_zero n t hts htn
    have hτpos : 0 < ‖τ‖ := lt_of_le_of_lt hr1_0 hτr
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hRlt : R < ‖x‖ ^ n := by
      calc R = r1 ^ N := hr1N.symm
        _ ≤ r1 ^ n := pow_le_pow_of_le_one hr1_0 hr1_1.le (le_max_right _ _)
        _ < ‖x‖ ^ n := pow_lt_pow_left₀ hxr hr1_0 hn.ne'
    have hMbig : ‖x‖ ^ n ≤ ‖t i‖ := by
      have := hmax n le_rfl
      simpa [htdef] using this
    have hform : ∀ j ≤ n, ‖t j‖ = ‖t i‖ → ‖t j‖ = ‖τ‖ ^ (if j = n then 0 else κ j) * ‖x‖ ^ j := by
      intro j hj hji
      by_cases hjn : j = n
      · subst hjn; simp [htdef]
      · have hjn' : j < n := lt_of_le_of_ne hj hjn
        have htj : ‖t j‖ = ‖eval (b j) (fun _ => τ)‖ * ‖x‖ ^ j := by
          simp only [htdef, if_neg hjn, norm_mul, norm_pow]
        rw [if_neg hjn, htj]
        rcases hr j hjn' with hs | hg
        · exfalso
          have : ‖t j‖ ≤ R := by
            rw [htj]
            calc _ ≤ r j * 1 := mul_le_mul (hs τ hτ) (pow_le_one₀ (norm_nonneg _) hx.le) (by positivity)
                  (hr0 j)
              _ ≤ R := by rw [mul_one]; exact hR j hjn'
          linarith
        · rw [hg τ hτ ?_]
          calc r j ≤ R := hR j hjn'
            _ = r1 ^ N := hr1N.symm
            _ < ‖τ‖ ^ N := pow_lt_pow_left₀ hτr hr1_0 hN
            _ ≤ ‖τ‖ ^ κ j := pow_le_pow_of_le_one (norm_nonneg _) hτ.le
                (le_trans (hK j hjn') (le_max_left _ _))
    have hin : i ≠ n := (lt_of_lt_of_le hik hkn).ne
    have hi := hform i (hik.le.trans hkn) rfl
    have hk := hform k hkn heq.symm
    rw [if_neg hin] at hi
    set e := if k = n then 0 else κ k with hedef
    have hiK : κ i ≤ K := hK i (lt_of_lt_of_le hik hkn)
    obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
    have hd : 0 < d := by omega
    have hEq : ‖τ‖ ^ κ i * ‖x‖ ^ i = ‖τ‖ ^ e * ‖x‖ ^ (i + d) := by rw [← hi, ← hk, heq]
    have hEq2 : ‖τ‖ ^ κ i = ‖τ‖ ^ e * ‖x‖ ^ d := by
      have hxi : 0 < ‖x‖ ^ i := pow_pos hxpos i
      rw [pow_add] at hEq
      have : ‖τ‖ ^ κ i * ‖x‖ ^ i = (‖τ‖ ^ e * ‖x‖ ^ d) * ‖x‖ ^ i := by rw [hEq]; ring
      exact mul_right_cancel₀ hxi.ne' this
    have hxd : ‖x‖ ^ d < 1 := pow_lt_one₀ (norm_nonneg _) hx hd.ne'
    rcases lt_or_ge e (κ i) with hlt | hge
    · obtain ⟨p, hp⟩ : ∃ p, κ i = e + p := ⟨κ i - e, by omega⟩
      refine ⟨p, d, by omega, by omega, hd, by omega, ?_⟩
      rw [hp, pow_add] at hEq2
      have hτe : 0 < ‖τ‖ ^ e := pow_pos hτpos e
      exact (mul_left_cancel₀ hτe.ne' hEq2).symm
    · exfalso
      obtain ⟨p, hp⟩ : ∃ p, e = κ i + p := ⟨e - κ i, by omega⟩
      rw [hp, pow_add, mul_assoc] at hEq2
      have hτi : 0 < ‖τ‖ ^ κ i := pow_pos hτpos _
      have h1 : 1 = ‖τ‖ ^ p * ‖x‖ ^ d := by
        have := hEq2; field_simp at this ⊢; linarith [this]
      have : ‖τ‖ ^ p * ‖x‖ ^ d < 1 := by
        calc ‖τ‖ ^ p * ‖x‖ ^ d ≤ 1 * ‖x‖ ^ d :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hτ.le) (by positivity)
          _ < 1 := by rw [one_mul]; exact hxd
      linarith

theorem norm_sum_mul_lt_one_of_mem_openUnitPolydisc (hF : IsCoefficientField F₁) {a : ℕ} (c : Fin a → F₁) (z : Fin a → Ω) (hz : z ∈ OpenUnitPolydisc a) :
    ‖∑ i, (c i : Ω) * z i‖ < 1 := by
  classical
  have hz' : ∀ i, ‖z i‖ < 1 := hz
  rcases isEmpty_or_nonempty (Fin a) with h | h
  · simp [Finset.univ_eq_empty]
  · obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => ‖z i‖)
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (z i0))
      (fun i _ => ?_)) (hz' i0)
    rw [norm_mul]
    have hc : ‖(c i : Ω)‖ ≤ 1 := by
      by_cases h0 : (c i : Ω) = 0
      · rw [h0, norm_zero]; exact zero_le_one
      · exact (hF.1 _ (c i).2 h0).le
    calc ‖(c i : Ω)‖ * ‖z i‖ ≤ 1 * ‖z i‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ ≤ ‖z i0‖ := by rw [one_mul]; exact hi0 i

end

section

theorem exists_isMaximal_sub_mem_of_minpoly_eval₂_eq_zero {R S K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S]
    [IsDomain S] [Algebra R S] [NoZeroSMulDivisors R S] [Algebra.IsIntegral R S] [Field K] (χ : R →+* K)
    (hχ : Function.Surjective χ) (s : S) (r : R) (hr : (minpoly R s).eval₂ χ (χ r) = 0) :
    ∃ M : Ideal S, M.IsMaximal ∧ algebraMap R S r - s ∈ M := by
  classical
  have hs : IsIntegral R s := Algebra.IsIntegral.isIntegral s
  let E := minpoly.equivAdjoin hs
  let ψ : AdjoinRoot (minpoly R s) →+* K := AdjoinRoot.lift χ (χ r) hr
  have hψ : Function.Surjective ψ := fun k => by
    obtain ⟨r', rfl⟩ := hχ k
    exact ⟨AdjoinRoot.of _ r', AdjoinRoot.lift_of _⟩
  have hP0 : (RingHom.ker ψ).IsMaximal := RingHom.ker_isMaximal_of_surjective ψ hψ
  let P : Ideal (Algebra.adjoin R ({s} : Set S)) :=
    (RingHom.ker ψ).comap (E.symm : Algebra.adjoin R ({s} : Set S) →+* AdjoinRoot (minpoly R s))
  have hPm : P.IsMaximal := Ideal.comap_isMaximal_of_surjective _ E.symm.surjective
  have : Algebra.IsIntegral (Algebra.adjoin R ({s} : Set S)) S := Algebra.IsIntegral.tower_top R
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal S)
    (Ideal.comap_bot_le_of_injective _ Subtype.val_injective)
  have := hQ
  have hQm : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [hQP]; exact hPm)
  refine ⟨Q, hQm, ?_⟩
  let t : Algebra.adjoin R ({s} : Set S) :=
    algebraMap R _ r - ⟨s, Algebra.self_mem_adjoin_singleton R s⟩
  have hEt : E.symm t = AdjoinRoot.of _ r - AdjoinRoot.root _ := by
    rw [AlgEquiv.symm_apply_eq, map_sub]
    have h1 : E (AdjoinRoot.of (minpoly R s) r) = algebraMap R _ r := by
      rw [← AdjoinRoot.algebraMap_eq]; exact E.commutes r
    have h2 : E (AdjoinRoot.root (minpoly R s)) = ⟨s, Algebra.self_mem_adjoin_singleton R s⟩ :=
      Subtype.ext AdjoinRoot.Minpoly.coe_toAdjoin_mk_X
    rw [h1, h2]
  have htP : t ∈ P := by
    show ψ (E.symm t) = 0
    rw [hEt, map_sub, AdjoinRoot.lift_of, AdjoinRoot.lift_root, sub_self]
  rw [← hQP] at htP
  have := Ideal.mem_comap.mp htP
  simpa [t] using this

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {F₁ : Subfield Ω}

private theorem memSubstSeries_of_memIntegralSubstSeries {d : ℕ} {f : MvPowerSeries (Fin d) Ω} (h : MemIntegralSubstSeries F₁ f) : MemSubstSeries F₁ f :=
  ⟨1, f, h, (one_smul Ω f).symm⟩

private theorem memSubstSeries_C (hS : SubstSeriesIsSubring F₁) {d : ℕ} (w : Ω) :
    MemSubstSeries F₁ (MvPowerSeries.C w : MvPowerSeries (Fin d) Ω) :=
  ⟨w, 1, (hS d).1.1, by rw [MvPowerSeries.smul_eq_C_mul, mul_one]⟩

private noncomputable def evalRingHom (hS : SubstSeriesIsSubring F₁) (hEv : EvalSummableRingHom F₁) {a : ℕ} (z : Fin a → Ω)
    (hz : z ∈ OpenUnitPolydisc a) : substSeries F₁ hS a →+* Ω where
  toFun f := eval (f : MvPowerSeries (Fin a) Ω) z
  map_one' := (hEv a z hz).2.1
  map_mul' f g := ((hEv a z hz).2.2.1 f g f.2 g.2).2
  map_zero' := by simp [eval]
  map_add' f g := ((hEv a z hz).2.2.1 f g f.2 g.2).1

private noncomputable def linearSubstEmbedFirstVarsRingHom (hS : SubstSeriesIsSubring F₁) (hLin : LinearSubstPreserves F₁) {a : ℕ} (h1 : 1 ≤ a)
    (A : Matrix (Fin a) (Fin a) F₁) (hA : IsUnit A) : substSeries F₁ hS 1 →+* substSeries F₁ hS a where
  toFun r := ⟨linearSubst (A.map (↑)) (embedFirstVars h1 (r : MvPowerSeries (Fin 1) Ω)), (hLin a A hA _).1 (memSubstSeries_embedFirstVars h1 _ r.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' r s := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' r s := Subtype.ext (by simp)

private theorem coe_linearSubstOfFirstVar (hS : SubstSeriesIsSubring F₁) (hLin : LinearSubstPreserves F₁) {a : ℕ} (h1 : 1 ≤ a)
    (A : Matrix (Fin a) (Fin a) F₁) (hA : IsUnit A) (r : substSeries F₁ hS 1) :
    ((linearSubstEmbedFirstVarsRingHom hS hLin h1 A hA r : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) =
      linearSubst (A.map (↑)) (embedFirstVars h1 (r : MvPowerSeries (Fin 1) Ω)) := rfl

private theorem eval_linearSubstOfFirstVar (hS : SubstSeriesIsSubring F₁) (hLin : LinearSubstPreserves F₁) {a : ℕ} (h1 : 1 ≤ a)
    (A : Matrix (Fin a) (Fin a) F₁) (hA : IsUnit A) (r : substSeries F₁ hS 1) (z : Fin a → Ω) (hz : z ∈ OpenUnitPolydisc a) :
    eval ((linearSubstEmbedFirstVarsRingHom hS hLin h1 A hA r : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) z =
      eval (r : MvPowerSeries (Fin 1) Ω) (fun _ => ∑ j, (A (Fin.castLE h1 0) j : Ω) * z j) := by
  rw [coe_linearSubstOfFirstVar, (hLin a A hA _).2.2 z hz (memSubstSeries_embedFirstVars h1 _ r.2), eval_embedFirstVars]
  congr 1
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

theorem exists_monicEquation_linearForm_of_mem_idealZeroLocus (hF : IsCoefficientField F₁) (hS : SubstSeriesIsSubring F₁) (hB : SubstSeriesBaseProperties F₁) (hM : SubstSeriesRingProperties hS) {a : ℕ}
    (q : Ideal (substSeries F₁ hS a)) (hq : q.IsPrime) (h1 : 1 ≤ a) (A : Matrix (Fin a) (Fin a) F₁) (hA : IsUnit A)
    (hinj : ∀ g : MvPowerSeries (Fin 1) Ω, MemSubstSeries F₁ g → ∀ x : substSeries F₁ hS a, (x : MvPowerSeries (Fin a) Ω) =
        linearSubst (A.map (↑)) (embedFirstVars h1 g) → x ∈ q → g = 0)
    (hfin : ∃ s : Finset (substSeries F₁ hS a), ∀ f : substSeries F₁ hS a, ∃ (c : substSeries F₁ hS a → MvPowerSeries (Fin 1) Ω)
      (y : substSeries F₁ hS a → substSeries F₁ hS a), (∀ x, MemSubstSeries F₁ (c x)) ∧
      (∀ x, (y x : MvPowerSeries (Fin a) Ω) = linearSubst (A.map (↑)) (embedFirstVars h1 (c x))) ∧ f - ∑ x ∈ s, y x * x ∈ q)
    (c : Fin a → F₁) :
    ∃ (n : ℕ) (b : ℕ → MvPowerSeries (Fin 1) Ω), 0 < n ∧ (∀ j < n, MemIntegralSubstSeries F₁ (b j)) ∧
      (∀ j < n, ∀ τ : Ω, ‖τ‖ < 1 → ‖eval (b j) (fun _ => τ)‖ < 1) ∧
      ∀ z ∈ idealZeroLocus hS q, MonicEquation n b (linearForm (fun i => (c i : Ω)) z) (∑ j, (A (Fin.castLE h1 0) j : Ω) * z j) := by
  classical
  have hC : ContainsConstantsAndVariables F₁ := hB.1
  have hEv : EvalSummableRingHom F₁ := hB.2.2.1
  have hLin : LinearSubstPreserves F₁ := hB.2.2.2.2.2.2.2.2
  have hMax : MaximalIdealsEvalKernels hS := hM.2.2.2.2.1
  have hInt : IntegralOfBoundedByOne F₁ := hM.2.2.2.2.2.2
  have : IsDomain (MvPowerSeries (Fin 1) Ω) := NoZeroDivisors.to_isDomain _
  have : IsDomain (substSeries F₁ hS 1) := inferInstance
  have : IsIntegrallyClosed (substSeries F₁ hS 1) := hM.2.2.2.2.2.1 1
  have := hq
  let φ := linearSubstEmbedFirstVarsRingHom hS hLin h1 A hA
  let : Algebra (substSeries F₁ hS 1) (substSeries F₁ hS a ⧸ q) := ((Ideal.Quotient.mk q).comp φ).toAlgebra
  have halg : ∀ r, algebraMap (substSeries F₁ hS 1) (substSeries F₁ hS a ⧸ q) r = Ideal.Quotient.mk q (φ r) := fun r => rfl
  have hinjB : Function.Injective (algebraMap (substSeries F₁ hS 1) (substSeries F₁ hS a ⧸ q)) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    rw [halg, Ideal.Quotient.eq_zero_iff_mem] at hr
    exact Subtype.ext (hinj _ r.2 (φ r) rfl hr)
  have : NoZeroSMulDivisors (substSeries F₁ hS 1) (substSeries F₁ hS a ⧸ q) := ⟨fun {r b} h => by
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (hinjB (h.trans (map_zero _).symm))
    · exact Or.inr h⟩
  have : Module.Finite (substSeries F₁ hS 1) (substSeries F₁ hS a ⧸ q) := by
    obtain ⟨s, hs⟩ := hfin
    refine ⟨⟨s.image (Ideal.Quotient.mk q), ?_⟩⟩
    rw [eq_top_iff]
    rintro b -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨cc, y, hc, hy, hmem⟩ := hs f
    have hyφ : ∀ x, y x = φ ⟨cc x, hc x⟩ := fun x => Subtype.ext (hy x)
    have : Ideal.Quotient.mk q f = ∑ x ∈ s, (⟨cc x, hc x⟩ : substSeries F₁ hS 1) • Ideal.Quotient.mk q x := by
      rw [← sub_eq_zero]
      have h2 : Ideal.Quotient.mk q (f - ∑ x ∈ s, y x * x) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hmem
      rw [map_sub, map_sum] at h2
      simpa [Algebra.smul_def, halg, hyφ] using h2
    rw [this]
    exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)))
  have : Algebra.IsIntegral (substSeries F₁ hS 1) (substSeries F₁ hS a ⧸ q) := inferInstance
  let gL : substSeries F₁ hS a := ∑ i, (⟨MvPowerSeries.C (c i : Ω), memSubstSeries_C hS _⟩ : substSeries F₁ hS a) *
    ⟨MvPowerSeries.X i, memSubstSeries_of_memIntegralSubstSeries ((hC a).2.2 i)⟩
  have ev_gL : ∀ z (hz : z ∈ OpenUnitPolydisc a), evalRingHom hS hEv z hz gL = linearForm (fun i => (c i : Ω)) z := by
    intro z hz
    simp only [gL, map_sum, linearForm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    exact congrArg₂ (· * ·) ((hEv a z hz).2.2.2.1 _) ((hEv a z hz).2.2.2.2 i)
  let xb : substSeries F₁ hS a ⧸ q := Ideal.Quotient.mk q gL
  have hint : IsIntegral (substSeries F₁ hS 1) xb := Algebra.IsIntegral.isIntegral xb
  have hμ : (minpoly (substSeries F₁ hS 1) xb).Monic := minpoly.monic hint
  have hn : 0 < (minpoly (substSeries F₁ hS 1) xb).natDegree := minpoly.natDegree_pos hint
  have hroot : ∀ τ0 : Ω, ∀ hτ0 : ‖τ0‖ < 1, ∀ ξ : Ω,
      ((minpoly (substSeries F₁ hS 1) xb).map (evalRingHom hS hEv (fun _ : Fin 1 => τ0) (fun _ => hτ0))).eval ξ = 0 →
      ‖ξ‖ < 1 := by
    intro τ0 hτ0 ξ hξ
    have hχC : ∀ w : Ω, evalRingHom hS hEv (fun _ : Fin 1 => τ0) (fun _ => hτ0) ⟨MvPowerSeries.C w, memSubstSeries_C hS w⟩ = w :=
      fun w => (hEv 1 _ (fun _ => hτ0)).2.2.2.1 w
    have hχs : Function.Surjective (evalRingHom hS hEv (fun _ : Fin 1 => τ0) (fun _ => hτ0)) := fun w => ⟨_, hχC w⟩
    have hr : (minpoly (substSeries F₁ hS 1) xb).eval₂ (evalRingHom hS hEv (fun _ : Fin 1 => τ0) (fun _ => hτ0))
        (evalRingHom hS hEv (fun _ : Fin 1 => τ0) (fun _ => hτ0) ⟨MvPowerSeries.C ξ, memSubstSeries_C hS ξ⟩) = 0 := by
      rw [hχC, ← Polynomial.eval_map]; exact hξ
    obtain ⟨Mx, hMx, hmem⟩ := exists_isMaximal_sub_mem_of_minpoly_eval₂_eq_zero _ hχs xb _ hr
    have := hMx
    have hM' : (Mx.comap (Ideal.Quotient.mk q)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨z, hz, hzM⟩ := (hMax a).1 _ hM'
    have h0 : φ ⟨MvPowerSeries.C ξ, memSubstSeries_C hS ξ⟩ - gL ∈ Mx.comap (Ideal.Quotient.mk q) := by
      rw [Ideal.mem_comap, map_sub]; exact hmem
    have h4 : evalRingHom hS hEv z hz (φ ⟨MvPowerSeries.C ξ, memSubstSeries_C hS ξ⟩ - gL) = 0 := (hzM _).1 h0
    rw [map_sub, sub_eq_zero, ev_gL z hz] at h4
    have hτd : (fun _ : Fin 1 => ∑ j, (A (Fin.castLE h1 0) j : Ω) * z j) ∈ OpenUnitPolydisc 1 :=
      fun _ => norm_sum_mul_lt_one_of_mem_openUnitPolydisc hF _ z hz
    have h5 : evalRingHom hS hEv z hz (φ ⟨MvPowerSeries.C ξ, memSubstSeries_C hS ξ⟩) = ξ := by
      show eval _ z = ξ
      rw [eval_linearSubstOfFirstVar hS hLin h1 A hA _ z hz]
      exact (hEv 1 _ hτd).2.2.2.1 ξ
    rw [h5] at h4
    rw [h4]
    exact norm_sum_mul_lt_one_of_mem_openUnitPolydisc hF c z hz
  have hcoef : ∀ j < (minpoly (substSeries F₁ hS 1) xb).natDegree, ∀ τ0 : Ω, ‖τ0‖ < 1 →
      ‖eval (((minpoly (substSeries F₁ hS 1) xb).coeff j : substSeries F₁ hS 1) : MvPowerSeries (Fin 1) Ω) (fun _ => τ0)‖ < 1 := by
    intro j hj τ0 hτ0
    have := norm_coeff_lt_one_of_norm_root_lt_one ((minpoly (substSeries F₁ hS 1) xb).map
      (evalRingHom hS hEv (fun _ : Fin 1 => τ0) (fun _ => hτ0))) (hμ.map _) (hroot τ0 hτ0) j
      (by rwa [hμ.natDegree_map])
    rw [Polynomial.coeff_map] at this
    exact this
  refine ⟨(minpoly (substSeries F₁ hS 1) xb).natDegree,
    fun j => (((minpoly (substSeries F₁ hS 1) xb).coeff j : substSeries F₁ hS 1) : MvPowerSeries (Fin 1) Ω), hn, ?_, hcoef, ?_⟩
  · intro j hj
    refine hInt 1 _ ((minpoly (substSeries F₁ hS 1) xb).coeff j).2 (fun z hz => ?_)
    have := hcoef j hj (z 0) (hz 0)
    have hz0 : (fun _ : Fin 1 => z 0) = z := funext fun i => by rw [Subsingleton.elim i 0]
    rw [hz0] at this
    exact this.le
  · intro z hz
    have hzd : z ∈ OpenUnitPolydisc a := hz.1
    have hτd : (fun _ : Fin 1 => ∑ j, (A (Fin.castLE h1 0) j : Ω) * z j) ∈ OpenUnitPolydisc 1 :=
      fun _ => norm_sum_mul_lt_one_of_mem_openUnitPolydisc hF _ z hzd
    let evB : (substSeries F₁ hS a ⧸ q) →+* Ω :=
      Ideal.Quotient.lift q (evalRingHom hS hEv z hzd) (fun f hf => hz.2 _ ⟨f, hf, rfl⟩)
    have hcomp : evB.comp (algebraMap (substSeries F₁ hS 1) (substSeries F₁ hS a ⧸ q)) = evalRingHom hS hEv _ hτd := by
      refine RingHom.ext fun r => ?_
      simp only [RingHom.comp_apply, halg, evB]
      exact eval_linearSubstOfFirstVar hS hLin h1 A hA r z hzd
    have h0 : evB (Polynomial.aeval xb (minpoly (substSeries F₁ hS 1) xb)) = 0 := by rw [minpoly.aeval, map_zero]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp] at h0
    have hx : evB xb = linearForm (fun i => (c i : Ω)) z := by
      simp only [evB, xb]
      exact ev_gL z hzd
    rw [hx, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hμ.coeff_natDegree, map_one, one_mul,
      add_comm] at h0
    exact h0

end

end SubstSeries.MonicEquations

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.MonicEquations

theorem hasDimOneLogRatioBoundedOfRingProperties_of_isCoefficientField {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
    {F₁ : Subfield Ω} (hF : IsCoefficientField F₁) : HasDimOneLogRatioBoundedOfRingProperties F₁ := by
  intro hS hB hM a q hq hD c c' zs hz hL hL' hT hT'
  obtain ⟨h1, A, hA, hinj, hfin⟩ := hD
  have hLip : EvalLipschitzBoundNonneg F₁ := hB.2.2.2.1
  obtain ⟨n, b, hn, hb, hb1, heq⟩ := exists_monicEquation_linearForm_of_mem_idealZeroLocus hF hS hB hM q hq h1 A hA hinj hfin c
  obtain ⟨n', b', hn', hb', hb1', heq'⟩ := exists_monicEquation_linearForm_of_mem_idealZeroLocus hF hS hB hM q hq h1 A hA hinj hfin c'
  obtain ⟨K, r1, hr1, H1, H2⟩ := exists_norm_pow_eq_norm_pow_of_monicEquation hF hLip n hn b hb hb1
  obtain ⟨K', r1', hr1', H1', H2'⟩ := exists_norm_pow_eq_norm_pow_of_monicEquation hF hLip n' hn' b' hb' hb1'
  set τ : ℕ → Ω := fun ν => ∑ j, (A (Fin.castLE h1 0) j : Ω) * zs ν j with hτ
  set x : ℕ → Ω := fun ν => linearForm (fun i => (c i : Ω)) (zs ν) with hx
  set x' : ℕ → Ω := fun ν => linearForm (fun i => (c' i : Ω)) (zs ν) with hx'
  have hdisc : ∀ ν, zs ν ∈ OpenUnitPolydisc a := fun ν => (hz ν).1
  have hxl : ∀ ν, ‖x ν‖ < 1 := fun ν => norm_sum_mul_lt_one_of_mem_openUnitPolydisc hF c (zs ν) (hdisc ν)
  have hxl' : ∀ ν, ‖x' ν‖ < 1 := fun ν => norm_sum_mul_lt_one_of_mem_openUnitPolydisc hF c' (zs ν) (hdisc ν)
  have hτl : ∀ ν, ‖τ ν‖ < 1 := fun ν => norm_sum_mul_lt_one_of_mem_openUnitPolydisc hF (fun j => A (Fin.castLE h1 0) j) (zs ν) (hdisc ν)
  obtain ⟨ρ, hρ, Hρ⟩ := H1 (max r1 r1') (max_lt hr1 hr1')
  have ev1 : ∀ᶠ ν in atTop, ρ < ‖x ν‖ ^ n := by
    have : Tendsto (fun ν => ‖x ν‖ ^ n) atTop (𝓝 1) := by simpa using hT.pow n
    exact this.eventually (lt_mem_nhds hρ)
  have ev2 : ∀ᶠ ν in atTop, r1 < ‖x ν‖ := hT.eventually (lt_mem_nhds hr1)
  have ev3 : ∀ᶠ ν in atTop, r1' < ‖x' ν‖ := hT'.eventually (lt_mem_nhds hr1')
  refine ⟨(K' : ℝ) * n, ?_⟩
  filter_upwards [ev1, ev2, ev3] with ν e1 e2 e3
  have hτbig : max r1 r1' < ‖τ ν‖ := by
    by_contra hc
    exact absurd (Hρ (x ν) (τ ν) (hxl ν) (not_lt.1 hc) (heq (zs ν) (hz ν))) (not_le.2 e1)
  obtain ⟨p, m, hp, hpK, hm, hmn, hE⟩ := H2 (x ν) (τ ν) (hxl ν) (hτl ν) (hL ν)
    (lt_of_le_of_lt (le_max_left _ _) hτbig) e2 (heq (zs ν) (hz ν))
  obtain ⟨p', m', hp', hpK', hm', hmn', hE'⟩ := H2' (x' ν) (τ ν) (hxl' ν) (hτl ν) (hL' ν)
    (lt_of_le_of_lt (le_max_right _ _) hτbig) e3 (heq' (zs ν) (hz ν))
  have hxpos : 0 < ‖x ν‖ := norm_pos_iff.2 (hL ν)
  have hx'pos : 0 < ‖x' ν‖ := norm_pos_iff.2 (hL' ν)
  have hτpos : 0 < ‖τ ν‖ := by
    rcases (norm_nonneg (τ ν)).lt_or_eq with h | h
    · exact h
    · exfalso
      have : ‖x ν‖ ^ m = 0 := by rw [hE, ← h, zero_pow hp.ne']
      exact (pow_pos hxpos m).ne' this
  have lx : (m : ℝ) * Real.log ‖x ν‖ = p * Real.log ‖τ ν‖ := by
    rw [← Real.log_pow, ← Real.log_pow, hE]
  have lx' : (m' : ℝ) * Real.log ‖x' ν‖ = p' * Real.log ‖τ ν‖ := by
    rw [← Real.log_pow, ← Real.log_pow, hE']
  have hlx : Real.log ‖x ν‖ < 0 := Real.log_neg hxpos (hxl ν)
  have hlτ : Real.log ‖τ ν‖ < 0 := Real.log_neg hτpos (hτl ν)
  rw [div_le_iff_of_neg hlx]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm'0 : (0 : ℝ) < m' := by exact_mod_cast hm'
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hm'1 : (1 : ℝ) ≤ m' := by exact_mod_cast hm'
  have hpK'r : (p' : ℝ) ≤ K' := by exact_mod_cast hpK'
  have hmnr : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hp'0 : (0 : ℝ) ≤ p' := by positivity
  have key : (m' : ℝ) * K' * n * p ≥ m * p' := by
    have h1 : (m : ℝ) * p' ≤ n * K' := mul_le_mul hmnr hpK'r hp'0 (by positivity)
    have h2 : (n : ℝ) * K' ≤ m' * K' * n * p := by
      have : (1 : ℝ) ≤ m' * p := one_le_mul_of_one_le_of_one_le hm'1 hp1
      nlinarith [show (0 : ℝ) ≤ n * K' by positivity]
    linarith
  have hmm : (0 : ℝ) < m * m' := mul_pos hm0 hm'0
  have goal' : (m * m' : ℝ) * ((K' : ℝ) * n * Real.log ‖x ν‖) ≤ (m * m' : ℝ) * Real.log ‖x' ν‖ := by
    have e1 : (m * m' : ℝ) * ((K' : ℝ) * n * Real.log ‖x ν‖) = (m' * K' * n * p) * Real.log ‖τ ν‖ := by
      linear_combination ((m' : ℝ) * K' * n) * lx
    have e2 : (m * m' : ℝ) * Real.log ‖x' ν‖ = (m * p') * Real.log ‖τ ν‖ := by
      linear_combination (m : ℝ) * lx'
    rw [e1, e2]
    exact mul_le_mul_of_nonpos_right key hlτ.le
  exact le_of_mul_le_mul_left goal' hmm

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
