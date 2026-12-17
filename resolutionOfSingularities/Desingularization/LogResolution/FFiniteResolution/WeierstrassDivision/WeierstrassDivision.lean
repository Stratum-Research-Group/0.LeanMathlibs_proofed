import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesProperties

universe u

open MvPowerSeries Filter Topology

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
namespace SubstSeries.WeierstrassDivision

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]

noncomputable def evalMonomial {k : ℕ} (y : Fin k → Ω) (n : Fin k →₀ ℕ) : Ω := ∏ i, y i ^ n i

lemma evalMonomial_zero {k : ℕ} (y : Fin k → Ω) : evalMonomial y 0 = 1 := by simp [evalMonomial]

lemma evalMonomial_add {k : ℕ} (y : Fin k → Ω) (n n' : Fin k →₀ ℕ) :
    evalMonomial y (n + n') = evalMonomial y n * evalMonomial y n' := by
  simp [evalMonomial, pow_add, Finset.prod_mul_distrib]

lemma norm_evalMonomial_le_pow_degree {k : ℕ} (y : Fin k → Ω) {ρ : ℝ} (hρ : 0 ≤ ρ) (hy : ∀ i, ‖y i‖ ≤ ρ)
    (n : Fin k →₀ ℕ) : ‖evalMonomial y n‖ ≤ ρ ^ Finsupp.degree n := by
  rw [evalMonomial, norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ => by positivity)
    (fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _)

lemma exists_norm_le_lt_one {k : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i, ‖y i‖ ≤ ρ := by
  refine ⟨((Finset.univ.sup fun i => ‖y i‖₊ : NNReal) : ℝ), NNReal.coe_nonneg _, ?_, fun i => ?_⟩
  · have : (Finset.univ.sup fun i => ‖y i‖₊) < 1 := by
      rw [Finset.sup_lt_iff (by norm_num)]
      intro i _
      have := hy i
      exact_mod_cast this
    exact_mod_cast this
  · exact_mod_cast Finset.le_sup (f := fun i => ‖y i‖₊) (Finset.mem_univ i)

lemma tendsto_cofinite_zero_of_norm_le_pow {X : Type*} (F : X → Ω) (d : X → ℕ) (hfin : ∀ N, {x | d x ≤ N}.Finite)
    {ρ C : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (h : ∀ x, ‖F x‖ ≤ C * ρ ^ d x) :
    Tendsto F cofinite (𝓝 0) := by
  have hd : Tendsto d cofinite atTop := by
    rw [tendsto_atTop]
    intro N
    rw [eventually_cofinite]
    exact (hfin N).subset (fun x hx => by simp only [Set.mem_ofPred_eq] at hx ⊢; omega)
  have h2 : Tendsto (fun x => C * ρ ^ d x) cofinite (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).comp hd).const_mul C
  exact squeeze_zero_norm h h2

variable (F₁ : Subfield Ω)

lemma coeff_substPoint {k a : ℕ} (y : Fin k → Ω) (G : MvPowerSeries (Fin k ⊕ Fin a) F₁) (m : Fin a →₀ ℕ) :
    coeff m (substPoint F₁ y G) =
      ∑' n, ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G : F₁) : Ω) * evalMonomial y n := rfl

variable {F₁}

lemma norm_le_one_of_isCoefficientField (hF : IsCoefficientField F₁) (x : F₁) : ‖(x : Ω)‖ ≤ 1 := by
  by_cases h : (x : Ω) = 0
  · simp [h]
  · exact (hF.1 x x.2 h).le

lemma eq_of_norm_sub_lt_one (hF : IsCoefficientField F₁) (x x' : F₁) (h : ‖(x : Ω) - x'‖ < 1) : x = x' := by
  by_contra hne
  have h1 : ((x - x' : F₁) : Ω) ≠ 0 := by
    intro h0; apply hne; exact sub_eq_zero.mp (Subtype.ext (by simpa using h0))
  have := hF.1 _ (x - x').2 h1
  push_cast at this
  linarith

lemma summable_coeff_mul_evalMonomial (hF : IsCoefficientField F₁) {k : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (c : (Fin k →₀ ℕ) → F₁) : Summable (fun n => (c n : Ω) * evalMonomial y n) := by
  obtain ⟨ρ, h0, h1, hle⟩ := exists_norm_le_lt_one y hy
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine tendsto_cofinite_zero_of_norm_le_pow _ Finsupp.degree (fun N => Finsupp.finite_of_degree_le N) h0 h1 (C := 1) ?_
  intro n
  rw [norm_mul, one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isCoefficientField hF _)).trans (norm_evalMonomial_le_pow_degree y h0 hle n)

lemma norm_coeff_substPoint_le_one (hF : IsCoefficientField F₁) {k a : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (G : MvPowerSeries (Fin k ⊕ Fin a) F₁) (m : Fin a →₀ ℕ) : ‖coeff m (substPoint F₁ y G)‖ ≤ 1 := by
  obtain ⟨ρ, h0, h1, hle⟩ := exists_norm_le_lt_one y hy
  rw [coeff_substPoint]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one (fun n => ?_)
  rw [norm_mul]
  exact mul_le_one₀ (norm_le_one_of_isCoefficientField hF _) (norm_nonneg _)
    ((norm_evalMonomial_le_pow_degree y h0 hle n).trans (pow_le_one₀ h0 h1.le))

lemma norm_coeff_substPoint_sub_le (hF : IsCoefficientField F₁) {k a : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hle : ∀ i, ‖y i‖ ≤ ρ)
    (G : MvPowerSeries (Fin k ⊕ Fin a) F₁) (m : Fin a →₀ ℕ) :
    ‖coeff m (substPoint F₁ y G) - ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, m)) G : F₁) : Ω)‖ ≤ ρ := by
  classical
  rw [coeff_substPoint]
  set f := fun n => ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G : F₁) : Ω) * evalMonomial y n
  have hs : Summable f := summable_coeff_mul_evalMonomial hF y hy _
  have hsplit : ∑' n, f n = f 0 + ∑' n, (if n = 0 then 0 else f n) := hs.tsum_eq_add_tsum_ite 0
  have hf0 : f 0 = ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, m)) G : F₁) : Ω) := by
    simp [f, evalMonomial_zero]
  rw [hsplit, hf0, add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg h0 (fun n => ?_)
  split_ifs with hn
  · simpa using h0
  · simp only [f, norm_mul]
    have hd : Finsupp.degree n ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isCoefficientField hF _)).trans
      ((norm_evalMonomial_le_pow_degree y h0 hle n).trans (pow_le_of_le_one h0 h1 hd))

lemma substPoint_add (hF : IsCoefficientField F₁) {k a : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (A B : MvPowerSeries (Fin k ⊕ Fin a) F₁) :
    substPoint F₁ y (A + B) = substPoint F₁ y A + substPoint F₁ y B := by
  ext m
  rw [map_add, coeff_substPoint, coeff_substPoint, coeff_substPoint,
    ← (summable_coeff_mul_evalMonomial hF y hy _).tsum_add (summable_coeff_mul_evalMonomial hF y hy _)]
  congr 1
  ext n
  simp only [map_add, Subfield.coe_add]
  ring

lemma summable_evalMonomial_mul_evalMonomial (hF : IsCoefficientField F₁) {k : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (c c' : (Fin k →₀ ℕ) → F₁) :
    Summable (fun x : (Fin k →₀ ℕ) × (Fin k →₀ ℕ) =>
      ((c x.1 : Ω) * evalMonomial y x.1) * ((c' x.2 : Ω) * evalMonomial y x.2)) := by
  obtain ⟨ρ, h0, h1, hle⟩ := exists_norm_le_lt_one y hy
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine tendsto_cofinite_zero_of_norm_le_pow _ (fun x => Finsupp.degree x.1 + Finsupp.degree x.2) (fun N =>
    ((Finsupp.finite_of_degree_le N).prod (Finsupp.finite_of_degree_le N)).subset
      (fun x hx => by simp only [Set.mem_ofPred_eq, Set.mem_prod] at hx ⊢; omega)) h0 h1 (C := 1) ?_
  intro x
  rw [norm_mul, norm_mul, norm_mul, one_mul, pow_add]
  exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isCoefficientField hF _)).trans (norm_evalMonomial_le_pow_degree y h0 hle _))
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isCoefficientField hF _)).trans (norm_evalMonomial_le_pow_degree y h0 hle _))
    (by positivity) (by positivity)

lemma sumFinsuppEquivProdFinsupp_add {k a : ℕ} (x x' : Fin k ⊕ Fin a →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (x + x') =
      Finsupp.sumFinsuppEquivProdFinsupp x + Finsupp.sumFinsuppEquivProdFinsupp x' := by
  ext i <;> simp

lemma sumElim_add_add {k a : ℕ} (n n' : Fin k →₀ ℕ) (m m' : Fin a →₀ ℕ) :
    (n + n').sumElim (m + m') = n.sumElim m + n'.sumElim m' := by
  ext x; cases x <;> simp

lemma sumFinsuppEquivProdFinsupp_symm_add {k a : ℕ} (u u' : (Fin k →₀ ℕ) × (Fin a →₀ ℕ)) :
    Finsupp.sumFinsuppEquivProdFinsupp.symm (u + u') =
      Finsupp.sumFinsuppEquivProdFinsupp.symm u + Finsupp.sumFinsuppEquivProdFinsupp.symm u' := by
  simp only [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Prod.fst_add, Prod.snd_add]
  exact sumElim_add_add _ _ _ _

lemma substPoint_mul (hF : IsCoefficientField F₁) {k a : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (A B : MvPowerSeries (Fin k ⊕ Fin a) F₁) :
    substPoint F₁ y (A * B) = substPoint F₁ y A * substPoint F₁ y B := by
  ext m
  rw [coeff_mul m (substPoint F₁ y A), coeff_substPoint]
  simp only [coeff_substPoint]
  have hprod : ∀ p : (Fin a →₀ ℕ) × (Fin a →₀ ℕ),
      (∑' n, ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, p.1)) A : F₁) : Ω) * evalMonomial y n) *
        (∑' n, ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, p.2)) B : F₁) : Ω) * evalMonomial y n) =
      ∑' n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        (((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (kl.1, p.1)) A : F₁) : Ω) * evalMonomial y kl.1) *
        (((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (kl.2, p.2)) B : F₁) : Ω) * evalMonomial y kl.2) :=
    fun p => by
      have h1 := summable_coeff_mul_evalMonomial hF y hy (fun n => coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, p.1)) A)
      have h2 := summable_coeff_mul_evalMonomial hF y hy (fun n => coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, p.2)) B)
      have h3 := summable_evalMonomial_mul_evalMonomial hF y hy (fun n => coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, p.1)) A)
        (fun n => coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, p.2)) B)
      exact Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal h1 h2 h3
  simp only [hprod]
  have hs : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, Summable (fun n : Fin k →₀ ℕ =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        (((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (kl.1, p.1)) A : F₁) : Ω) * evalMonomial y kl.1) *
        (((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (kl.2, p.2)) B : F₁) : Ω) * evalMonomial y kl.2)) := by
    intro p _
    have h3 := summable_evalMonomial_mul_evalMonomial hF y hy (fun n => coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, p.1)) A)
        (fun n => coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, p.2)) B)
    exact summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun n => ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, p.1)) A : F₁) : Ω) * evalMonomial y n)
      (g := fun n => ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, p.2)) B : F₁) : Ω) * evalMonomial y n) h3
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr (fun n => ?_)
  rw [coeff_mul, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun q => (((Finsupp.sumFinsuppEquivProdFinsupp q.1).2,
      (Finsupp.sumFinsuppEquivProdFinsupp q.2).2), ((Finsupp.sumFinsuppEquivProdFinsupp q.1).1,
      (Finsupp.sumFinsuppEquivProdFinsupp q.2).1)))
    (fun x => (Finsupp.sumFinsuppEquivProdFinsupp.symm (x.2.1, x.1.1),
      Finsupp.sumFinsuppEquivProdFinsupp.symm (x.2.2, x.1.2))) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have h2 := congrArg Finsupp.sumFinsuppEquivProdFinsupp hq
    rw [sumFinsuppEquivProdFinsupp_add, Equiv.apply_symm_apply] at h2
    simp only [Finset.mem_coe, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal]
    exact ⟨congrArg Prod.snd h2, congrArg Prod.fst h2⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
    rw [← sumFinsuppEquivProdFinsupp_symm_add, Prod.mk_add_mk, hx.1, hx.2]
  · intro q _
    simp
  · intro x _
    simp
  · intro q hq
    simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have h2 := congrArg Finsupp.sumFinsuppEquivProdFinsupp hq
    rw [sumFinsuppEquivProdFinsupp_add, Equiv.apply_symm_apply] at h2
    have hn : (Finsupp.sumFinsuppEquivProdFinsupp q.1).1 + (Finsupp.sumFinsuppEquivProdFinsupp q.2).1 = n :=
      congrArg Prod.fst h2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
    rw [← hn, evalMonomial_add, MulMemClass.coe_mul]
    ring

lemma evalMonomial_embDomain {k K : ℕ} (ι : Fin k ↪ Fin K) (Y : Fin K → Ω) (n : Fin k →₀ ℕ) :
    evalMonomial Y (Finsupp.embDomain ι n) = evalMonomial (Y ∘ ι) n := by
  symm
  refine Fintype.prod_of_injective ι ι.injective _ _ (fun j hj => ?_) (fun i => ?_)
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ hj, pow_zero]
  · simp [Finsupp.embDomain_apply_self]

lemma sumFinsuppEquivProdFinsupp_symm_embDomain {k K a : ℕ} (ι : Fin k ↪ Fin K) (n : Fin k →₀ ℕ) (m : Fin a →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp.symm (Finsupp.embDomain ι n, m) =
      Finsupp.embDomain (Function.Embedding.sumMap ι (Function.Embedding.refl _))
        (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) := by
  ext x
  rcases x with j | j
  · by_cases hj : j ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hj
      have e1 : (Finsupp.embDomain (Function.Embedding.sumMap ι (Function.Embedding.refl (Fin a)))
          (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m))) (Sum.inl (ι i)) =
          (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) (Sum.inl i) :=
        Finsupp.embDomain_apply_self _ _ (Sum.inl i)
      rw [e1]
      simp only [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sumElim_apply, Sum.elim_inl,
        Finsupp.embDomain_apply_self]
    · rw [Finsupp.embDomain_of_notMem_range]
      · simp [Finsupp.embDomain_of_notMem_range _ _ _ hj]
      · rintro ⟨x, hx⟩
        rcases x with i | i
        · exact hj ⟨i, by simpa using hx⟩
        · simp at hx
  · have e2 : (Finsupp.embDomain (Function.Embedding.sumMap ι (Function.Embedding.refl (Fin a)))
        (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m))) (Sum.inr j) =
        (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) (Sum.inr j) :=
      Finsupp.embDomain_apply_self _ _ (Sum.inr j)
    rw [e2]
    simp

lemma substPoint_rename (hF : IsCoefficientField F₁) {k K a : ℕ} (ι : Fin k ↪ Fin K) (Y : Fin K → Ω)
    (hY : ∀ i, ‖Y i‖ < 1) (G : MvPowerSeries (Fin k ⊕ Fin a) F₁) :
    substPoint F₁ Y (rename (Function.Embedding.sumMap ι (Function.Embedding.refl _)) G) =
      substPoint F₁ (Y ∘ ι) G := by
  ext m
  rw [coeff_substPoint, coeff_substPoint]
  symm
  have hinj : Function.Injective (Finsupp.embDomain ι : (Fin k →₀ ℕ) → (Fin K →₀ ℕ)) :=
    Finsupp.embDomain_injective ι
  rw [← hinj.tsum_eq]
  · refine tsum_congr (fun n => ?_)
    rw [sumFinsuppEquivProdFinsupp_symm_embDomain, coeff_embDomain_rename, evalMonomial_embDomain]
  · intro n hn
    by_contra hnot
    apply hn
    have h0 : coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m))
        (rename (Function.Embedding.sumMap ι (Function.Embedding.refl _)) G) = 0 := by
      apply coeff_rename_eq_zero
      rintro ⟨x, hx⟩
      apply hnot
      refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp x).1, ?_⟩
      ext j
      have hxj := congrArg (fun p : Fin K ⊕ Fin a →₀ ℕ => p (Sum.inl j)) hx
      simp only [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sumElim_apply, Sum.elim_inl] at hxj
      rw [← hxj, ← Finsupp.embDomain_eq_mapDomain (Function.Embedding.sumMap ι (Function.Embedding.refl _))]
      by_cases hj : j ∈ Set.range ι
      · obtain ⟨i, rfl⟩ := hj
        have e1 : (Finsupp.embDomain (Function.Embedding.sumMap ι (Function.Embedding.refl (Fin a))) x)
            (Sum.inl (ι i)) = x (Sum.inl i) := Finsupp.embDomain_apply_self _ _ (Sum.inl i)
        rw [Finsupp.embDomain_apply_self, e1]
        simp
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ hj, Finsupp.embDomain_of_notMem_range]
        rintro ⟨z, hz⟩
        rcases z with i | i
        · exact hj ⟨i, by simpa using hz⟩
        · simp at hz
    show ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m))
        (rename (Function.Embedding.sumMap ι (Function.Embedding.refl _)) G) : F₁) : Ω) * evalMonomial Y n = 0
    rw [h0]
    simp

lemma mem_span_X_of_constantCoeff_eq_zero {σ R : Type*} [CommRing R] [Fintype σ] (x : MvPowerSeries σ R)
    (h : constantCoeff x = 0) : x ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) := by
  classical
  let pick : (σ →₀ ℕ) → Option σ := fun p => if hp : p.support.Nonempty then some hp.choose else none
  let z : σ → MvPowerSeries σ R := fun i q =>
    if pick (q + Finsupp.single i 1) = some i then coeff (q + Finsupp.single i 1) x else 0
  have hx : x = ∑ i, X i * z i := by
    ext p
    rw [map_sum]
    have hX : ∀ i, (X i : MvPowerSeries σ R) = monomial (Finsupp.single i 1) 1 := fun i => rfl
    simp_rw [hX, coeff_monomial_mul, one_mul]
    by_cases hp : p.support.Nonempty
    · have hpick : pick p = some hp.choose := by simp only [pick, dif_pos hp]
      have hj : hp.choose ∈ p.support := hp.choose_spec
      rw [Finset.sum_eq_single hp.choose]
      · have hle : Finsupp.single hp.choose 1 ≤ p := by
          rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
        rw [if_pos hle, coeff_apply, coeff_apply]
        simp only [z, tsub_add_cancel_of_le hle, hpick, if_true, coeff_apply]
      · intro i _ hi
        split_ifs with hle
        · rw [coeff_apply]
          simp only [z, tsub_add_cancel_of_le hle, hpick]
          rw [if_neg (by simpa using Ne.symm hi)]
        · rfl
      · simp
    · have hp0 : p = 0 := by simpa [Finset.not_nonempty_iff_eq_empty] using hp
      subst hp0
      rw [Finset.sum_eq_zero]
      · exact h
      · intro i _
        rw [if_neg]
        simp [Finsupp.single_le_iff]
  rw [hx]
  exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩))

lemma constantCoeff_eq_zero_of_mem_span_X {σ R : Type*} [CommRing R] (x : MvPowerSeries σ R)
    (h : x ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R))) : constantCoeff x = 0 := by
  have hle : Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ≤ RingHom.ker constantCoeff := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp
  exact hle h

def sumFinSuccEquivOption (K a : ℕ) : Fin K ⊕ Fin (a + 1) ≃ Option (Fin K ⊕ Fin a) where
  toFun := Sum.elim (fun i => some (Sum.inl i)) (fun j => (finSuccEquivLast j).map Sum.inr)
  invFun := fun o => o.elim (Sum.inr (Fin.last a)) (Sum.elim Sum.inl (fun j => Sum.inr j.castSucc))
  left_inv := by
    rintro (i | j)
    · rfl
    · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  right_inv := by
    rintro (_ | i | j) <;> simp

noncomputable def mvPowerSeriesEquivPowerSeriesLast (R : Type*) [CommRing R] (K a : ℕ) :
    MvPowerSeries (Fin K ⊕ Fin (a + 1)) R ≃ₐ[R] PowerSeries (MvPowerSeries (Fin K ⊕ Fin a) R) :=
  (renameEquiv R (sumFinSuccEquivOption K a)).trans (optionEquivLeft (Fin K ⊕ Fin a) R)

lemma coeff_mvPowerSeriesEquivPowerSeriesLast {R : Type*} [CommRing R] {K a : ℕ} (G : MvPowerSeries (Fin K ⊕ Fin (a + 1)) R)
    (x : Fin K ⊕ Fin a →₀ ℕ) (j : ℕ) :
    coeff x (PowerSeries.coeff j (mvPowerSeriesEquivPowerSeriesLast R K a G)) =
      coeff (Finsupp.equivMapDomain (sumFinSuccEquivOption K a).symm (x.optionElim j)) G := by
  simp only [mvPowerSeriesEquivPowerSeriesLast, AlgEquiv.trans_apply]
  rw [coeff_coeff_optionEquivLeft]
  have hx : x.optionElim j = Finsupp.embDomain (sumFinSuccEquivOption K a).toEmbedding
      (Finsupp.equivMapDomain (sumFinSuccEquivOption K a).symm (x.optionElim j)) := by
    ext o
    obtain ⟨t, rfl⟩ := (sumFinSuccEquivOption K a).surjective o
    rw [show (sumFinSuccEquivOption K a) t = (sumFinSuccEquivOption K a).toEmbedding t from rfl, Finsupp.embDomain_apply_self,
      Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    rfl
  conv_lhs => rw [hx]
  exact coeff_embDomain_rename _ _ _

lemma equivMapDomain_optionElim_zero {K a : ℕ} (j : ℕ) :
    Finsupp.equivMapDomain (sumFinSuccEquivOption K a).symm ((0 : Fin K ⊕ Fin a →₀ ℕ).optionElim j) =
      Finsupp.sumFinsuppEquivProdFinsupp.symm (0, Finsupp.single (Fin.last a) j) := by
  ext t
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm]
  rcases t with i | t
  · simp [sumFinSuccEquivOption]
  · refine Fin.lastCases ?_ (fun t => ?_) t
    · simp [sumFinSuccEquivOption]
    · simp [sumFinSuccEquivOption, Finsupp.single_apply, (Fin.castSucc_lt_last t).ne]

lemma coeff_eq_coeff_mvPowerSeriesEquivPowerSeriesLast {R : Type*} [CommRing R] {K a : ℕ} (G : MvPowerSeries (Fin K ⊕ Fin (a + 1)) R)
    (p : Fin K ⊕ Fin (a + 1) →₀ ℕ) :
    coeff p G = coeff ((Finsupp.equivMapDomain (sumFinSuccEquivOption K a) p).some)
      (PowerSeries.coeff (p (Sum.inr (Fin.last a))) (mvPowerSeriesEquivPowerSeriesLast R K a G)) := by
  rw [coeff_mvPowerSeriesEquivPowerSeriesLast]
  have h1 : p (Sum.inr (Fin.last a)) = (Finsupp.equivMapDomain (sumFinSuccEquivOption K a) p) none := by
    rw [Finsupp.equivMapDomain_apply]; rfl
  have h2 : Finsupp.equivMapDomain (sumFinSuccEquivOption K a).symm (Finsupp.equivMapDomain (sumFinSuccEquivOption K a) p) = p := by
    ext t
    simp [Finsupp.equivMapDomain_apply]
  rw [h1, Finsupp.optionElim_some, h2]

lemma exists_weierstrass_division {R : Type*} [Field R] {K a : ℕ} (Gf Gg : MvPowerSeries (Fin K ⊕ Fin (a + 1)) R) (D : ℕ)
    (hD : coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, Finsupp.single (Fin.last a) D)) Gf ≠ 0)
    (hlt : ∀ j < D,
      coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, Finsupp.single (Fin.last a) j)) Gf = 0) :
    ∃ Q Rm : MvPowerSeries (Fin K ⊕ Fin (a + 1)) R, Gg = Q * Gf + Rm ∧
      ∀ p : Fin K ⊕ Fin (a + 1) →₀ ℕ, D ≤ p (Sum.inr (Fin.last a)) → coeff p Rm = 0 := by
  have hcc : ∀ j, constantCoeff (PowerSeries.coeff j (mvPowerSeriesEquivPowerSeriesLast R K a Gf)) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, Finsupp.single (Fin.last a) j)) Gf := by
    intro j
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mvPowerSeriesEquivPowerSeriesLast, equivMapDomain_optionElim_zero]
  have hmem : ∀ j, PowerSeries.coeff j (mvPowerSeriesEquivPowerSeriesLast R K a Gf) ∈
      Ideal.span (Set.range (X : Fin K ⊕ Fin a → MvPowerSeries (Fin K ⊕ Fin a) R)) ↔
      coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, Finsupp.single (Fin.last a) j)) Gf = 0 := by
    intro j
    rw [← hcc]
    exact ⟨constantCoeff_eq_zero_of_mem_span_X _, mem_span_X_of_constantCoeff_eq_zero _⟩
  have hord : ((mvPowerSeriesEquivPowerSeriesLast R K a Gf).map (Ideal.Quotient.mk
      (Ideal.span (Set.range (X : Fin K ⊕ Fin a → MvPowerSeries (Fin K ⊕ Fin a) R))))).order = D := by
    rw [PowerSeries.order_eq_nat]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [PowerSeries.coeff_map, Ne, Ideal.Quotient.eq_zero_iff_mem, hmem]
      exact hD
    · rw [PowerSeries.coeff_map, Ideal.Quotient.eq_zero_iff_mem, hmem]
      exact hlt i hi
  have hdiv : (mvPowerSeriesEquivPowerSeriesLast R K a Gf).IsWeierstrassDivisorAt
      (Ideal.span (Set.range (X : Fin K ⊕ Fin a → MvPowerSeries (Fin K ⊕ Fin a) R))) := by
    rw [PowerSeries.IsWeierstrassDivisorAt, hord, ENat.toNat_natCast, MvPowerSeries.isUnit_iff_constantCoeff, hcc]
    exact isUnit_iff_ne_zero.mpr hD
  have hW := hdiv.isWeierstrassDivisionAt_div_mod (mvPowerSeriesEquivPowerSeriesLast R K a Gg)
  refine ⟨(mvPowerSeriesEquivPowerSeriesLast R K a).symm (hdiv.div (mvPowerSeriesEquivPowerSeriesLast R K a Gg)),
    (mvPowerSeriesEquivPowerSeriesLast R K a).symm (hdiv.mod (mvPowerSeriesEquivPowerSeriesLast R K a Gg) : PowerSeries _), ?_, ?_⟩
  · apply (mvPowerSeriesEquivPowerSeriesLast R K a).injective
    rw [map_add, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    conv_lhs => rw [hW.eq_mul_add]
    ring
  · intro p hp
    have hdeg := hW.degree_lt
    rw [hord, ENat.toNat_natCast] at hdeg
    rw [coeff_eq_coeff_mvPowerSeriesEquivPowerSeriesLast, AlgEquiv.apply_symm_apply, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by exact_mod_cast hp)), map_zero]

lemma coeff_mapCoeffField {a : ℕ} (H : MvPowerSeries (Fin a) F₁) (m : Fin a →₀ ℕ) :
    coeff m (mapCoeffField F₁ H) = ((coeff m H : F₁) : Ω) := by
  simp [mapCoeffField, MvPowerSeries.coeff_map]

lemma coeff_inr_eq_coeff_of_reducesTo_substPoint (hF : IsCoefficientField F₁) {k a : ℕ} (y : Fin k → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (G : MvPowerSeries (Fin k ⊕ Fin a) F₁) (H : MvPowerSeries (Fin a) F₁)
    (hred : ReducesTo F₁ (substPoint F₁ y G) H) (m : Fin a →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, m)) G = coeff m H := by
  obtain ⟨ρ, h0, h1, hle⟩ := exists_norm_le_lt_one y hy
  apply eq_of_norm_sub_lt_one hF
  have ha := norm_coeff_substPoint_sub_le hF y hy h0 h1.le hle G m
  have hb := hred m
  rw [coeff_mapCoeffField] at hb
  calc ‖((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, m)) G : F₁) : Ω) - ((coeff m H : F₁) : Ω)‖
      = ‖(coeff m (substPoint F₁ y G) - ((coeff m H : F₁) : Ω)) +
          -(coeff m (substPoint F₁ y G) - ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, m)) G : F₁) : Ω))‖ := by
        ring_nf
    _ ≤ max ‖coeff m (substPoint F₁ y G) - ((coeff m H : F₁) : Ω)‖
          ‖-(coeff m (substPoint F₁ y G) - ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, m)) G : F₁) : Ω))‖ :=
        IsUltrametricDist.norm_add_le_max _ _
    _ < 1 := max_lt hb (by rw [norm_neg]; exact lt_of_le_of_lt ha h1)

theorem weierstrassDivisionExists (hF : IsCoefficientField F₁) : WeierstrassDivisionExists F₁ := by
  intro a f g H D hf hg hred hreg
  obtain ⟨k, y, Gf, hy, rfl⟩ := hf
  obtain ⟨k', y', Gg, hy', rfl⟩ := hg
  have hY : ∀ i, ‖(Fin.append y y' : Fin (k + k') → Ω) i‖ < 1 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hy i
    · simpa using hy' i
  have hf' : substPoint F₁ y Gf = substPoint F₁ (Fin.append y y')
      (rename (Function.Embedding.sumMap (Fin.castAddEmb k') (Function.Embedding.refl _)) Gf) := by
    rw [substPoint_rename hF _ _ hY]
    congr 1
    funext i
    simp
  have hg' : substPoint F₁ y' Gg = substPoint F₁ (Fin.append y y')
      (rename (Function.Embedding.sumMap (Fin.natAddEmb k) (Function.Embedding.refl _)) Gg) := by
    rw [substPoint_rename hF _ _ hY]
    congr 1
    funext i
    simp
  rw [hf'] at hred ⊢
  rw [hg']
  have hG0 := coeff_inr_eq_coeff_of_reducesTo_substPoint hF _ hY _ H hred
  obtain ⟨Q, R, hQR, hR⟩ := exists_weierstrass_division
    (rename (Function.Embedding.sumMap (Fin.castAddEmb k') (Function.Embedding.refl _)) Gf)
    (rename (Function.Embedding.sumMap (Fin.natAddEmb k) (Function.Embedding.refl _)) Gg) D
    (by rw [hG0]; exact hreg.1) (fun j hj => by rw [hG0]; exact hreg.2 j hj)
  refine ⟨substPoint F₁ (Fin.append y y') Q, substPoint F₁ (Fin.append y y') R, ⟨_, _, Q, hY, rfl⟩,
    ⟨_, _, R, hY, rfl⟩, ?_, ?_⟩
  · intro m hm
    rw [coeff_substPoint]
    have h0 : ∀ n, coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) R = 0 :=
      fun n => hR _ (by simpa using hm)
    refine (tsum_congr (fun n => ?_)).trans tsum_zero
    rw [h0, ZeroMemClass.coe_zero, zero_mul]
  · rw [hQR, substPoint_add hF _ hY, substPoint_mul hF _ hY]

def totalDegreeExceptLast {a : ℕ} (m : Fin (a + 1) →₀ ℕ) : ℕ := ∑ i : Fin a, m i.castSucc

lemma totalDegreeExceptLast_add {a : ℕ} (m m' : Fin (a + 1) →₀ ℕ) : totalDegreeExceptLast (m + m') = totalDegreeExceptLast m + totalDegreeExceptLast m' := by
  simp [totalDegreeExceptLast, Finset.sum_add_distrib]

lemma totalDegreeExceptLast_single_last {a : ℕ} (l : ℕ) : totalDegreeExceptLast (Finsupp.single (Fin.last a) l) = 0 :=
  Finset.sum_eq_zero (fun i _ => by
    rw [Finsupp.single_apply, if_neg (Fin.castSucc_lt_last i).ne'])

lemma eq_single_last_of_totalDegreeExceptLast_eq_zero {a : ℕ} (v : Fin (a + 1) →₀ ℕ) (h : totalDegreeExceptLast v = 0) :
    v = Finsupp.single (Fin.last a) (v (Fin.last a)) := by
  ext t
  refine Fin.lastCases ?_ (fun i => ?_) t
  · simp
  · rw [Finsupp.single_apply, if_neg (Fin.castSucc_lt_last i).ne']
    exact Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ _)

lemma norm_coeff_le_of_norm_coeff_mul_add_le (hF : IsCoefficientField F₁) {a D : ℕ} (Q r : MvPowerSeries (Fin (a + 1)) Ω)
    (H : MvPowerSeries (Fin (a + 1)) F₁) (hreg : IsRegularInLastVar H D) (hr : DegreeLtInLastVar r D) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ m, ‖coeff m (Q * mapCoeffField F₁ H + r)‖ ≤ s) : ∀ m, ‖coeff m Q‖ ≤ s := by
  classical
  suffices hsuff : ∀ N j (m : Fin (a + 1) →₀ ℕ), totalDegreeExceptLast m = N → m (Fin.last a) = j → ‖coeff m Q‖ ≤ s from
    fun m => hsuff _ _ m rfl rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
  intro m htm hmj
  have hM := h (m + Finsupp.single (Fin.last a) D)
  rw [map_add, hr _ (by simp), add_zero, coeff_mul] at hM
  have hmem : (m, Finsupp.single (Fin.last a) D) ∈
      Finset.HasAntidiagonal.antidiagonal (m + Finsupp.single (Fin.last a) D) := by simp
  rw [← Finset.add_sum_erase _ _ hmem] at hM
  have hrest : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (m + Finsupp.single (Fin.last a) D)).erase
      (m, Finsupp.single (Fin.last a) D), coeff x.1 Q * coeff x.2 (mapCoeffField F₁ H)‖ ≤ s := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hs
    intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_mapCoeffField, norm_mul]
    by_cases hH : coeff x.2 H = 0
    · simp [hH, hs]
    have hQ : ‖coeff x.1 Q‖ ≤ s := by
      by_cases htv : totalDegreeExceptLast x.2 = 0
      · have hv := eq_single_last_of_totalDegreeExceptLast_eq_zero x.2 htv
        have hlD : D ≤ x.2 (Fin.last a) := by
          by_contra hlt
          push Not at hlt
          exact hH (hv ▸ hreg.2 _ hlt)
        have htu : totalDegreeExceptLast x.1 = N := by
          have := congrArg totalDegreeExceptLast hx
          rw [totalDegreeExceptLast_add, totalDegreeExceptLast_add, htv, totalDegreeExceptLast_single_last] at this
          omega
        have hlast : x.1 (Fin.last a) + x.2 (Fin.last a) = j + D := by
          have := congrArg (fun p : Fin (a + 1) →₀ ℕ => p (Fin.last a)) hx
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at this
          omega
        rcases hlD.lt_or_eq with hlt | heq
        · exact ihj (x.1 (Fin.last a)) (by omega) x.1 htu rfl
        · exfalso
          apply hne
          have hv' : x.2 = Finsupp.single (Fin.last a) D := by rw [hv, ← heq]
          have hu : x.1 = m := by
            have := hx
            rw [hv'] at this
            exact add_right_cancel this
          exact Prod.ext hu hv'
      · have htu : totalDegreeExceptLast x.1 < N := by
          have := congrArg totalDegreeExceptLast hx
          rw [totalDegreeExceptLast_add, totalDegreeExceptLast_add, totalDegreeExceptLast_single_last] at this
          omega
        exact ihN _ htu _ x.1 rfl rfl
    calc ‖coeff x.1 Q‖ * ‖((coeff x.2 H : F₁) : Ω)‖ ≤ s * 1 :=
          mul_le_mul hQ (norm_le_one_of_isCoefficientField hF _) (norm_nonneg _) hs
      _ = s := mul_one s
  have hne0 : ((coeff (Finsupp.single (Fin.last a) D) H : F₁) : Ω) ≠ 0 := by
    intro h0
    exact hreg.1 (by exact_mod_cast h0)
  have hCoeffNormEq : ‖coeff m Q‖ = ‖coeff m Q * coeff (Finsupp.single (Fin.last a) D) (mapCoeffField F₁ H)‖ := by
    rw [norm_mul, coeff_mapCoeffField, hF.1 _ (coeff (Finsupp.single (Fin.last a) D) H).2 hne0, mul_one]
  rw [hCoeffNormEq]
  set A := coeff m Q * coeff (Finsupp.single (Fin.last a) D) (mapCoeffField F₁ H)
  set B := ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (m + Finsupp.single (Fin.last a) D)).erase
      (m, Finsupp.single (Fin.last a) D), coeff x.1 Q * coeff x.2 (mapCoeffField F₁ H)
  calc ‖A‖ = ‖(A + B) + -B‖ := by rw [add_neg_cancel_right]
    _ ≤ max ‖A + B‖ ‖-B‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ s := max_le hM (by rwa [norm_neg])

theorem weierstrassDivisionUnique (hF : IsCoefficientField F₁) : WeierstrassDivisionUnique F₁ := by
  intro a f q r H D hf hred hreg hq _hr hdeg heq
  obtain ⟨k, y, G, hy, rfl⟩ := hf
  obtain ⟨c, q0, ⟨k', y', G', hy', rfl⟩, rfl⟩ := hq
  obtain ⟨ρ, h0, h1, hle⟩ := exists_norm_le_lt_one y hy
  have hG0 := coeff_inr_eq_coeff_of_reducesTo_substPoint hF y hy G H hred
  have hgap : ∀ m, ‖coeff m (substPoint F₁ y G - mapCoeffField F₁ H)‖ ≤ ρ := by
    intro m
    rw [map_sub, coeff_mapCoeffField, ← hG0]
    exact norm_coeff_substPoint_sub_le hF y hy h0 h1.le hle G m
  have hqb : ∀ m, ‖coeff m (c • substPoint F₁ y' G')‖ ≤ ‖c‖ := by
    intro m
    rw [map_smul, smul_eq_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_coeff_substPoint_le_one hF y' hy' G' m)
  have hiter : ∀ n m, ‖coeff m (c • substPoint F₁ y' G')‖ ≤ ‖c‖ * ρ ^ n := by
    intro n
    induction n with
    | zero => simpa using hqb
    | succ n ih =>
      apply norm_coeff_le_of_norm_coeff_mul_add_le hF _ r H hreg hdeg (by positivity)
      intro m
      have hrw : c • substPoint F₁ y' G' * mapCoeffField F₁ H + r =
          -((c • substPoint F₁ y' G') * (substPoint F₁ y G - mapCoeffField F₁ H)) := by
        linear_combination heq
      rw [hrw, map_neg, norm_neg, coeff_mul]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro x _
      rw [norm_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul (ih x.1) (hgap x.2) (norm_nonneg _) (by positivity)
  have hq0 : c • substPoint F₁ y' G' = 0 := by
    ext m
    rw [map_zero]
    apply norm_le_zero_iff.mp
    have ht : Tendsto (fun n : ℕ => ‖c‖ * ρ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul ‖c‖
    exact ge_of_tendsto' ht (fun n => hiter n m)
  refine ⟨hq0, ?_⟩
  rw [hq0, zero_mul, zero_add] at heq
  exact heq

end SubstSeries.WeierstrassDivision

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {F₁ : Subfield Ω}

theorem weierstrassDivisionExists (hF : IsCoefficientField F₁) : WeierstrassDivisionExists F₁ := Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.WeierstrassDivision.weierstrassDivisionExists hF

theorem weierstrassDivisionUnique (hF : IsCoefficientField F₁) : WeierstrassDivisionUnique F₁ := Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.WeierstrassDivision.weierstrassDivisionUnique hF

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
