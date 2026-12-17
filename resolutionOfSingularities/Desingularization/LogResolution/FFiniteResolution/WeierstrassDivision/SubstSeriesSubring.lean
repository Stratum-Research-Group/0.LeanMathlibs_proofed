import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesProperties
universe u

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
namespace SubstSeries

open scoped BigOperators

section
variable {Ω : Type u} [NontriviallyNormedField Ω]

noncomputable def substInl (F₁ : Subfield Ω) {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω)
    (G : MvPowerSeries (ι ⊕ Fin a) F₁) : MvPowerSeries (Fin a) Ω :=
  fun m => ∑' n : ι →₀ ℕ,
    ((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G : F₁) : Ω) * ∏ i, y i ^ n i

theorem substPoint_eq_substInl (F₁ : Subfield Ω) {k a : ℕ} (y : Fin k → Ω) (G : MvPowerSeries (Fin k ⊕ Fin a) F₁) :
    substPoint F₁ y G = substInl F₁ y G := rfl

theorem coeff_substInl (F₁ : Subfield Ω) {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω)
    (G : MvPowerSeries (ι ⊕ Fin a) F₁) (m : Fin a →₀ ℕ) :
    MvPowerSeries.coeff m (substInl F₁ y G) = ∑' n : ι →₀ ℕ,
    ((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G : F₁) : Ω) * ∏ i, y i ^ n i := rfl

theorem summable_prod_pow {ι : Type*} [Fintype ι] (r : ι → ℝ) (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i < 1) :
    Summable (fun n : ι →₀ ℕ => ∏ i, r i ^ n i) := by
  classical
  refine summable_of_sum_le (c := ∏ i, (1 - r i)⁻¹) (fun n => Finset.prod_nonneg fun i _ => pow_nonneg (h0 i) _) ?_
  intro s
  set N : ℕ := s.sup (fun n => n.sum fun _ k => k)
  have hsub : s ⊆ (Fintype.piFinset fun _ : ι => Finset.range (N + 1)).map
      (Finsupp.equivFunOnFinite.symm.toEmbedding) := by
    intro n hn
    simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range, Equiv.coe_toEmbedding]
    refine ⟨n, fun i => ?_, by simp⟩
    have h1 : n i ≤ n.sum fun _ k => k := by
      by_cases hi : i ∈ n.support
      · exact Finset.single_le_sum (f := fun j => n j) (fun _ _ => Nat.zero_le _) hi
      · simp [Finsupp.notMem_support_iff.mp hi]
    have h2 : (n.sum fun _ k => k) ≤ N := Finset.le_sup (f := fun n : ι →₀ ℕ => n.sum fun _ k => k) hn
    change n i < N + 1; omega
  calc ∑ n ∈ s, ∏ i, r i ^ n i ≤ ∑ n ∈ (Fintype.piFinset fun _ : ι => Finset.range (N + 1)).map
        (Finsupp.equivFunOnFinite.symm.toEmbedding), ∏ i, r i ^ n i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => Finset.prod_nonneg fun i _ => pow_nonneg (h0 i) _)
    _ = ∑ f ∈ Fintype.piFinset fun _ : ι => Finset.range (N + 1), ∏ i, r i ^ f i := by
        rw [Finset.sum_map]; rfl
    _ = ∏ i, ∑ j ∈ Finset.range (N + 1), r i ^ j := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i, (1 - r i)⁻¹ := by
        refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => pow_nonneg (h0 i) _) fun i _ => ?_
        rw [← tsum_geometric_of_lt_one (h0 i) (h1 i)]
        exact Summable.sum_le_tsum _ (fun j _ => pow_nonneg (h0 i) _) (summable_geometric_of_lt_one (h0 i) (h1 i))

end

section
variable {Ω : Type u} [NontriviallyNormedField Ω] {F₁ : Subfield Ω}

theorem norm_coe_le_one_of_isCoefficientField (hF : IsCoefficientField F₁) (c : F₁) : ‖(c : Ω)‖ ≤ 1 := by
  by_cases h : (c : Ω) = 0
  · simp [h]
  · exact (hF.1 c c.2 h).le

theorem norm_coe_mul_prod_pow_le (hF : IsCoefficientField F₁) {ι : Type*} [Fintype ι] (y : ι → Ω) (c : F₁) (n : ι →₀ ℕ) :
    ‖(c : Ω) * ∏ i, y i ^ n i‖ ≤ ∏ i, ‖y i‖ ^ n i := by
  rw [norm_mul, norm_prod]; simp only [norm_pow]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => pow_nonneg (norm_nonneg _) _) (norm_coe_le_one_of_isCoefficientField hF c)

theorem summable_norm_coe_mul_prod_pow (hF : IsCoefficientField F₁) {ι : Type*} [Fintype ι] (y : ι → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (c : (ι →₀ ℕ) → F₁) : Summable (fun n => ‖(c n : Ω) * ∏ i, y i ^ n i‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_coe_mul_prod_pow_le hF y (c n) n)
    (summable_prod_pow _ (fun _ => norm_nonneg _) hy)

variable [CompleteSpace Ω]

theorem summable_coe_mul_prod_pow (hF : IsCoefficientField F₁) {ι : Type*} [Fintype ι] (y : ι → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (c : (ι →₀ ℕ) → F₁) : Summable (fun n => (c n : Ω) * ∏ i, y i ^ n i) :=
  (summable_norm_coe_mul_prod_pow hF y hy c).of_norm

theorem substInl_add (hF : IsCoefficientField F₁) {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (G G' : MvPowerSeries (ι ⊕ Fin a) F₁) : substInl F₁ y (G + G') = substInl F₁ y G + substInl F₁ y G' := by
  ext m
  rw [map_add, coeff_substInl, coeff_substInl, coeff_substInl]
  simp only [map_add, Subfield.coe_add, add_mul]
  exact (summable_coe_mul_prod_pow hF y hy _).tsum_add (summable_coe_mul_prod_pow hF y hy _)

theorem substInl_neg {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω)
    (G : MvPowerSeries (ι ⊕ Fin a) F₁) : substInl F₁ y (-G) = - substInl F₁ y G := by
  ext m
  rw [map_neg, coeff_substInl, coeff_substInl]
  simp only [map_neg, Subfield.coe_neg, neg_mul]
  exact tsum_neg

theorem substInl_zero {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω) :
    substInl F₁ y (0 : MvPowerSeries (ι ⊕ Fin a) F₁) = 0 := by
  ext m
  rw [coeff_substInl]; simp

theorem sumFinsuppEquivProdFinsupp_symm_eq_zero_iff {α β : Type*} (n : α →₀ ℕ) (m : β →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m) = 0 ↔ n = 0 ∧ m = 0 := by
  rw [Equiv.symm_apply_eq]
  have : Finsupp.sumFinsuppEquivProdFinsupp (0 : α ⊕ β →₀ ℕ) = (0, 0) := by
    ext <;> simp [Finsupp.sumFinsuppEquivProdFinsupp]
  rw [this, Prod.mk.injEq]

theorem substInl_one {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω) :
    substInl F₁ y (1 : MvPowerSeries (ι ⊕ Fin a) F₁) = 1 := by
  classical
  ext m
  rw [coeff_substInl, tsum_eq_single 0]
  · simp only [MvPowerSeries.coeff_one, sumFinsuppEquivProdFinsupp_symm_eq_zero_iff, true_and, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, mul_one]
    split_ifs <;> simp
  · intro n hn
    rw [MvPowerSeries.coeff_one, if_neg (by rw [sumFinsuppEquivProdFinsupp_symm_eq_zero_iff]; tauto)]; simp

noncomputable def renameInl {ι κ : Type*} {a : ℕ} (e : ι ≃ κ) (G : MvPowerSeries (ι ⊕ Fin a) F₁) :
    MvPowerSeries (κ ⊕ Fin a) F₁ :=
  fun p => G (Finsupp.equivMapDomain (Equiv.sumCongr e.symm (Equiv.refl _)) p)

theorem substInl_renameInl {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ℕ} (e : ι ≃ κ) (y : ι → Ω)
    (G : MvPowerSeries (ι ⊕ Fin a) F₁) : substInl F₁ (y ∘ e.symm) (renameInl e G) = substInl F₁ y G := by
  ext m
  rw [coeff_substInl, coeff_substInl, ← (Finsupp.equivCongrLeft e).tsum_eq]
  congr 1; ext n
  congr 1
  · simp only [MvPowerSeries.coeff_apply, renameInl]
    congr 3
    ext (i | i) <;> simp [Finsupp.equivMapDomain_apply, Finsupp.equivCongrLeft_apply]
  · rw [← e.symm.prod_comp]
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]

theorem memIntegralSubstSeries_substInl {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (G : MvPowerSeries (ι ⊕ Fin a) F₁) : MemIntegralSubstSeries F₁ (substInl F₁ y G) := by
  refine ⟨Fintype.card ι, y ∘ (Fintype.equivFin ι).symm, renameInl (Fintype.equivFin ι) G, fun i => hy _, ?_⟩
  rw [substPoint_eq_substInl, substInl_renameInl]

end

end SubstSeries
end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
namespace SubstSeries

section
variable {Ω : Type u} [NontriviallyNormedField Ω] {F₁ : Subfield Ω}

noncomputable def mulDisjointInl {ι ι' : Type*} {a : ℕ} (G : MvPowerSeries (ι ⊕ Fin a) F₁)
    (G' : MvPowerSeries (ι' ⊕ Fin a) F₁) : MvPowerSeries ((ι ⊕ ι') ⊕ Fin a) F₁ := fun p =>
  ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.sumFinsuppEquivProdFinsupp p).2,
    MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm ((Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp p).1).1, q.1)) G *
    MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm ((Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp p).1).2, q.2)) G'

variable [CompleteSpace Ω]

theorem tsum_sum_mul_eq_sum_tsum_mul_tsum {α β γ : Type*} (s : Finset γ) (A : γ → α → Ω) (B : γ → β → Ω)
    (hA : ∀ q, Summable fun n => ‖A q n‖) (hB : ∀ q, Summable fun n => ‖B q n‖) :
    ∑' x : α × β, ∑ q ∈ s, A q x.1 * B q x.2 = ∑ q ∈ s, (∑' n, A q n) * ∑' n, B q n := by
  rw [Summable.tsum_finsetSum (fun q _ => summable_mul_of_summable_norm (hA q) (hB q))]
  exact Finset.sum_congr rfl fun q _ => (tsum_mul_tsum_of_summable_norm (hA q) (hB q)).symm

theorem substInl_mulDisjointInl (hF : IsCoefficientField F₁) {ι ι' : Type*} [Fintype ι] [Fintype ι'] {a : ℕ} (y : ι → Ω) (y' : ι' → Ω)
    (hy : ∀ i, ‖y i‖ < 1) (hy' : ∀ i, ‖y' i‖ < 1)
    (G : MvPowerSeries (ι ⊕ Fin a) F₁) (G' : MvPowerSeries (ι' ⊕ Fin a) F₁) :
    substInl F₁ (Sum.elim y y') (mulDisjointInl G G') = substInl F₁ y G * substInl F₁ y' G' := by
  ext m
  rw [MvPowerSeries.coeff_mul, coeff_substInl]
  simp only [coeff_substInl]
  rw [← Finsupp.sumFinsuppEquivProdFinsupp.symm.tsum_eq]
  have key : ∀ x : (ι →₀ ℕ) × (ι' →₀ ℕ),
      ((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (Finsupp.sumFinsuppEquivProdFinsupp.symm x, m)) (mulDisjointInl G G') : F₁) : Ω) *
        ∏ j, Sum.elim y y' j ^ (Finsupp.sumFinsuppEquivProdFinsupp.symm x) j
      = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m,
        (((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1, q.1)) G : F₁) : Ω) * ∏ i, y i ^ x.1 i) *
        (((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (x.2, q.2)) G' : F₁) : Ω) * ∏ i, y' i ^ x.2 i) := by
    intro x
    rw [MvPowerSeries.coeff_apply, mulDisjointInl]
    simp only [Equiv.apply_symm_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  simp_rw [key]
  refine (tsum_sum_mul_eq_sum_tsum_mul_tsum (Finset.HasAntidiagonal.antidiagonal m)
    (fun q n => ((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, q.1)) G : F₁) : Ω) * ∏ i, y i ^ n i)
    (fun q n => ((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, q.2)) G' : F₁) : Ω) * ∏ i, y' i ^ n i)
    ?_ ?_).trans ?_
  · exact fun q => summable_norm_coe_mul_prod_pow hF y hy _
  · exact fun q => summable_norm_coe_mul_prod_pow hF y' hy' _
  · rfl

theorem norm_sum_elim_lt_one {ι ι' : Type*} (y : ι → Ω) (y' : ι' → Ω) (hy : ∀ i, ‖y i‖ < 1) (hy' : ∀ i, ‖y' i‖ < 1) :
    ∀ j, ‖Sum.elim y y' j‖ < 1 := by
  rintro (i | i)
  · exact hy i
  · exact hy' i

theorem memIntegralSubstSeries_mul (hF : IsCoefficientField F₁) {a : ℕ} {f g : MvPowerSeries (Fin a) Ω}
    (hf : MemIntegralSubstSeries F₁ f) (hg : MemIntegralSubstSeries F₁ g) : MemIntegralSubstSeries F₁ (f * g) := by
  obtain ⟨k, y, G, hy, rfl⟩ := hf
  obtain ⟨k', y', G', hy', rfl⟩ := hg
  rw [substPoint_eq_substInl, substPoint_eq_substInl, ← substInl_mulDisjointInl hF y y' hy hy']
  exact memIntegralSubstSeries_substInl _ (norm_sum_elim_lt_one y y' hy hy') _

theorem memIntegralSubstSeries_add (hF : IsCoefficientField F₁) {a : ℕ} {f g : MvPowerSeries (Fin a) Ω}
    (hf : MemIntegralSubstSeries F₁ f) (hg : MemIntegralSubstSeries F₁ g) : MemIntegralSubstSeries F₁ (f + g) := by
  obtain ⟨k, y, G, hy, rfl⟩ := hf
  obtain ⟨k', y', G', hy', rfl⟩ := hg
  have e : substInl F₁ y G + substInl F₁ y' G' = substInl F₁ (Sum.elim y y') (mulDisjointInl G 1 + mulDisjointInl 1 G') := by
    rw [substInl_add hF _ (norm_sum_elim_lt_one y y' hy hy'), substInl_mulDisjointInl hF y y' hy hy', substInl_mulDisjointInl hF y y' hy hy', substInl_one, substInl_one,
      mul_one, one_mul]
  rw [substPoint_eq_substInl, substPoint_eq_substInl, e]
  exact memIntegralSubstSeries_substInl _ (norm_sum_elim_lt_one y y' hy hy') _

theorem memIntegralSubstSeries_neg {a : ℕ} {f : MvPowerSeries (Fin a) Ω} (hf : MemIntegralSubstSeries F₁ f) : MemIntegralSubstSeries F₁ (-f) := by
  obtain ⟨k, y, G, hy, rfl⟩ := hf
  exact ⟨k, y, -G, hy, by rw [substPoint_eq_substInl, substPoint_eq_substInl, substInl_neg]⟩

theorem memIntegralSubstSeries_one {a : ℕ} : MemIntegralSubstSeries F₁ (1 : MvPowerSeries (Fin a) Ω) :=
  ⟨0, Fin.elim0, 1, fun i => i.elim0, by rw [substPoint_eq_substInl, substInl_one]⟩

theorem memIntegralSubstSeries_zero {a : ℕ} : MemIntegralSubstSeries F₁ (0 : MvPowerSeries (Fin a) Ω) :=
  ⟨0, Fin.elim0, 0, fun i => i.elim0, by rw [substPoint_eq_substInl, substInl_zero]⟩

end

section
variable {Ω : Type u} [NontriviallyNormedField Ω] {F₁ : Subfield Ω}

theorem sumFinsuppEquivProdFinsupp_single_inl {ι β : Type*} (i : ι) (k : ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl i) k : ι ⊕ β →₀ ℕ) = (Finsupp.single i k, 0) := by
  classical
  ext j
  · rw [Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.single_apply, Finsupp.single_apply]
    simp
  · rw [Finsupp.snd_sumFinsuppEquivProdFinsupp, Finsupp.single_apply]
    simp

theorem sumFinsuppEquivProdFinsupp_symm_eq_single_inl_iff {ι β : Type*} (i : ι) (n : ι →₀ ℕ) (m : β →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m) = Finsupp.single (Sum.inl i) 1 ↔
      n = Finsupp.single i 1 ∧ m = 0 := by
  rw [Equiv.symm_apply_eq, sumFinsuppEquivProdFinsupp_single_inl, Prod.mk.injEq]

theorem substInl_X_inl {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω) (i : ι) :
    substInl F₁ y (MvPowerSeries.X (Sum.inl i) : MvPowerSeries (ι ⊕ Fin a) F₁) = MvPowerSeries.C (y i) := by
  classical
  ext m
  rw [coeff_substInl, tsum_eq_single (Finsupp.single i 1)]
  · rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_C]
    have hp : ∏ j, y j ^ (Finsupp.single i 1 : ι →₀ ℕ) j = y i := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    rw [hp]
    by_cases hm : m = 0
    · rw [if_pos ((sumFinsuppEquivProdFinsupp_symm_eq_single_inl_iff i _ _).mpr ⟨rfl, hm⟩), if_pos hm]; simp
    · rw [if_neg (fun h => hm ((sumFinsuppEquivProdFinsupp_symm_eq_single_inl_iff i _ _).mp h).2), if_neg hm]; simp
  · intro n hn
    rw [MvPowerSeries.coeff_X, if_neg (fun h => hn ((sumFinsuppEquivProdFinsupp_symm_eq_single_inl_iff i _ _).mp h).1)]
    simp

noncomputable def extendEmptyInl {a : ℕ} (H : MvPowerSeries (Fin a) F₁) : MvPowerSeries (Fin 0 ⊕ Fin a) F₁ :=
  fun p => MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp p).2 H

theorem mapCoeffField_eq_substInl_extendEmptyInl {a : ℕ} (H : MvPowerSeries (Fin a) F₁) :
    mapCoeffField F₁ H = substInl F₁ (Fin.elim0 : Fin 0 → Ω) (extendEmptyInl H) := by
  ext m
  rw [coeff_substInl, tsum_eq_single 0]
  · rw [mapCoeffField, MvPowerSeries.coeff_map]
    simp only [MvPowerSeries.coeff_apply, extendEmptyInl, Equiv.apply_symm_apply]
    simp
  · intro n hn; exact absurd (Subsingleton.elim n 0) hn

variable [CompleteSpace Ω]

theorem memIntegralSubstSeries_mapCoeffField {a : ℕ} (H : MvPowerSeries (Fin a) F₁) : MemIntegralSubstSeries F₁ (mapCoeffField F₁ H) := by
  rw [mapCoeffField_eq_substInl_extendEmptyInl]; exact memIntegralSubstSeries_substInl _ (fun i => i.elim0) _

theorem memIntegralSubstSeries_C_of_norm_lt_one {a : ℕ} (w : Ω) (hw : ‖w‖ < 1) :
    MemIntegralSubstSeries F₁ (MvPowerSeries.C w : MvPowerSeries (Fin a) Ω) := by
  rw [← substInl_X_inl (F₁ := F₁) (a := a) (fun _ : Fin 1 => w) 0]
  exact memIntegralSubstSeries_substInl _ (fun _ => hw) _

theorem memIntegralSubstSeries_C_of_norm_le_one (hF : IsCoefficientField F₁) {a : ℕ} (c : Ω) (hc : ‖c‖ ≤ 1) :
    MemIntegralSubstSeries F₁ (MvPowerSeries.C c : MvPowerSeries (Fin a) Ω) := by
  obtain ⟨l, hl, hcl⟩ := hF.2 c hc
  have e : (MvPowerSeries.C c : MvPowerSeries (Fin a) Ω) =
      mapCoeffField F₁ (MvPowerSeries.C (⟨l, hl⟩ : F₁)) + MvPowerSeries.C (c - l) := by
    rw [mapCoeffField, MvPowerSeries.map_C, ← map_add]; simp
  rw [e]
  exact memIntegralSubstSeries_add hF (memIntegralSubstSeries_mapCoeffField _) (memIntegralSubstSeries_C_of_norm_lt_one _ hcl)

theorem memIntegralSubstSeries_smul (hF : IsCoefficientField F₁) {a : ℕ} (u : Ω) (hu : ‖u‖ ≤ 1) {g : MvPowerSeries (Fin a) Ω}
    (hg : MemIntegralSubstSeries F₁ g) : MemIntegralSubstSeries F₁ (u • g) := by
  rw [MvPowerSeries.smul_eq_C_mul]; exact memIntegralSubstSeries_mul hF (memIntegralSubstSeries_C_of_norm_le_one hF u hu) hg

theorem memSubstSeries_add (hF : IsCoefficientField F₁) {a : ℕ} {f g : MvPowerSeries (Fin a) Ω}
    (hf : MemSubstSeries F₁ f) (hg : MemSubstSeries F₁ g) : MemSubstSeries F₁ (f + g) := by
  have main : ∀ (c d : Ω) (f' g' : MvPowerSeries (Fin a) Ω), MemIntegralSubstSeries F₁ f' → MemIntegralSubstSeries F₁ g' → ‖d‖ ≤ ‖c‖ →
      MemSubstSeries F₁ (c • f' + d • g') := by
    intro c d f' g' hf' hg' h
    by_cases hc : c = 0
    · have hd : d = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hc] using h) (norm_nonneg _))
      exact ⟨0, 0, memIntegralSubstSeries_zero, by simp [hc, hd]⟩
    · refine ⟨c, f' + (d / c) • g', memIntegralSubstSeries_add hF hf' (memIntegralSubstSeries_smul hF _ ?_ hg'), ?_⟩
      · rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
      · rw [smul_add, smul_smul, mul_div_cancel₀ _ hc]
  obtain ⟨c, f', hf', rfl⟩ := hf
  obtain ⟨d, g', hg', rfl⟩ := hg
  rcases le_total ‖d‖ ‖c‖ with h | h
  · exact main c d f' g' hf' hg' h
  · rw [add_comm]; exact main d c g' f' hg' hf' h

theorem memSubstSeries_mul (hF : IsCoefficientField F₁) {a : ℕ} {f g : MvPowerSeries (Fin a) Ω}
    (hf : MemSubstSeries F₁ f) (hg : MemSubstSeries F₁ g) : MemSubstSeries F₁ (f * g) := by
  obtain ⟨c, f', hf', rfl⟩ := hf
  obtain ⟨d, g', hg', rfl⟩ := hg
  exact ⟨c * d, f' * g', memIntegralSubstSeries_mul hF hf' hg', by rw [smul_mul_smul_comm]⟩

theorem memSubstSeries_neg {a : ℕ} {f : MvPowerSeries (Fin a) Ω} (hf : MemSubstSeries F₁ f) : MemSubstSeries F₁ (-f) := by
  obtain ⟨c, f', hf', rfl⟩ := hf
  exact ⟨-c, f', hf', by rw [neg_smul]⟩

end

end SubstSeries

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries in
theorem substSeriesIsSubring_of_isCoefficientField {Ω : Type u} [NontriviallyNormedField Ω] [CompleteSpace Ω] {F₁ : Subfield Ω}
    (hF : IsCoefficientField F₁) : SubstSeriesIsSubring F₁ := fun _ =>
  ⟨⟨memIntegralSubstSeries_one, memIntegralSubstSeries_zero, fun _ _ hf hg => ⟨memIntegralSubstSeries_add hF hf hg, memIntegralSubstSeries_mul hF hf hg⟩, fun _ hf => memIntegralSubstSeries_neg hf⟩,
   ⟨⟨1, 1, memIntegralSubstSeries_one, by rw [one_smul]⟩, ⟨0, 0, memIntegralSubstSeries_zero, by rw [zero_smul]⟩,
    fun _ _ hf hg => ⟨memSubstSeries_add hF hf hg, memSubstSeries_mul hF hf hg⟩, fun _ hf => memSubstSeries_neg hf⟩⟩

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries in
theorem containsConstantsAndVariables_of_isCoefficientField {Ω : Type u} [NontriviallyNormedField Ω] [CompleteSpace Ω] {F₁ : Subfield Ω}
    (hF : IsCoefficientField F₁) : ContainsConstantsAndVariables F₁ := fun _ =>
  ⟨fun c hc => memIntegralSubstSeries_C_of_norm_le_one hF c hc, fun H => memIntegralSubstSeries_mapCoeffField H, fun i => by
    rw [← MvPowerSeries.map_X (F₁.subtype) i]; exact memIntegralSubstSeries_mapCoeffField (MvPowerSeries.X i)⟩

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
namespace SubstSeries

theorem tsum_finsupp_prod_eq_prod_sum_range {R : Type*} [CommSemiring R] [TopologicalSpace R] [T2Space R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℕ → R) (N : ι → ℕ)
    (hg : ∀ i j, N i < j → g i j = 0) :
    ∑' n : ι →₀ ℕ, ∏ i, g i (n i) = ∏ i, ∑ j ∈ Finset.range (N i + 1), g i j := by
  rw [Finset.prod_univ_sum, ← (Finsupp.equivFunOnFinite (α := ι) (M := ℕ)).symm.tsum_eq]
  rw [tsum_eq_sum (s := Fintype.piFinset fun i => Finset.range (N i + 1))]
  · exact Finset.sum_congr rfl fun f _ => rfl
  · intro f hf
    simp only [Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hf
    obtain ⟨i, hi⟩ := hf
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hg i _ (by change N i < f i; omega))

section
variable {Ω : Type u} [NontriviallyNormedField Ω] {F₁ : Subfield Ω}

theorem memIntegralSubstSeries_scale_mapCoeffField [CompleteSpace Ω] (hF : IsCoefficientField F₁) {a : ℕ} (H : MvPowerSeries (Fin a) F₁)
    (lam : Fin a → Ω) (hl : ∀ i, ‖lam i‖ ≤ 1) :
    MemIntegralSubstSeries F₁ (fun m => MvPowerSeries.coeff m (mapCoeffField F₁ H) * ∏ i, lam i ^ m i : MvPowerSeries (Fin a) Ω) := by
  classical
  choose c hc hcl using fun i => hF.2 (lam i) (hl i)
  let u : Fin a → Ω := fun i => lam i - c i
  let G : MvPowerSeries (Fin a ⊕ Fin a) F₁ := fun p =>
    MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp p).2 H *
      ∏ i, ((((Finsupp.sumFinsuppEquivProdFinsupp p).2 i).choose ((Finsupp.sumFinsuppEquivProdFinsupp p).1 i) : F₁) *
        (⟨c i, hc i⟩ : F₁) ^ ((Finsupp.sumFinsuppEquivProdFinsupp p).2 i - (Finsupp.sumFinsuppEquivProdFinsupp p).1 i))
  have key : ∀ m : Fin a →₀ ℕ, ∑' n : Fin a →₀ ℕ,
      ∏ i, (((m i).choose (n i) : Ω) * c i ^ (m i - n i) * u i ^ n i) = ∏ i, lam i ^ m i := by
    intro m
    rw [tsum_finsupp_prod_eq_prod_sum_range (fun i j => ((m i).choose j : Ω) * c i ^ (m i - j) * u i ^ j) m
      (fun i j hj => by simp [Nat.choose_eq_zero_of_lt hj])]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : lam i = u i + c i := by simp [u]
    rw [this, add_pow]
    exact Finset.sum_congr rfl fun j _ => by ring
  suffices e : (fun m => MvPowerSeries.coeff m (mapCoeffField F₁ H) * ∏ i, lam i ^ m i : MvPowerSeries (Fin a) Ω) = substInl F₁ u G by
    rw [e]; exact memIntegralSubstSeries_substInl u hcl G
  refine MvPowerSeries.ext fun m => ?_
  rw [coeff_substInl]
  change MvPowerSeries.coeff m (mapCoeffField F₁ H) * ∏ i, lam i ^ m i = _
  rw [← key m, ← tsum_mul_left]
  congr 1; ext n
  rw [show MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G = MvPowerSeries.coeff m H *
      ∏ i, (((m i).choose (n i) : F₁) * (⟨c i, hc i⟩ : F₁) ^ (m i - n i)) by
    change G _ = _; simp only [G, Equiv.apply_symm_apply]]
  rw [mapCoeffField, MvPowerSeries.coeff_map]
  push_cast
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  rfl

end

section
variable {Ω : Type u} [NontriviallyNormedField Ω] {F₁ : Subfield Ω}

noncomputable def taylorShift {a : ℕ} (z : Fin a → Ω) (f : MvPowerSeries (Fin a) Ω) : MvPowerSeries (Fin a) Ω :=
  fun m => ∑' n : Fin a →₀ ℕ,
    MvPowerSeries.coeff (m + n) f * ((∏ i, ((m i + n i).choose (m i) : Ω)) * ∏ i, z i ^ n i)

theorem coeff_taylorShift {a : ℕ} (z : Fin a → Ω) (f : MvPowerSeries (Fin a) Ω) (m : Fin a →₀ ℕ) :
    MvPowerSeries.coeff m (taylorShift z f) = ∑' n : Fin a →₀ ℕ,
    MvPowerSeries.coeff (m + n) f * ((∏ i, ((m i + n i).choose (m i) : Ω)) * ∏ i, z i ^ n i) := rfl

noncomputable def taylorShiftSeries {ι : Type*} {a : ℕ} (G : MvPowerSeries (ι ⊕ Fin a) F₁) :
    MvPowerSeries ((ι ⊕ Fin a) ⊕ Fin a) F₁ := fun p =>
  MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm
    ((Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp p).1).1,
      (Finsupp.sumFinsuppEquivProdFinsupp p).2 +
        (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp p).1).2)) G *
    ∏ i, ((((Finsupp.sumFinsuppEquivProdFinsupp p).2 i +
      (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp p).1).2 i).choose
        ((Finsupp.sumFinsuppEquivProdFinsupp p).2 i) : F₁))

theorem coeff_taylorShiftSeries {ι : Type*} {a : ℕ} (G : MvPowerSeries (ι ⊕ Fin a) F₁) (k : ι →₀ ℕ) (n m : Fin a →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (Finsupp.sumFinsuppEquivProdFinsupp.symm (k, n), m))
      (taylorShiftSeries G) = MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (k, m + n)) G *
        ∏ i, ((m i + n i).choose (m i) : F₁) := by
  change taylorShiftSeries G _ = _
  simp only [taylorShiftSeries, Equiv.apply_symm_apply]

theorem norm_prod_choose_le_one [IsUltrametricDist Ω] {a : ℕ} (m n : Fin a →₀ ℕ) :
    ‖∏ i, ((m i + n i).choose (m i) : Ω)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => IsUltrametricDist.norm_natCast_le_one Ω _

theorem norm_prod_pow {a : ℕ} (z : Fin a → Ω) (n : Fin a →₀ ℕ) : ‖∏ i, z i ^ n i‖ = ∏ i, ‖z i‖ ^ n i := by
  rw [norm_prod]; simp [norm_pow]

theorem prod_pow_nonneg {ι : Type*} [Fintype ι] (r : ι → ℝ) (h : ∀ i, 0 ≤ r i) (n : ι →₀ ℕ) : 0 ≤ ∏ i, r i ^ n i :=
  Finset.prod_nonneg fun i _ => pow_nonneg (h i) _

variable [CompleteSpace Ω]

theorem taylorShift_substInl [IsUltrametricDist Ω] (hF : IsCoefficientField F₁) {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω)
    (hy : ∀ i, ‖y i‖ < 1) (z : Fin a → Ω) (hz : ∀ i, ‖z i‖ < 1) (G : MvPowerSeries (ι ⊕ Fin a) F₁) :
    taylorShift z (substInl F₁ y G) = substInl F₁ (Sum.elim y z) (taylorShiftSeries G) := by
  refine MvPowerSeries.ext fun m => ?_
  rw [coeff_substInl, coeff_taylorShift, ← Finsupp.sumFinsuppEquivProdFinsupp.symm.tsum_eq]
  let F : (ι →₀ ℕ) × (Fin a →₀ ℕ) → Ω := fun x =>
    (((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1, m + x.2)) G : F₁) : Ω) *
      ∏ i, y i ^ x.1 i) * ((∏ i, ((m i + x.2 i).choose (m i) : Ω)) * ∏ i, z i ^ x.2 i)
  have sy : Summable (fun n : ι →₀ ℕ => ∏ i, ‖y i‖ ^ n i) :=
    summable_prod_pow (fun i => ‖y i‖) (fun i => norm_nonneg _) hy
  have sz : Summable (fun n : Fin a →₀ ℕ => ∏ i, ‖z i‖ ^ n i) :=
    summable_prod_pow (fun i => ‖z i‖) (fun i => norm_nonneg _) hz
  have sp :=
    Summable.mul_of_nonneg sy sz (fun n => prod_pow_nonneg (fun i => ‖y i‖) (fun i => norm_nonneg _) n)
      (fun n => prod_pow_nonneg (fun i => ‖z i‖) (fun i => norm_nonneg _) n)
  have hFs : Summable F := by
    refine Summable.of_norm_bounded sp ?_
    intro x
    simp only [F]
    rw [norm_mul, norm_mul (∏ i, ((m i + x.2 i).choose (m i) : Ω)), norm_prod_pow z]
    have h1 := norm_coe_mul_prod_pow_le hF y (MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1, m + x.2)) G) x.1
    have h2 := norm_prod_choose_le_one (Ω := Ω) m x.2
    have h3 := prod_pow_nonneg _ (fun i => norm_nonneg (z i)) x.2
    have h4 := prod_pow_nonneg _ (fun i => norm_nonneg (y i)) x.1
    calc _ ≤ (∏ i, ‖y i‖ ^ x.1 i) * (1 * ∏ i, ‖z i‖ ^ x.2 i) := by gcongr
      _ = _ := by ring
  have lhs : ∑' n : Fin a →₀ ℕ, MvPowerSeries.coeff (m + n) (substInl F₁ y G) *
      ((∏ i, ((m i + n i).choose (m i) : Ω)) * ∏ i, z i ^ n i) = ∑' n, ∑' k, F (k, n) := by
    refine tsum_congr fun n => ?_
    rw [coeff_substInl, ← tsum_mul_right]
  have rhs : ∀ x, ((MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm
      (Finsupp.sumFinsuppEquivProdFinsupp.symm x, m)) (taylorShiftSeries G) : F₁) : Ω) *
      ∏ j, Sum.elim y z j ^ (Finsupp.sumFinsuppEquivProdFinsupp.symm x) j = F x := by
    rintro ⟨k, n⟩
    rw [coeff_taylorShiftSeries, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finsupp.sumFinsuppEquivProdFinsupp_symm_inl,
      Finsupp.sumFinsuppEquivProdFinsupp_symm_inr, F]
    push_cast; ring
  rw [lhs, tsum_congr rhs]
  clear_value F
  rw [hFs.tsum_prod]
  exact Summable.tsum_comm (f := fun k n => F (k, n)) hFs

theorem taylorShift_smul {a : ℕ} (z : Fin a → Ω) (c : Ω) (h : MvPowerSeries (Fin a) Ω) : taylorShift z (c • h) = c • taylorShift z h := by
  refine MvPowerSeries.ext fun m => ?_
  rw [MvPowerSeries.coeff_smul, coeff_taylorShift, coeff_taylorShift, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [MvPowerSeries.coeff_smul, mul_assoc]

theorem exists_nonneg_bound_norm_coeff_of_memSubstSeries (hF : IsCoefficientField F₁) {a : ℕ} {f : MvPowerSeries (Fin a) Ω} (hf : MemSubstSeries F₁ f) :
    ∃ K, 0 ≤ K ∧ ∀ p, ‖MvPowerSeries.coeff p f‖ ≤ K := by
  obtain ⟨c, g, ⟨k, y, G, hy, rfl⟩, rfl⟩ := hf
  refine ⟨‖c‖ * ∑' n : Fin k →₀ ℕ, ∏ i, ‖y i‖ ^ n i,
    mul_nonneg (norm_nonneg _) (tsum_nonneg fun n => prod_pow_nonneg _ (fun i => norm_nonneg _) n), fun p => ?_⟩
  rw [MvPowerSeries.coeff_smul, norm_mul, substPoint_eq_substInl, coeff_substInl]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_tsum_le_tsum_norm (summable_norm_coe_mul_prod_pow hF y hy _)).trans ?_
  exact Summable.tsum_le_tsum (fun n => norm_coe_mul_prod_pow_le hF y _ n) (summable_norm_coe_mul_prod_pow hF y hy _)
    (summable_prod_pow _ (fun i => norm_nonneg _) hy)

theorem eval_taylorShift [IsUltrametricDist Ω] (hF : IsCoefficientField F₁) {a : ℕ} (z w : Fin a → Ω) (hz : ∀ i, ‖z i‖ < 1)
    (hw : ∀ i, ‖w i‖ < 1) (f : MvPowerSeries (Fin a) Ω) (hf : MemSubstSeries F₁ f) :
    eval (taylorShift z f) w = eval f (fun i => w i + z i) := by
  classical
  obtain ⟨K, hK0, hK⟩ := exists_nonneg_bound_norm_coeff_of_memSubstSeries hF hf
  let F : (Fin a →₀ ℕ) × (Fin a →₀ ℕ) → Ω := fun x =>
    MvPowerSeries.coeff (x.1 + x.2) f * ((∏ i, ((x.1 i + x.2 i).choose (x.1 i) : Ω)) * ∏ i, z i ^ x.2 i) *
      ∏ i, w i ^ x.1 i
  have hFs : Summable F := by
    refine Summable.of_norm_bounded (g := fun x => K * ((∏ i, ‖w i‖ ^ x.1 i) * ∏ i, ‖z i‖ ^ x.2 i))
      (((summable_prod_pow _ (fun i => norm_nonneg _) hw).mul_of_nonneg
        (summable_prod_pow _ (fun i => norm_nonneg _) hz)
        (fun n => prod_pow_nonneg _ (fun i => norm_nonneg _) n) (fun n => prod_pow_nonneg _ (fun i => norm_nonneg _) n)).mul_left K) ?_
    intro x
    simp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_prod_pow z, norm_prod_pow w]
    have h1 := hK (x.1 + x.2)
    have h2 := norm_prod_choose_le_one (Ω := Ω) x.1 x.2
    have h3 := prod_pow_nonneg _ (fun i => norm_nonneg (z i)) x.2
    have h4 := prod_pow_nonneg _ (fun i => norm_nonneg (w i)) x.1
    calc _ ≤ K * (1 * ∏ i, ‖z i‖ ^ x.2 i) * ∏ i, ‖w i‖ ^ x.1 i := by gcongr
      _ = _ := by ring
  let Q : (Fin a →₀ ℕ) → (Fin a →₀ ℕ) → Ω := fun p m =>
    ∏ i, (w i ^ m i * z i ^ (p i - m i) * ((p i).choose (m i) : Ω))
  have hQ : ∀ p : Fin a →₀ ℕ, ∏ i, (w i + z i) ^ p i = ∑' m, Q p m := by
    intro p
    rw [tsum_finsupp_prod_eq_prod_sum_range (fun i j => w i ^ j * z i ^ (p i - j) * ((p i).choose j : Ω)) p
      (fun i j hj => by simp [Nat.choose_eq_zero_of_lt hj])]
    exact Finset.prod_congr rfl fun i _ => add_pow _ _ _
  let E : (Fin a →₀ ℕ) × (Fin a →₀ ℕ) → Ω := fun x => MvPowerSeries.coeff x.1 f * Q x.1 x.2
  let φ : (Fin a →₀ ℕ) × (Fin a →₀ ℕ) → (Fin a →₀ ℕ) × (Fin a →₀ ℕ) := fun x => (x.1 + x.2, x.1)
  have hφ : Function.Injective φ := by
    rintro ⟨m, n⟩ ⟨m', n'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    rw [add_left_cancel h1]
  have hEφ : ∀ x, E (φ x) = F x := by
    rintro ⟨m, n⟩
    simp only [E, φ, F, Q, Finsupp.coe_add, Pi.add_apply, Nat.add_sub_cancel_left]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  have hsupp : ∀ x ∉ Set.range φ, E x = 0 := by
    rintro ⟨p, m⟩ hx
    by_cases hle : m ≤ p
    · exact absurd ⟨(m, p - m), by simp [φ, add_tsub_cancel_of_le hle]⟩ hx
    · rw [Finsupp.le_iff] at hle
      push Not at hle
      obtain ⟨i, -, hi⟩ := hle
      simp only [E, Q]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi]), mul_zero]
  have hEs : Summable E := (hφ.summable_iff hsupp).mp (by
    have : E ∘ φ = F := funext hEφ
    rw [this]; exact hFs)
  calc eval (taylorShift z f) w = ∑' x, F x := by
        rw [hFs.tsum_prod]
        unfold eval
        refine tsum_congr fun m => ?_
        rw [coeff_taylorShift, ← tsum_mul_right]
    _ = ∑' x, E (φ x) := tsum_congr fun x => (hEφ x).symm
    _ = ∑' x, E x := hφ.tsum_eq (fun x hx => by_contra fun h => hx (hsupp x h))
    _ = ∑' p, ∑' m, E (p, m) := hEs.tsum_prod
    _ = eval f (fun i => w i + z i) := by
        unfold eval
        refine tsum_congr fun p => ?_
        show _ = MvPowerSeries.coeff p f * ∏ i, (w i + z i) ^ p i
        simp only [E]
        rw [tsum_mul_left, ← hQ]

end
end SubstSeries

theorem scaleTranslateClosed_of_isCoefficientField {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
    {F₁ : Subfield Ω} (hF : IsCoefficientField F₁) : ScaleTranslateClosed F₁ := by
  intro a
  refine ⟨fun H lam hl => SubstSeries.memIntegralSubstSeries_scale_mapCoeffField hF H lam hl, fun z hz f => ?_⟩
  have hz' : ∀ i, ‖z i‖ < 1 := hz
  show (MemSubstSeries F₁ f → MemSubstSeries F₁ (SubstSeries.taylorShift z f)) ∧ (MemIntegralSubstSeries F₁ f → MemIntegralSubstSeries F₁ (SubstSeries.taylorShift z f)) ∧
    ∀ w ∈ OpenUnitPolydisc a, MemSubstSeries F₁ f → eval (SubstSeries.taylorShift z f) w = eval f (fun i => w i + z i)
  have hso : ∀ f, MemIntegralSubstSeries F₁ f → MemIntegralSubstSeries F₁ (SubstSeries.taylorShift z f) := by
    rintro f ⟨k, y, G, hy, rfl⟩
    rw [SubstSeries.substPoint_eq_substInl, SubstSeries.taylorShift_substInl hF y hy z hz' G]
    exact SubstSeries.memIntegralSubstSeries_substInl _ (by rintro (i | i) <;> simp [hy, hz']) _
  refine ⟨?_, hso f, fun w hw hf => SubstSeries.eval_taylorShift hF z w hz' hw f hf⟩
  rintro ⟨c, g, hg, rfl⟩
  exact ⟨c, _, hso g hg, SubstSeries.taylorShift_smul z c g⟩

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

open Polynomial

namespace SubstSeries

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω]

theorem norm_eq_one_of_norm_sub_lt_one {a b : Ω} (ha : ‖a‖ = 1) (h : ‖b - a‖ < 1) : ‖b‖ = 1 := by
  apply le_antisymm
  · calc ‖b‖ = ‖(b - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ max ‖b - a‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le h.le ha.le
  · by_contra hlt
    push Not at hlt
    have h1 : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
      calc ‖a‖ = ‖(a - b) + b‖ := by rw [sub_add_cancel]
        _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
    rw [norm_sub_rev] at h1
    have := h1.trans_lt (max_lt h hlt)
    rw [ha] at this
    exact lt_irrefl _ this

theorem norm_pow_sub_pow_le_norm_sub_of_norm_le_one {x x' : Ω} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - x' ^ n‖ ≤ ‖x - x'‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n+1) - x' ^ (n+1) = x * (x ^ n - x' ^ n) + (x - x') * x' ^ n := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖x‖ * ‖x ^ n - x' ^ n‖ ≤ 1 * ‖x - x'‖ := mul_le_mul hx ih (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [norm_mul, norm_pow]
      calc ‖x - x'‖ * ‖x'‖ ^ n ≤ ‖x - x'‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hx') (norm_nonneg _)
        _ = _ := mul_one _

variable (F : Subfield Ω) (hF : ∀ c ∈ F, c ≠ 0 → ‖c‖ = 1)
include hF

theorem norm_coe_coeff_le_one (r : F[X]) (i : ℕ) : ‖((r.coeff i : F) : Ω)‖ ≤ 1 := by
  by_cases h : ((r.coeff i : F) : Ω) = 0
  · rw [h, norm_zero]; exact zero_le_one
  · exact (hF _ (r.coeff i).2 h).le

theorem aeval_eq_sum_range_coeff (x : Ω) (r : F[X]) :
    aeval x r = ∑ i ∈ Finset.range (r.natDegree + 1), ((r.coeff i : F) : Ω) * x ^ i := by
  rw [aeval_eq_sum_range]
  rfl

theorem norm_aeval_le_one {x : Ω} (hx : ‖x‖ ≤ 1) (r : F[X]) : ‖aeval x r‖ ≤ 1 := by
  rw [aeval_eq_sum_range_coeff F hF]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (norm_coe_coeff_le_one F hF r i) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hx)

theorem norm_aeval_sub_aeval_le {x x' : Ω} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (r : F[X]) :
    ‖aeval x r - aeval x' r‖ ≤ ‖x - x'‖ := by
  rw [aeval_eq_sum_range_coeff F hF, aeval_eq_sum_range_coeff F hF, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [← mul_sub, norm_mul]
  calc ‖((r.coeff i : F) : Ω)‖ * ‖x ^ i - x' ^ i‖ ≤ 1 * ‖x - x'‖ :=
        mul_le_mul (norm_coe_coeff_le_one F hF r i) (norm_pow_sub_pow_le_norm_sub_of_norm_le_one hx hx' i) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem one_le_norm_prod_sub (y : Ω) (s : Multiset Ω) (h : ∀ α ∈ s, 1 ≤ ‖y - α‖) :
    1 ≤ ‖(s.map (fun a => y - a)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    exact one_le_mul_of_one_le_of_one_le ha hs

theorem exists_monic_norm_aeval_eq (x : Ω) {r : F[X]} (hr : r ≠ 0) :
    ∃ M : F[X], M.Monic ∧ M.natDegree = r.natDegree ∧ ‖aeval x r‖ = ‖aeval x M‖ := by
  refine ⟨r * C (leadingCoeff r)⁻¹, monic_mul_leadingCoeff_inv hr, ?_, ?_⟩
  · rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hr))]
  · have hl : ((leadingCoeff r : F) : Ω) ≠ 0 := by
      simpa using leadingCoeff_ne_zero.mpr hr
    have hn : ‖((leadingCoeff r : F) : Ω)‖ = 1 := hF _ (leadingCoeff r).2 hl
    rw [map_mul, aeval_C, norm_mul]
    have : ‖(algebraMap F Ω (leadingCoeff r)⁻¹)‖ = 1 := by
      rw [map_inv₀, norm_inv]
      change ‖((leadingCoeff r : F) : Ω)‖⁻¹ = 1
      rw [hn, inv_one]
    rw [this, mul_one]

theorem norm_eq_one_of_mem_adjoin_of_aeval {x : Ω} (hx : ∀ r : F[X], aeval x r = 0 ∨ ‖aeval x r‖ = 1) :
    ∀ z ∈ (IntermediateField.adjoin F {x}).toSubfield, z ≠ 0 → ‖z‖ = 1 := by
  intro z hz hz0
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F z).mp hz
  have hr : aeval x r ≠ 0 := by intro h; apply hz0; rw [h, zero_div]
  have hs : aeval x s ≠ 0 := by intro h; apply hz0; rw [h, div_zero]
  rw [norm_div, (hx r).resolve_left hr, (hx s).resolve_left hs, div_one]

end SubstSeries

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries in
theorem triviallyValuedLeCoefficientField_of_isAlgClosed {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] :
    TriviallyValuedLeCoefficientField (Ω := Ω) := by
  intro F₀ hF₀
  let S : Set (Subfield Ω) := {F | F₀ ≤ F ∧ ∀ x ∈ F, x ≠ 0 → ‖x‖ = 1}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hc y hy
    refine ⟨sSup c, ⟨(hcS hy).1.trans (le_sSup hy), ?_⟩, fun z hz => le_sSup hz⟩
    intro x hx hx0
    obtain ⟨s, hs, hxs⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hc.directedOn).mp hx
    exact (hcS hs).2 x hxs hx0
  obtain ⟨F, hF₀F, hFmax⟩ := zorn_le_nonempty₀ S hchain F₀ ⟨le_rfl, hF₀⟩
  have hF : ∀ c ∈ F, c ≠ 0 → ‖c‖ = 1 := hFmax.prop.2
  refine ⟨F, hF₀F, hF, ?_⟩
  intro y hy
  by_contra hno
  push Not at hno
  have key : ∃ x : Ω, x ∉ F ∧ ∀ r : F[X], aeval x r = 0 ∨ ‖aeval x r‖ = 1 := by
    by_cases hex : ∃ d : ℕ, ∃ P : F[X], P.Monic ∧ P.natDegree = d ∧ ‖aeval y P‖ < 1
    · classical
      let d := Nat.find hex
      obtain ⟨P, hPm, hPd, hPy⟩ := Nat.find_spec hex
      have hmin : ∀ M : F[X], M.Monic → M.natDegree < d → ‖aeval y M‖ = 1 := by
        intro M hM hMd
        refine le_antisymm (norm_aeval_le_one F hF hy M) ?_
        by_contra hlt
        push Not at hlt
        exact Nat.find_min hex hMd ⟨M, hM, rfl, hlt⟩
      have hP1 : P ≠ 1 := by
        rintro rfl
        simp at hPy
      have hroot : ∃ α : Ω, aeval α P = 0 ∧ ‖y - α‖ < 1 := by
        let Q : Polynomial Ω := P.map F.subtype
        have hQm : Q.Monic := hPm.map _
        have hQ := (IsAlgClosed.splits Q).eq_prod_roots_of_monic hQm
        by_contra hno'
        push Not at hno'
        have hev : aeval y P = Q.eval y := by
          rw [aeval_def, eval_map]; rfl
        have : (1 : ℝ) ≤ ‖Q.eval y‖ := by
          rw [hQ, eval_multiset_prod, Multiset.map_map]
          have hall : ∀ α ∈ Q.roots, 1 ≤ ‖y - α‖ := by
            intro α hα
            refine hno' α ?_
            have : Q.eval α = 0 := (mem_roots hQm.ne_zero).mp hα
            rw [aeval_def, ← eval_map]; exact this
          have hfun : (Polynomial.eval y ∘ fun x : Ω => X - C x) = fun a => y - a := by
            funext a; simp
          rw [hfun]
          exact one_le_norm_prod_sub F hF y _ hall
        rw [← hev] at this
        exact absurd hPy (not_lt.mpr this)
      obtain ⟨α, hαP, hαy⟩ := hroot
      have hα1 : ‖α‖ ≤ 1 := by
        calc ‖α‖ = ‖y - (y - α)‖ := by rw [sub_sub_cancel]
          _ ≤ max ‖y‖ ‖y - α‖ := by
              rw [sub_eq_add_neg]
              exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])
          _ ≤ 1 := max_le hy hαy.le
      refine ⟨α, fun hαF => ?_, ?_⟩
      · exact absurd (hno α hαF) (not_le.mpr hαy)
      · intro r
        have hdiv := modByMonic_add_div r P
        have hval : aeval α r = aeval α (r %ₘ P) := by
          conv_lhs => rw [← hdiv]
          rw [map_add, map_mul, hαP, zero_mul, add_zero]
        rw [hval]
        by_cases hR : r %ₘ P = 0
        · left; rw [hR, map_zero]
        · right
          obtain ⟨M, hM, hMd, hMn⟩ := exists_monic_norm_aeval_eq F hF α hR
          rw [hMn]
          have hdeg : M.natDegree < d := by
            have h' := natDegree_modByMonic_lt r hPm hP1
            rw [hPd] at h'
            rw [hMd]; exact h'
          refine norm_eq_one_of_norm_sub_lt_one (hmin M hM hdeg) ?_
          calc ‖aeval α M - aeval y M‖ ≤ ‖α - y‖ := norm_aeval_sub_aeval_le F hF hα1 hy M
            _ < 1 := by rw [norm_sub_rev]; exact hαy
    · push Not at hex
      refine ⟨y, fun hyF => ?_, ?_⟩
      · have := hno y hyF
        rw [sub_self, norm_zero] at this
        exact absurd this (not_le.mpr zero_lt_one)
      · intro r
        by_cases hr : r = 0
        · left; rw [hr, map_zero]
        · right
          obtain ⟨M, hM, -, hMn⟩ := exists_monic_norm_aeval_eq F hF y hr
          rw [hMn]
          exact le_antisymm (norm_aeval_le_one F hF hy M) (hex _ M hM rfl)
  obtain ⟨x, hxF, hx⟩ := key
  let F' : Subfield Ω := (IntermediateField.adjoin F {x}).toSubfield
  have hFF' : F ≤ F' := by
    intro c hc
    exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F {x}) (⟨c, hc⟩ : F)
  have hF'S : F' ∈ S := ⟨hF₀F.trans hFF', norm_eq_one_of_mem_adjoin_of_aeval F hF hx⟩
  have hxF' : x ∈ F' := IntermediateField.mem_adjoin_simple_self F x
  exact hxF (hFmax.2 hF'S hFF' hxF')

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
