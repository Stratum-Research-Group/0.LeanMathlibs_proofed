import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RescaleCoeffs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VisibleDescends
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
section
variable {K : Type*} [CommRing K] {σ σ' : Type}

noncomputable abbrev splitMonomial {α β : Type} (d : (α ⊕ β) →₀ ℕ) : (α →₀ ℕ) × (β →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp d

lemma splitMonomial_add {α β : Type} (a b : (α ⊕ β) →₀ ℕ) : splitMonomial (a + b) = splitMonomial a + splitMonomial b :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.map_add a b

lemma splitMonomial_zero {α β : Type} : splitMonomial (0 : (α ⊕ β) →₀ ℕ) = 0 :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.map_zero

lemma eq_zero_iff_splitMonomial_eq_zero {α β : Type} (d : (α ⊕ β) →₀ ℕ) : d = 0 ↔ (splitMonomial d).1 = 0 ∧ (splitMonomial d).2 = 0 := by
  constructor
  · rintro rfl
    rw [splitMonomial_zero]
    exact ⟨rfl, rfl⟩
  · intro h
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    show splitMonomial d = splitMonomial 0
    rw [splitMonomial_zero]
    exact Prod.ext h.1 h.2

lemma splitMonomial_sumFinsuppEquivProdFinsupp_symm {α β : Type} (x : (α →₀ ℕ) × (β →₀ ℕ)) :
    splitMonomial (Finsupp.sumFinsuppEquivProdFinsupp.symm x) = x :=
  Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply x

lemma sum_antidiagonal_eq_sum_antidiagonal_splitMonomial {M : Type*} [AddCommMonoid M] {α β : Type} [DecidableEq α] [DecidableEq β]
    (d : (α ⊕ β) →₀ ℕ)
    (h : ((α ⊕ β) →₀ ℕ) → ((α ⊕ β) →₀ ℕ) → M) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, h p.1 p.2 =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (splitMonomial d).1,
        ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (splitMonomial d).2,
        h (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.1, b.1))
          (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.2, b.2)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (((splitMonomial p.1).1, (splitMonomial p.2).1), ((splitMonomial p.1).2, (splitMonomial p.2).2)))
    (fun x => (Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.1, x.2.1),
      Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.2, x.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p1, p2⟩ hp
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    have := splitMonomial_add p1 p2
    rw [hp] at this
    exact ⟨by rw [this]; rfl, by rw [this]; rfl⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hx
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    show splitMonomial _ = splitMonomial d
    rw [splitMonomial_add, splitMonomial_sumFinsuppEquivProdFinsupp_symm, splitMonomial_sumFinsuppEquivProdFinsupp_symm]
    exact Prod.ext hx.1 hx.2
  · rintro ⟨p1, p2⟩ _
    simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ _
    simp
  · rintro ⟨p1, p2⟩ _
    simp

noncomputable def coeffwiseMap (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) :
    MvPowerSeries (σ ⊕ σ') K :=
  fun d => coeff (splitMonomial d).1 (φ (coeff (splitMonomial d).2 F))

lemma coeff_coeffwiseMap (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (coeffwiseMap φ F) = coeff (splitMonomial d).1 (φ (coeff (splitMonomial d).2 F)) := rfl

lemma coeffwiseMap_mul (φ : K →+* MvPowerSeries σ K) (F G : MvPowerSeries σ' K) :
    coeffwiseMap φ (F * G) = coeffwiseMap φ F * coeffwiseMap φ G := by
  classical
  ext d
  rw [coeff_coeffwiseMap, coeff_mul, coeff_mul,
    sum_antidiagonal_eq_sum_antidiagonal_splitMonomial d (fun a b => coeff a (coeffwiseMap φ F) * coeff b (coeffwiseMap φ G)),
    map_sum, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [map_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [coeff_coeffwiseMap, splitMonomial_sumFinsuppEquivProdFinsupp_symm]

lemma coeffwiseMap_one (φ : K →+* MvPowerSeries σ K) : coeffwiseMap φ (1 : MvPowerSeries σ' K) = 1 := by
  classical
  ext d
  rw [coeff_coeffwiseMap, coeff_one, coeff_one]
  by_cases h2 : (splitMonomial d).2 = 0
  · rw [if_pos h2, map_one, coeff_one]
    have : d = 0 ↔ (splitMonomial d).1 = 0 := by rw [eq_zero_iff_splitMonomial_eq_zero, h2]; simp
    by_cases h1 : (splitMonomial d).1 = 0
    · rw [if_pos h1, if_pos (this.2 h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (this.1 h))]
  · rw [if_neg h2, map_zero, map_zero, if_neg]
    intro h
    exact h2 ((eq_zero_iff_splitMonomial_eq_zero d).1 h).2

lemma coeffwiseMap_add (φ : K →+* MvPowerSeries σ K) (F G : MvPowerSeries σ' K) :
    coeffwiseMap φ (F + G) = coeffwiseMap φ F + coeffwiseMap φ G := by
  ext d; simp [coeff_coeffwiseMap]

noncomputable def coeffwiseMapHom (φ : K →+* MvPowerSeries σ K) :
    MvPowerSeries σ' K →+* MvPowerSeries (σ ⊕ σ') K where
  toFun := coeffwiseMap φ
  map_one' := coeffwiseMap_one φ
  map_mul' := coeffwiseMap_mul φ
  map_zero' := by ext d; simp [coeff_coeffwiseMap]
  map_add' := coeffwiseMap_add φ

lemma coeff_coeffwiseMapHom (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (coeffwiseMapHom φ F) = coeff (splitMonomial d).1 (φ (coeff (splitMonomial d).2 F)) := rfl

end
section
variable {K : Type*} [CommRing K] {σ σ' : Type}

abbrev inlEmbedding (σ σ' : Type) : σ ↪ σ ⊕ σ' := Function.Embedding.inl
abbrev inrEmbedding (σ σ' : Type) : σ' ↪ σ ⊕ σ' := Function.Embedding.inr

lemma splitMonomial_embDomain_inlEmbedding (x : σ →₀ ℕ) : splitMonomial (Finsupp.embDomain (inlEmbedding σ σ') x) = (x, 0) := by
  refine Prod.ext ?_ ?_ <;> ext y
  · show Finsupp.embDomain (inlEmbedding σ σ') x (inlEmbedding σ σ' y) = x y
    exact Finsupp.embDomain_apply_self _ _ _
  · show Finsupp.embDomain (inlEmbedding σ σ') x (Sum.inr y) = 0
    exact Finsupp.embDomain_of_notMem_range _ _ _ (by simp)

lemma splitMonomial_embDomain_inrEmbedding (y : σ' →₀ ℕ) : splitMonomial (Finsupp.embDomain (inrEmbedding σ σ') y) = (0, y) := by
  refine Prod.ext ?_ ?_ <;> ext x
  · show Finsupp.embDomain (inrEmbedding σ σ') y (Sum.inl x) = 0
    exact Finsupp.embDomain_of_notMem_range _ _ _ (by simp)
  · show Finsupp.embDomain (inrEmbedding σ σ') y (inrEmbedding σ σ' x) = y x
    exact Finsupp.embDomain_apply_self _ _ _

lemma eq_embDomain_inlEmbedding_of_splitMonomial_snd_eq_zero (d : (σ ⊕ σ') →₀ ℕ) (h : (splitMonomial d).2 = 0) :
    d = Finsupp.embDomain (inlEmbedding σ σ') (splitMonomial d).1 := by
  apply Finsupp.sumFinsuppEquivProdFinsupp.injective
  show splitMonomial d = splitMonomial _
  rw [splitMonomial_embDomain_inlEmbedding]
  exact Prod.ext rfl h

lemma eq_embDomain_inrEmbedding_of_splitMonomial_fst_eq_zero (d : (σ ⊕ σ') →₀ ℕ) (h : (splitMonomial d).1 = 0) :
    d = Finsupp.embDomain (inrEmbedding σ σ') (splitMonomial d).2 := by
  apply Finsupp.sumFinsuppEquivProdFinsupp.injective
  show splitMonomial d = splitMonomial _
  rw [splitMonomial_embDomain_inrEmbedding]
  exact Prod.ext h rfl

open Classical in
lemma coeff_rename_inlEmbedding (A : MvPowerSeries σ K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (rename (inlEmbedding σ σ') A) = if (splitMonomial d).2 = 0 then coeff (splitMonomial d).1 A else 0 := by
  split_ifs with h
  · conv_lhs => rw [eq_embDomain_inlEmbedding_of_splitMonomial_snd_eq_zero d h]
    exact coeff_embDomain_rename _ _ _
  · apply coeff_rename_eq_zero
    rintro ⟨x, hx⟩
    apply h
    rw [← hx, ← Finsupp.embDomain_eq_mapDomain, splitMonomial_embDomain_inlEmbedding]

open Classical in
lemma coeff_rename_inrEmbedding (A : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (rename (inrEmbedding σ σ') A) = if (splitMonomial d).1 = 0 then coeff (splitMonomial d).2 A else 0 := by
  split_ifs with h
  · conv_lhs => rw [eq_embDomain_inrEmbedding_of_splitMonomial_fst_eq_zero d h]
    exact coeff_embDomain_rename _ _ _
  · apply coeff_rename_eq_zero
    rintro ⟨x, hx⟩
    apply h
    rw [← hx, ← Finsupp.embDomain_eq_mapDomain, splitMonomial_embDomain_inrEmbedding]

lemma coeffwiseMapHom_C (φ : K →+* MvPowerSeries σ K) (a : K) :
    coeffwiseMapHom (σ' := σ') φ (C a) = rename (inlEmbedding σ σ') (φ a) := by
  classical
  ext d
  rw [coeff_coeffwiseMapHom, coeff_rename_inlEmbedding, coeff_C]
  split_ifs with h
  · rfl
  · rw [map_zero, map_zero]

lemma splitMonomial_single_inr (j : σ') :
    splitMonomial (Finsupp.single (Sum.inr j : σ ⊕ σ') 1) = (0, Finsupp.single j 1) := by
  rw [show Finsupp.single (Sum.inr j : σ ⊕ σ') 1 =
      Finsupp.embDomain (inrEmbedding σ σ') (Finsupp.single j 1) by
    rw [Finsupp.embDomain_single]; rfl, splitMonomial_embDomain_inrEmbedding]

lemma coeffwiseMapHom_X (φ : K →+* MvPowerSeries σ K) (j : σ') :
    coeffwiseMapHom φ (X j) = (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ') K) := by
  classical
  ext d
  rw [coeff_coeffwiseMapHom, coeff_X, coeff_X]
  have key : d = Finsupp.single (Sum.inr j) 1 ↔
      (splitMonomial d).1 = 0 ∧ (splitMonomial d).2 = Finsupp.single j 1 := by
    constructor
    · rintro rfl
      rw [splitMonomial_single_inr]
      exact ⟨rfl, rfl⟩
    · intro h
      apply Finsupp.sumFinsuppEquivProdFinsupp.injective
      show splitMonomial d = splitMonomial _
      rw [splitMonomial_single_inr]
      exact Prod.ext h.1 h.2
  by_cases h2 : (splitMonomial d).2 = Finsupp.single j 1
  · rw [if_pos h2, map_one, coeff_one]
    by_cases h1 : (splitMonomial d).1 = 0
    · rw [if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
    · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
  · rw [if_neg h2, map_zero, map_zero, if_neg (fun h => h2 (key.1 h).2)]

noncomputable def coeffwiseMapSwap (φ : K →+* MvPowerSeries σ' K) :
    MvPowerSeries σ K →+* MvPowerSeries (σ ⊕ σ') K :=
  (rename (Equiv.sumComm σ' σ)).toRingHom.comp (coeffwiseMapHom φ)

lemma coeff_coeffwiseMapSwap (φ : K →+* MvPowerSeries σ' K) (A : MvPowerSeries σ K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (coeffwiseMapSwap φ A) = coeff (splitMonomial d).2 (φ (coeff (splitMonomial d).1 A)) := by
  let d' : (σ' ⊕ σ) →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm ((splitMonomial d).2, (splitMonomial d).1)
  have hd : d = Finsupp.embDomain (Equiv.sumComm σ' σ).toEmbedding d' := by
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    refine Prod.ext ?_ ?_ <;> ext y
    · show d (Sum.inl y) = Finsupp.embDomain (Equiv.sumComm σ' σ).toEmbedding d'
        ((Equiv.sumComm σ' σ).toEmbedding (Sum.inr y))
      exact (Finsupp.embDomain_apply_self (Equiv.sumComm σ' σ).toEmbedding d' (Sum.inr y)).symm
    · show d (Sum.inr y) = Finsupp.embDomain (Equiv.sumComm σ' σ).toEmbedding d'
        ((Equiv.sumComm σ' σ).toEmbedding (Sum.inl y))
      exact (Finsupp.embDomain_apply_self (Equiv.sumComm σ' σ).toEmbedding d' (Sum.inl y)).symm
  have h1 : coeff d (coeffwiseMapSwap φ A) = coeff d' (coeffwiseMapHom φ A) := by
    rw [hd]
    exact coeff_embDomain_rename (Equiv.sumComm σ' σ).toEmbedding (coeffwiseMapHom φ A) d'
  rw [h1, coeff_coeffwiseMapHom, splitMonomial_sumFinsuppEquivProdFinsupp_symm]

lemma coeffwiseMapSwap_C (φ : K →+* MvPowerSeries σ' K) (a : K) :
    coeffwiseMapSwap (σ := σ) φ (C a) = rename (inrEmbedding σ σ') (φ a) := by
  classical
  ext d
  rw [coeff_coeffwiseMapSwap, coeff_rename_inrEmbedding, coeff_C]
  split_ifs with h
  · rfl
  · rw [map_zero, map_zero]

end
section
variable {K : Type*} [Field K] {σ σ' α : Type}

lemma eq_of_C_mul_eq_C_mul {T : K} (hT : T ≠ 0) {F G : MvPowerSeries α K} (h : C T * F = C T * G) :
    F = G := by
  have h1 : C T⁻¹ * C T = (1 : MvPowerSeries α K) := by
    rw [← map_mul, inv_mul_cancel₀ hT, map_one]
  calc F = C T⁻¹ * (C T * F) := by rw [← mul_assoc, h1, one_mul]
    _ = G := by rw [h, ← mul_assoc, h1, one_mul]

lemma splitMonomial_equivMapDomain_sumComm (d : (σ ⊕ σ') →₀ ℕ) :
    splitMonomial (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d) = ((splitMonomial d).2, (splitMonomial d).1) := by
  refine Prod.ext ?_ ?_ <;> ext y <;> rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VisibleDescends
