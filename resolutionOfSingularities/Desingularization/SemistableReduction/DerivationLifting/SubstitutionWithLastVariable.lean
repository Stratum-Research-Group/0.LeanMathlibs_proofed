import Desingularization.SemistableReduction.PthRootSeries.TangentSetting
import Desingularization.SemistableReduction.TaylorPolydiscs.HullPointsJacobian
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerSumApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {α β : Type} {Q : Type u} [CommRing Q]

instance instInlCof : Filter.TendstoCofinite (Sum.inl : β → β ⊕ Fin 1) := ⟨Sum.inl_injective.tendsto_cofinite⟩

noncomputable def coeffSliceOfNone (e : ℕ) (H : MvPowerSeries (Option α) Q) : MvPowerSeries α Q :=
  fun I => coeff (Finsupp.embDomain ⟨some, Option.some_injective α⟩ I + Finsupp.single none e) H

lemma coeff_coeffSliceOfNone (e : ℕ) (H : MvPowerSeries (Option α) Q) (I : α →₀ ℕ) :
    coeff I (coeffSliceOfNone e H) = coeff (Finsupp.embDomain ⟨some, Option.some_injective α⟩ I + Finsupp.single none e) H :=
  rfl

noncomputable def substWithLastVariable (S : α → MvPowerSeries β Q) : Option α → MvPowerSeries (β ⊕ Fin 1) Q :=
  fun o => o.elim (X (Sum.inr 0)) fun l => rename Sum.inl (S l)

noncomputable def monomialIndexWithLast (K : β →₀ ℕ) (e : ℕ) : β ⊕ Fin 1 →₀ ℕ :=
  Finsupp.embDomain ⟨Sum.inl, Sum.inl_injective⟩ K + Finsupp.single (Sum.inr 0) e

lemma monomialIndexWithLast_apply_inl (K : β →₀ ℕ) (e : ℕ) (m : β) : monomialIndexWithLast K e (Sum.inl m) = K m := by
  simp only [monomialIndexWithLast, Finsupp.add_apply]
  rw [Finsupp.single_eq_of_ne (by simp), add_zero]
  exact Finsupp.embDomain_apply_self (f := ⟨Sum.inl, Sum.inl_injective⟩) K m

lemma monomialIndexWithLast_apply_inr (K : β →₀ ℕ) (e : ℕ) (a : Fin 1) : monomialIndexWithLast K e (Sum.inr a) = e := by
  have ha : a = 0 := Subsingleton.elim _ _
  subst ha
  simp only [monomialIndexWithLast, Finsupp.add_apply, Finsupp.single_eq_same]
  rw [Finsupp.embDomain_of_notMem_range]; · simp
  simp

lemma exists_eq_monomialIndexWithLast (L : β ⊕ Fin 1 →₀ ℕ) : ∃ K e, L = monomialIndexWithLast K e := by
  refine ⟨Finsupp.comapDomain Sum.inl L Sum.inl_injective.injOn, L (Sum.inr 0), ?_⟩
  ext x
  rcases x with m | a
  · rw [monomialIndexWithLast_apply_inl, Finsupp.comapDomain_apply]
  · rw [monomialIndexWithLast_apply_inr, Subsingleton.elim a 0]

lemma coeff_monomialIndexWithLast_rename (G : MvPowerSeries β Q) (K : β →₀ ℕ) (e : ℕ) :
    coeff (monomialIndexWithLast K e) (rename Sum.inl G) = if e = 0 then coeff K G else 0 := by
  split_ifs with he
  · subst he
    simp only [monomialIndexWithLast, Finsupp.single_zero, add_zero]
    exact coeff_embDomain_rename ⟨Sum.inl, Sum.inl_injective⟩ G K
  · apply coeff_rename_eq_zero
    rintro ⟨K', hK'⟩
    have := congrArg (fun L => L (Sum.inr 0)) hK'
    simp only [monomialIndexWithLast_apply_inr] at this
    rw [Finsupp.mapDomain_notin_range] at this
    · exact he this.symm
    · simp

lemma coeff_monomialIndexWithLast_X_pow_mul_rename (G : MvPowerSeries β Q) (K : β →₀ ℕ) (e e' : ℕ) :
    coeff (monomialIndexWithLast K e) ((X (Sum.inr 0) : MvPowerSeries (β ⊕ Fin 1) Q) ^ e' * rename Sum.inl G) =
      if e' = e then coeff K G else 0 := by
  classical
  rw [X_pow_eq, coeff_monomial_mul]
  by_cases hle : e' ≤ e
  · have h1 : Finsupp.single (Sum.inr 0) e' ≤ monomialIndexWithLast K e := by
      intro x
      rcases x with m | a
      · simp
      · rw [monomialIndexWithLast_apply_inr, Subsingleton.elim a 0, Finsupp.single_eq_same]; exact hle
    have h2 : monomialIndexWithLast K e - Finsupp.single (Sum.inr 0) e' = monomialIndexWithLast K (e - e') := by
      ext x
      rcases x with m | a
      · simp [monomialIndexWithLast_apply_inl]
      · rw [Subsingleton.elim a 0]; simp [monomialIndexWithLast_apply_inr]
    rw [if_pos h1, h2, one_mul, coeff_monomialIndexWithLast_rename]
    by_cases he : e' = e
    · simp [he]
    · rw [if_neg (by omega), if_neg he]
  · have h1 : ¬ Finsupp.single (Sum.inr 0) e' ≤ monomialIndexWithLast K e := by
      intro h; have := h (Sum.inr 0); rw [monomialIndexWithLast_apply_inr, Finsupp.single_eq_same] at this; omega
    rw [if_neg h1, if_neg (by omega)]

end

section
variable {α β : Type} [Fintype α] {Q : Type u} [CommRing Q]

lemma finsum_eq_finsum_comp_of_injective {γ δ M : Type*} [AddCommMonoid M] {f : δ → M} {g : γ → δ}
    (hg : Function.Injective g) (h : Function.support f ⊆ Set.range g) :
    ∑ᶠ i, f i = ∑ᶠ j, f (g j) := by
  rw [← finsum_mem_range hg, finsum_mem_def, Set.indicator_eq_self.2 h]

noncomputable def optionIndex (e : ℕ) (I : α →₀ ℕ) : Option α →₀ ℕ :=
  Finsupp.embDomain ⟨some, Option.some_injective α⟩ I + Finsupp.single none e

lemma optionIndex_some (e : ℕ) (I : α →₀ ℕ) (l : α) : optionIndex e I (some l) = I l := by
  simp only [optionIndex, Finsupp.add_apply]
  rw [Finsupp.single_eq_of_ne (by simp), add_zero]
  exact Finsupp.embDomain_apply_self (f := ⟨some, Option.some_injective α⟩) I l

lemma optionIndex_none (e : ℕ) (I : α →₀ ℕ) : optionIndex e I none = e := by
  simp only [optionIndex, Finsupp.add_apply, Finsupp.single_eq_same]
  rw [Finsupp.embDomain_of_notMem_range]; · simp
  simp

lemma optionIndex_injective (e : ℕ) : Function.Injective (optionIndex (α := α) e) := by
  intro I I' h
  ext l
  have := congrArg (fun d => d (some l)) h
  simpa [optionIndex_some] using this

lemma eq_optionIndex_none_comapDomain (d : Option α →₀ ℕ) :
    d = optionIndex (d none) (Finsupp.comapDomain some d (Option.some_injective α).injOn) := by
  ext o
  cases o with
  | none => rw [optionIndex_none]
  | some l => rw [optionIndex_some, Finsupp.comapDomain_apply]

lemma prod_pow_substWithLastVariable (S : α → MvPowerSeries β Q) (d : Option α →₀ ℕ) :
    d.prod (fun o k => substWithLastVariable S o ^ k) =
      (X (Sum.inr 0) : MvPowerSeries (β ⊕ Fin 1) Q) ^ d none *
        rename Sum.inl (∏ l, S l ^ d (some l)) := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun o => pow_zero _), Fintype.prod_option, map_prod]
  simp [substWithLastVariable, map_pow]

theorem coeff_subst_substWithLastVariable (S : α → MvPowerSeries β Q) (hS : ∀ l, constantCoeff (S l) = 0)
    (H : MvPowerSeries (Option α) Q) (K : β →₀ ℕ) (e : ℕ) :
    coeff (monomialIndexWithLast K e) (subst (substWithLastVariable S) H) = coeff K (subst S (coeffSliceOfNone e H)) := by
  classical
  have hsR : HasSubst (substWithLastVariable S) := hasSubst_of_constantCoeff_zero fun o => by
    cases o with
    | none => simp [substWithLastVariable]
    | some l => simp [substWithLastVariable, constantCoeff_rename, hS]
  have hsS : HasSubst S := hasSubst_of_constantCoeff_zero hS
  rw [coeff_subst hsR, coeff_subst hsS]
  have h1 : ∀ d : Option α →₀ ℕ, coeff d H • coeff (monomialIndexWithLast K e) (d.prod fun o k => substWithLastVariable S o ^ k) =
      if d none = e then coeff d H • coeff K (∏ l, S l ^ d (some l)) else 0 := by
    intro d
    rw [prod_pow_substWithLastVariable, coeff_monomialIndexWithLast_X_pow_mul_rename]
    split_ifs <;> simp
  simp_rw [h1]
  rw [finsum_eq_finsum_comp_of_injective (optionIndex_injective e) (g := optionIndex e)]
  · refine finsum_congr fun I => ?_
    rw [if_pos (optionIndex_none e I), coeff_coeffSliceOfNone]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun l => pow_zero _)]
    simp only [optionIndex_some]
  · intro d hd
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hd
    obtain ⟨hde, -⟩ := hd
    refine ⟨Finsupp.comapDomain some d (Option.some_injective α).injOn, ?_⟩
    conv_rhs => rw [eq_optionIndex_none_comapDomain d, hde]

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerSumApproximation
