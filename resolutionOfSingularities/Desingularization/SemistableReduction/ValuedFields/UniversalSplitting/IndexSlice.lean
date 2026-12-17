import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ReductionSetting
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.PartialDerivativeBounds
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {α β : Type} {Q : Type u} [CommRing Q]

instance instInlCof : Filter.TendstoCofinite (Sum.inl : β → β ⊕ Fin 1) := ⟨Sum.inl_injective.tendsto_cofinite⟩

noncomputable def slice (e : ℕ) (H : MvPowerSeries (Option α) Q) : MvPowerSeries α Q :=
  fun I => coeff (Finsupp.embDomain ⟨some, Option.some_injective α⟩ I + Finsupp.single none e) H

lemma coeff_slice (e : ℕ) (H : MvPowerSeries (Option α) Q) (I : α →₀ ℕ) :
    coeff I (slice e H) = coeff (Finsupp.embDomain ⟨some, Option.some_injective α⟩ I + Finsupp.single none e) H :=
  rfl

noncomputable def liftRing (S : α → MvPowerSeries β Q) : Option α → MvPowerSeries (β ⊕ Fin 1) Q :=
  fun o => o.elim (X (Sum.inr 0)) fun l => rename Sum.inl (S l)

noncomputable def index (K : β →₀ ℕ) (e : ℕ) : β ⊕ Fin 1 →₀ ℕ :=
  Finsupp.embDomain ⟨Sum.inl, Sum.inl_injective⟩ K + Finsupp.single (Sum.inr 0) e

lemma index_apply_inl (K : β →₀ ℕ) (e : ℕ) (m : β) : index K e (Sum.inl m) = K m := by
  simp only [index, Finsupp.add_apply]
  rw [Finsupp.single_eq_of_ne (by simp), add_zero]
  exact Finsupp.embDomain_apply_self (f := ⟨Sum.inl, Sum.inl_injective⟩) K m

lemma index_apply_inr (K : β →₀ ℕ) (e : ℕ) (a : Fin 1) : index K e (Sum.inr a) = e := by
  have ha : a = 0 := Subsingleton.elim _ _
  subst ha
  simp only [index, Finsupp.add_apply, Finsupp.single_eq_same]
  rw [Finsupp.embDomain_of_notMem_range]; · simp
  simp

lemma index_surjective (L : β ⊕ Fin 1 →₀ ℕ) : ∃ K e, L = index K e := by
  refine ⟨Finsupp.comapDomain Sum.inl L Sum.inl_injective.injOn, L (Sum.inr 0), ?_⟩
  ext x
  rcases x with m | a
  · rw [index_apply_inl, Finsupp.comapDomain_apply]
  · rw [index_apply_inr, Subsingleton.elim a 0]

lemma coeff_index_rename (G : MvPowerSeries β Q) (K : β →₀ ℕ) (e : ℕ) :
    coeff (index K e) (rename Sum.inl G) = if e = 0 then coeff K G else 0 := by
  split_ifs with he
  · subst he
    simp only [index, Finsupp.single_zero, add_zero]
    exact coeff_embDomain_rename ⟨Sum.inl, Sum.inl_injective⟩ G K
  · apply coeff_rename_eq_zero
    rintro ⟨K', hK'⟩
    have := congrArg (fun L => L (Sum.inr 0)) hK'
    simp only [index_apply_inr] at this
    rw [Finsupp.mapDomain_notin_range] at this
    · exact he this.symm
    · simp

lemma coeff_index_X_pow_mul (G : MvPowerSeries β Q) (K : β →₀ ℕ) (e e' : ℕ) :
    coeff (index K e) ((X (Sum.inr 0) : MvPowerSeries (β ⊕ Fin 1) Q) ^ e' * rename Sum.inl G) =
      if e' = e then coeff K G else 0 := by
  classical
  rw [X_pow_eq, coeff_monomial_mul]
  by_cases hle : e' ≤ e
  · have h1 : Finsupp.single (Sum.inr 0) e' ≤ index K e := by
      intro x
      rcases x with m | a
      · simp
      · rw [index_apply_inr, Subsingleton.elim a 0, Finsupp.single_eq_same]; exact hle
    have h2 : index K e - Finsupp.single (Sum.inr 0) e' = index K (e - e') := by
      ext x
      rcases x with m | a
      · simp [index_apply_inl]
      · rw [Subsingleton.elim a 0]; simp [index_apply_inr]
    rw [if_pos h1, h2, one_mul, coeff_index_rename]
    by_cases he : e' = e
    · simp [he]
    · rw [if_neg (by omega), if_neg he]
  · have h1 : ¬ Finsupp.single (Sum.inr 0) e' ≤ index K e := by
      intro h; have := h (Sum.inr 0); rw [index_apply_inr, Finsupp.single_eq_same] at this; omega
    rw [if_neg h1, if_neg (by omega)]

end

section
variable {α β : Type} [Fintype α] {Q : Type u} [CommRing Q]

lemma finsum_reindex {γ δ M : Type*} [AddCommMonoid M] {f : δ → M} {g : γ → δ}
    (hg : Function.Injective g) (h : Function.support f ⊆ Set.range g) :
    ∑ᶠ i, f i = ∑ᶠ j, f (g j) := by
  rw [← finsum_mem_range hg, finsum_mem_def, Set.indicator_eq_self.2 h]

noncomputable def orderIndex (e : ℕ) (I : α →₀ ℕ) : Option α →₀ ℕ :=
  Finsupp.embDomain ⟨some, Option.some_injective α⟩ I + Finsupp.single none e

lemma optionIndex_some (e : ℕ) (I : α →₀ ℕ) (l : α) : orderIndex e I (some l) = I l := by
  simp only [orderIndex, Finsupp.add_apply]
  rw [Finsupp.single_eq_of_ne (by simp), add_zero]
  exact Finsupp.embDomain_apply_self (f := ⟨some, Option.some_injective α⟩) I l

lemma optionIndex_none (e : ℕ) (I : α →₀ ℕ) : orderIndex e I none = e := by
  simp only [orderIndex, Finsupp.add_apply, Finsupp.single_eq_same]
  rw [Finsupp.embDomain_of_notMem_range]; · simp
  simp

lemma optionIndex_injective (e : ℕ) : Function.Injective (orderIndex (α := α) e) := by
  intro I I' h
  ext l
  have := congrArg (fun d => d (some l)) h
  simpa [optionIndex_some] using this

lemma eq_optionIndex (d : Option α →₀ ℕ) :
    d = orderIndex (d none) (Finsupp.comapDomain some d (Option.some_injective α).injOn) := by
  ext o
  cases o with
  | none => rw [optionIndex_none]
  | some l => rw [optionIndex_some, Finsupp.comapDomain_apply]

lemma prod_lift (S : α → MvPowerSeries β Q) (d : Option α →₀ ℕ) :
    d.prod (fun o k => liftRing S o ^ k) =
      (X (Sum.inr 0) : MvPowerSeries (β ⊕ Fin 1) Q) ^ d none *
        rename Sum.inl (∏ l, S l ^ d (some l)) := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun o => pow_zero _), Fintype.prod_option, map_prod]
  simp [liftRing, map_pow]

theorem coeff_subst_lift (S : α → MvPowerSeries β Q) (hS : ∀ l, constantCoeff (S l) = 0)
    (H : MvPowerSeries (Option α) Q) (K : β →₀ ℕ) (e : ℕ) :
    coeff (index K e) (subst (liftRing S) H) = coeff K (subst S (slice e H)) := by
  classical
  have hsR : HasSubst (liftRing S) := hasSubst_of_constantCoeff_zero fun o => by
    cases o with
    | none => simp [liftRing]
    | some l => simp [liftRing, constantCoeff_rename, hS]
  have hsS : HasSubst S := hasSubst_of_constantCoeff_zero hS
  rw [coeff_subst hsR, coeff_subst hsS]
  have h1 : ∀ d : Option α →₀ ℕ, coeff d H • coeff (index K e) (d.prod fun o k => liftRing S o ^ k) =
      if d none = e then coeff d H • coeff K (∏ l, S l ^ d (some l)) else 0 := by
    intro d
    rw [prod_lift, coeff_index_X_pow_mul]
    split_ifs <;> simp
  simp_rw [h1]
  rw [finsum_reindex (optionIndex_injective e) (g := orderIndex e)]
  · refine finsum_congr fun I => ?_
    rw [if_pos (optionIndex_none e I), coeff_slice]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun l => pow_zero _)]
    simp only [optionIndex_some]
  · intro d hd
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hd
    obtain ⟨hde, -⟩ := hd
    refine ⟨Finsupp.comapDomain some d (Option.some_injective α).injOn, ?_⟩
    conv_rhs => rw [eq_optionIndex d, hde]

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
