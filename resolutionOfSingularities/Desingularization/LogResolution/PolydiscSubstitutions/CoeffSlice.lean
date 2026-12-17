import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems
import Desingularization.LogResolution.IsometricExtensions.PartialDerivativeCoeffBounds
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {α β : Type} {Q : Type u} [CommRing Q]

instance instInlCof : Filter.TendstoCofinite (Sum.inl : β → β ⊕ Fin 1) := ⟨Sum.inl_injective.tendsto_cofinite⟩

noncomputable def coeffSlice (e : ℕ) (H : MvPowerSeries (Option α) Q) : MvPowerSeries α Q :=
  fun I => coeff (Finsupp.embDomain ⟨some, Option.some_injective α⟩ I + Finsupp.single none e) H

lemma coeff_coeffSlice (e : ℕ) (H : MvPowerSeries (Option α) Q) (I : α →₀ ℕ) :
    coeff I (coeffSlice e H) = coeff (Finsupp.embDomain ⟨some, Option.some_injective α⟩ I + Finsupp.single none e) H :=
  rfl

noncomputable def liftSubst (S : α → MvPowerSeries β Q) : Option α → MvPowerSeries (β ⊕ Fin 1) Q :=
  fun o => o.elim (X (Sum.inr 0)) fun l => rename Sum.inl (S l)

noncomputable def inlAddSingleInr (K : β →₀ ℕ) (e : ℕ) : β ⊕ Fin 1 →₀ ℕ :=
  Finsupp.embDomain ⟨Sum.inl, Sum.inl_injective⟩ K + Finsupp.single (Sum.inr 0) e

lemma inlAddSingleInr_apply_inl (K : β →₀ ℕ) (e : ℕ) (m : β) : inlAddSingleInr K e (Sum.inl m) = K m := by
  simp only [inlAddSingleInr, Finsupp.add_apply]
  rw [Finsupp.single_eq_of_ne (by simp), add_zero]
  exact Finsupp.embDomain_apply_self (f := ⟨Sum.inl, Sum.inl_injective⟩) K m

lemma inlAddSingleInr_apply_inr (K : β →₀ ℕ) (e : ℕ) (a : Fin 1) : inlAddSingleInr K e (Sum.inr a) = e := by
  have ha : a = 0 := Subsingleton.elim _ _
  subst ha
  simp only [inlAddSingleInr, Finsupp.add_apply, Finsupp.single_eq_same]
  rw [Finsupp.embDomain_of_notMem_range]; · simp
  simp

lemma exists_eq_inlAddSingleInr (L : β ⊕ Fin 1 →₀ ℕ) : ∃ K e, L = inlAddSingleInr K e := by
  refine ⟨Finsupp.comapDomain Sum.inl L Sum.inl_injective.injOn, L (Sum.inr 0), ?_⟩
  ext x
  rcases x with m | a
  · rw [inlAddSingleInr_apply_inl, Finsupp.comapDomain_apply]
  · rw [inlAddSingleInr_apply_inr, Subsingleton.elim a 0]

lemma coeff_inlAddSingleInr_rename (G : MvPowerSeries β Q) (K : β →₀ ℕ) (e : ℕ) :
    coeff (inlAddSingleInr K e) (rename Sum.inl G) = if e = 0 then coeff K G else 0 := by
  split_ifs with he
  · subst he
    simp only [inlAddSingleInr, Finsupp.single_zero, add_zero]
    exact coeff_embDomain_rename ⟨Sum.inl, Sum.inl_injective⟩ G K
  · apply coeff_rename_eq_zero
    rintro ⟨K', hK'⟩
    have := congrArg (fun L => L (Sum.inr 0)) hK'
    simp only [inlAddSingleInr_apply_inr] at this
    rw [Finsupp.mapDomain_notin_range] at this
    · exact he this.symm
    · simp

lemma coeff_inlAddSingleInr_X_pow_mul_rename (G : MvPowerSeries β Q) (K : β →₀ ℕ) (e e' : ℕ) :
    coeff (inlAddSingleInr K e) ((X (Sum.inr 0) : MvPowerSeries (β ⊕ Fin 1) Q) ^ e' * rename Sum.inl G) =
      if e' = e then coeff K G else 0 := by
  classical
  rw [X_pow_eq, coeff_monomial_mul]
  by_cases hle : e' ≤ e
  · have h1 : Finsupp.single (Sum.inr 0) e' ≤ inlAddSingleInr K e := by
      intro x
      rcases x with m | a
      · simp
      · rw [inlAddSingleInr_apply_inr, Subsingleton.elim a 0, Finsupp.single_eq_same]; exact hle
    have h2 : inlAddSingleInr K e - Finsupp.single (Sum.inr 0) e' = inlAddSingleInr K (e - e') := by
      ext x
      rcases x with m | a
      · simp [inlAddSingleInr_apply_inl]
      · rw [Subsingleton.elim a 0]; simp [inlAddSingleInr_apply_inr]
    rw [if_pos h1, h2, one_mul, coeff_inlAddSingleInr_rename]
    by_cases he : e' = e
    · simp [he]
    · rw [if_neg (by omega), if_neg he]
  · have h1 : ¬ Finsupp.single (Sum.inr 0) e' ≤ inlAddSingleInr K e := by
      intro h; have := h (Sum.inr 0); rw [inlAddSingleInr_apply_inr, Finsupp.single_eq_same] at this; omega
    rw [if_neg h1, if_neg (by omega)]

end

section
variable {α β : Type} [Fintype α] {Q : Type u} [CommRing Q]

lemma finsum_comp_of_injective_of_support_subset {γ δ M : Type*} [AddCommMonoid M] {f : δ → M} {g : γ → δ}
    (hg : Function.Injective g) (h : Function.support f ⊆ Set.range g) :
    ∑ᶠ i, f i = ∑ᶠ j, f (g j) := by
  rw [← finsum_mem_range hg, finsum_mem_def, Set.indicator_eq_self.2 h]

noncomputable def someAddSingleNone (e : ℕ) (I : α →₀ ℕ) : Option α →₀ ℕ :=
  Finsupp.embDomain ⟨some, Option.some_injective α⟩ I + Finsupp.single none e

lemma someAddSingleNone_some (e : ℕ) (I : α →₀ ℕ) (l : α) : someAddSingleNone e I (some l) = I l := by
  simp only [someAddSingleNone, Finsupp.add_apply]
  rw [Finsupp.single_eq_of_ne (by simp), add_zero]
  exact Finsupp.embDomain_apply_self (f := ⟨some, Option.some_injective α⟩) I l

lemma someAddSingleNone_none (e : ℕ) (I : α →₀ ℕ) : someAddSingleNone e I none = e := by
  simp only [someAddSingleNone, Finsupp.add_apply, Finsupp.single_eq_same]
  rw [Finsupp.embDomain_of_notMem_range]; · simp
  simp

lemma someAddSingleNone_injective (e : ℕ) : Function.Injective (someAddSingleNone (α := α) e) := by
  intro I I' h
  ext l
  have := congrArg (fun d => d (some l)) h
  simpa [someAddSingleNone_some] using this

lemma eq_someAddSingleNone (d : Option α →₀ ℕ) :
    d = someAddSingleNone (d none) (Finsupp.comapDomain some d (Option.some_injective α).injOn) := by
  ext o
  cases o with
  | none => rw [someAddSingleNone_none]
  | some l => rw [someAddSingleNone_some, Finsupp.comapDomain_apply]

lemma prod_liftSubst_pow (S : α → MvPowerSeries β Q) (d : Option α →₀ ℕ) :
    d.prod (fun o k => liftSubst S o ^ k) =
      (X (Sum.inr 0) : MvPowerSeries (β ⊕ Fin 1) Q) ^ d none *
        rename Sum.inl (∏ l, S l ^ d (some l)) := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun o => pow_zero _), Fintype.prod_option, map_prod]
  simp [liftSubst, map_pow]

theorem coeff_inlAddSingleInr_subst_liftSubst (S : α → MvPowerSeries β Q) (hS : ∀ l, constantCoeff (S l) = 0)
    (H : MvPowerSeries (Option α) Q) (K : β →₀ ℕ) (e : ℕ) :
    coeff (inlAddSingleInr K e) (subst (liftSubst S) H) = coeff K (subst S (coeffSlice e H)) := by
  classical
  have hsR : HasSubst (liftSubst S) := hasSubst_of_constantCoeff_zero fun o => by
    cases o with
    | none => simp [liftSubst]
    | some l => simp [liftSubst, constantCoeff_rename, hS]
  have hsS : HasSubst S := hasSubst_of_constantCoeff_zero hS
  rw [coeff_subst hsR, coeff_subst hsS]
  have h1 : ∀ d : Option α →₀ ℕ, coeff d H • coeff (inlAddSingleInr K e) (d.prod fun o k => liftSubst S o ^ k) =
      if d none = e then coeff d H • coeff K (∏ l, S l ^ d (some l)) else 0 := by
    intro d
    rw [prod_liftSubst_pow, coeff_inlAddSingleInr_X_pow_mul_rename]
    split_ifs <;> simp
  simp_rw [h1]
  rw [finsum_comp_of_injective_of_support_subset (someAddSingleNone_injective e) (g := someAddSingleNone e)]
  · refine finsum_congr fun I => ?_
    rw [if_pos (someAddSingleNone_none e I), coeff_coeffSlice]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun l => pow_zero _)]
    simp only [someAddSingleNone_some]
  · intro d hd
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hd
    obtain ⟨hde, -⟩ := hd
    refine ⟨Finsupp.comapDomain some d (Option.some_injective α).injOn, ?_⟩
    conv_rhs => rw [eq_someAddSingleNone d, hde]

end
end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
