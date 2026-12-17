import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusPresentation
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

section
variable {K : Type u} [Field K]

lemma coeff_mapDomain_rename {σ σ' : Type} {e : σ → σ'} (he : Function.Injective e) (F : MvPowerSeries σ K)
    (d₀ : σ →₀ ℕ) : coeff (Finsupp.mapDomain e d₀) (rename e F) = coeff d₀ F := by
  classical
  have h : ∃ d₁ : σ →₀ ℕ, Finsupp.mapDomain e d₁ = Finsupp.mapDomain e d₀ := ⟨d₀, rfl⟩
  show (if h : _ then _ else _) = _
  rw [dif_pos h]
  exact congrArg (fun d => coeff d F) (Finsupp.mapDomain_injective he h.choose_spec)

lemma coeff_rename_eq_zero_of_not_mem_range {σ σ' : Type} (e : σ → σ') (F : MvPowerSeries σ K)
    (d : σ' →₀ ℕ) (hd : d ∉ Set.range (Finsupp.mapDomain e)) : coeff d (rename e F) = 0 := by
  classical
  show (if h : _ then _ else _) = _
  rw [dif_neg]
  rintro ⟨d₀, h⟩
  exact hd ⟨d₀, h⟩

lemma rename_eq_mvPowerSeriesRename {σ σ' : Type} {e : σ → σ'} (he : Function.Injective e) (F : MvPowerSeries σ K) :
    haveI := Filter.tendstoCofinite_of_injective he
    rename e F = MvPowerSeries.rename e F := by
  have := Filter.tendstoCofinite_of_injective he
  ext d
  by_cases hd : d ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨d₀, rfl⟩ := hd
    rw [coeff_mapDomain_rename he]
    have : Finsupp.mapDomain e d₀ = Finsupp.embDomain ⟨e, he⟩ d₀ := by
      rw [Finsupp.embDomain_eq_mapDomain]; rfl
    rw [this]
    exact (coeff_embDomain_rename (R := K) ⟨e, he⟩ F d₀).symm
  · rw [coeff_rename_eq_zero_of_not_mem_range e F d hd, coeff_rename_eq_zero _ _ hd]

end

section
variable {K : Type u} [Field K]

lemma sumFinsuppEquivProdFinsupp_mapDomain_sumMap {σ₁ σ₂ τ₁ τ₂ : Type} (e₁ : σ₁ → τ₁) (e₂ : σ₂ → τ₂) (a : (σ₁ ⊕ σ₂) →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.mapDomain (Sum.map e₁ e₂) a) =
      (Finsupp.mapDomain e₁ (Finsupp.sumFinsuppEquivProdFinsupp a).1,
        Finsupp.mapDomain e₂ (Finsupp.sumFinsuppEquivProdFinsupp a).2) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => ext <;> simp
  | add x y hx hy =>
    ext z
    · have a := congrArg (fun p => p.1 z) hx
      have b := congrArg (fun p => p.1 z) hy
      simp only [Finsupp.fst_sumFinsuppEquivProdFinsupp] at a b ⊢
      rw [Finsupp.mapDomain_add, Finsupp.add_apply, a, b, ← Finsupp.add_apply, ← Finsupp.mapDomain_add]
      congr 2
      ext w; simp
    · have a := congrArg (fun p => p.2 z) hx
      have b := congrArg (fun p => p.2 z) hy
      simp only [Finsupp.snd_sumFinsuppEquivProdFinsupp] at a b ⊢
      rw [Finsupp.mapDomain_add, Finsupp.add_apply, a, b, ← Finsupp.add_apply, ← Finsupp.mapDomain_add]
      congr 2
      ext w; simp
  | single x n =>
    cases x <;> ext <;> simp [Finsupp.mapDomain_single, Finsupp.single_apply]

lemma composeExpansions_eq_rename_inl_of_eq_C {σ₁ σ₂ : Type} (t₁ : K → MvPowerSeries σ₁ K) (t₂ : K → MvPowerSeries σ₂ K) (y : K)
    (z₁ : t₁ 0 = 0) (h₂ : t₂ y = C y) : composeExpansions t₁ t₂ y = rename Sum.inl (t₁ y) := by
  classical
  ext d
  by_cases hd : d ∈ Set.range (Finsupp.mapDomain (Sum.inl : σ₁ → σ₁ ⊕ σ₂))
  · obtain ⟨d₀, rfl⟩ := hd
    rw [coeff_mapDomain_rename Sum.inl_injective]
    have : Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.mapDomain (Sum.inl : σ₁ → σ₁ ⊕ σ₂) d₀) = (d₀, 0) := by
      ext x <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.mapDomain_of_notMem_range]
    show coeff (Finsupp.sumFinsuppEquivProdFinsupp _).1 (t₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp _).2 (t₂ y))) = _
    rw [this, h₂]
    simp
  · rw [coeff_rename_eq_zero_of_not_mem_range _ _ _ hd]
    show coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (t₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (t₂ y))) = 0
    rw [h₂, coeff_C, if_neg, z₁, map_zero]
    intro h0
    apply hd
    refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp d).1, ?_⟩
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    ext x
    · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    · have := congrArg (fun p => p x) h0
      simp only [Finsupp.snd_sumFinsuppEquivProdFinsupp, Finsupp.coe_zero, Pi.zero_apply] at this
      simp [Finsupp.mapDomain_of_notMem_range, this]

end

section
variable {K K' : Type u} [Field K] [Field K']

lemma rename_C {σ σ' : Type} {e : σ → σ'} (he : Function.Injective e) (x : K) :
    rename e (C x : MvPowerSeries σ K) = C x := by
  have := Filter.tendstoCofinite_of_injective he
  rw [rename_eq_mvPowerSeriesRename he, MvPowerSeries.rename_C]

lemma composeExpansions_map_eq_rename_map {σ₁ σ₂ τ₁ τ₂ : Type} (i : K →+* K') {e₁ : σ₁ → τ₁} {e₂ : σ₂ → τ₂}
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (t₁ : K → MvPowerSeries σ₁ K) (t₂ : K → MvPowerSeries σ₂ K)
    (t₁' : K' → MvPowerSeries τ₁ K') (t₂' : K' → MvPowerSeries τ₂ K') (z₁ : t₁' 0 = 0)
    (H₁ : ∀ g, t₁' (i g) = rename e₁ (map i (t₁ g))) (H₂ : ∀ g, t₂' (i g) = rename e₂ (map i (t₂ g))) (f : K) :
    composeExpansions t₁' t₂' (i f) = rename (Sum.map e₁ e₂) (map i (composeExpansions t₁ t₂ f)) := by
  classical
  have hS : Function.Injective (Sum.map e₁ e₂) := Sum.map_injective.mpr ⟨h₁, h₂⟩
  ext d
  show coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (t₁' (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (t₂' (i f)))) = _
  by_cases hd : d ∈ Set.range (Finsupp.mapDomain (Sum.map e₁ e₂))
  · obtain ⟨a, rfl⟩ := hd
    rw [coeff_mapDomain_rename hS, coeff_map, sumFinsuppEquivProdFinsupp_mapDomain_sumMap, H₂, coeff_mapDomain_rename h₂, coeff_map, H₁,
      coeff_mapDomain_rename h₁, coeff_map]
    rfl
  · rw [coeff_rename_eq_zero_of_not_mem_range _ _ _ hd]
    by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 ∈ Set.range (Finsupp.mapDomain e₂)
    · obtain ⟨a2, ha2⟩ := h2
      rw [← ha2, H₂, coeff_mapDomain_rename h₂, coeff_map, H₁]
      by_cases h1 : (Finsupp.sumFinsuppEquivProdFinsupp d).1 ∈ Set.range (Finsupp.mapDomain e₁)
      · obtain ⟨a1, ha1⟩ := h1
        exfalso
        apply hd
        refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (a1, a2), ?_⟩
        apply Finsupp.sumFinsuppEquivProdFinsupp.injective
        rw [sumFinsuppEquivProdFinsupp_mapDomain_sumMap, Equiv.apply_symm_apply, ha1, ha2]
      · exact coeff_rename_eq_zero_of_not_mem_range _ _ _ h1
    · rw [H₂, coeff_rename_eq_zero_of_not_mem_range _ _ _ h2, z₁, map_zero]

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusPresentation
