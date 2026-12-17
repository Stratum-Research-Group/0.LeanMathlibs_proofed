import Desingularization.SemistableReduction.SeriesFamilies.SubstCoeffs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.TranslationBallCommutes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels

section
variable {K : Type*} [CommRing K] {σ σ' : Type}

abbrev embInl (σ σ' : Type) : σ ↪ σ ⊕ σ' := Function.Embedding.inl
abbrev embInr (σ σ' : Type) : σ' ↪ σ ⊕ σ' := Function.Embedding.inr

lemma splitExponent_embDomain_embInl (x : σ →₀ ℕ) : splitExponent (Finsupp.embDomain (embInl σ σ') x) = (x, 0) := by
  refine Prod.ext ?_ ?_ <;> ext y
  · show Finsupp.embDomain (embInl σ σ') x (embInl σ σ' y) = x y
    exact Finsupp.embDomain_apply_self _ _ _
  · show Finsupp.embDomain (embInl σ σ') x (Sum.inr y) = 0
    exact Finsupp.embDomain_of_notMem_range _ _ _ (by simp)

lemma splitExponent_embDomain_embInr (y : σ' →₀ ℕ) : splitExponent (Finsupp.embDomain (embInr σ σ') y) = (0, y) := by
  refine Prod.ext ?_ ?_ <;> ext x
  · show Finsupp.embDomain (embInr σ σ') y (Sum.inl x) = 0
    exact Finsupp.embDomain_of_notMem_range _ _ _ (by simp)
  · show Finsupp.embDomain (embInr σ σ') y (embInr σ σ' x) = y x
    exact Finsupp.embDomain_apply_self _ _ _

lemma eq_embDomain_embInl_of_snd_eq_zero (d : (σ ⊕ σ') →₀ ℕ) (h : (splitExponent d).2 = 0) : d = Finsupp.embDomain (embInl σ σ') (splitExponent d).1 := by
  apply Finsupp.sumFinsuppEquivProdFinsupp.injective
  show splitExponent d = splitExponent _
  rw [splitExponent_embDomain_embInl]; exact Prod.ext rfl h

lemma eq_embDomain_embInr_of_fst_eq_zero (d : (σ ⊕ σ') →₀ ℕ) (h : (splitExponent d).1 = 0) : d = Finsupp.embDomain (embInr σ σ') (splitExponent d).2 := by
  apply Finsupp.sumFinsuppEquivProdFinsupp.injective
  show splitExponent d = splitExponent _
  rw [splitExponent_embDomain_embInr]; exact Prod.ext h rfl

open Classical in
lemma coeff_rename_embInl (A : MvPowerSeries σ K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (rename (embInl σ σ') A) = if (splitExponent d).2 = 0 then coeff (splitExponent d).1 A else 0 := by
  split_ifs with h
  · conv_lhs => rw [eq_embDomain_embInl_of_snd_eq_zero d h]
    exact coeff_embDomain_rename _ _ _
  · apply coeff_rename_eq_zero
    rintro ⟨x, hx⟩
    apply h
    rw [← hx, ← Finsupp.embDomain_eq_mapDomain, splitExponent_embDomain_embInl]

open Classical in
lemma coeff_rename_embInr (A : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (rename (embInr σ σ') A) = if (splitExponent d).1 = 0 then coeff (splitExponent d).2 A else 0 := by
  split_ifs with h
  · conv_lhs => rw [eq_embDomain_embInr_of_fst_eq_zero d h]
    exact coeff_embDomain_rename _ _ _
  · apply coeff_rename_eq_zero
    rintro ⟨x, hx⟩
    apply h
    rw [← hx, ← Finsupp.embDomain_eq_mapDomain, splitExponent_embDomain_embInr]

lemma coeff_eq_zero_of_killCompl_embInl_eq_zero {W : MvPowerSeries (σ ⊕ σ') K} (h : killCompl (embInl σ σ') W = 0) (d : (σ ⊕ σ') →₀ ℕ)
    (hd : (splitExponent d).2 = 0) : coeff d W = 0 := by
  rw [eq_embDomain_embInl_of_snd_eq_zero d hd, ← coeff_killCompl, h, map_zero]

lemma coeff_eq_of_killCompl_embInr_eq {W W' : MvPowerSeries (σ ⊕ σ') K} (h : killCompl (embInr σ σ') W = killCompl (embInr σ σ') W')
    (d : (σ ⊕ σ') →₀ ℕ) (hd : (splitExponent d).1 = 0) : coeff d W = coeff d W' := by
  rw [eq_embDomain_embInr_of_fst_eq_zero d hd, ← coeff_killCompl, h, coeff_killCompl]

lemma killCompl_embInr_rename_embInl (A : MvPowerSeries σ K) :
    killCompl (embInr σ σ') (rename (embInl σ σ') A) = C (constantCoeff A) := by
  classical
  ext y
  rw [coeff_killCompl, coeff_rename_embInl, splitExponent_embDomain_embInr, coeff_C]
  by_cases h : y = 0 <;> simp [h, coeff_zero_eq_constantCoeff_apply]

lemma killCompl_embInl_X_inr (i : σ') : killCompl (embInl σ σ') (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ') K) = 0 :=
  killCompl_X_eq_zero (by simp)

lemma killCompl_embInr_X_inr (i : σ') : killCompl (embInr σ σ') (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ') K) = X i :=
  killCompl_X i

lemma substCoeffs_C (φ : K →+* MvPowerSeries σ K) (a : K) :
    substCoeffs (σ' := σ') φ (C a) = rename (embInl σ σ') (φ a) := by
  classical
  ext d
  rw [coeff_substCoeffs, coeff_rename_embInl, coeff_C]
  split_ifs with h
  · rfl
  · rw [map_zero, map_zero]

lemma splitExponent_single_inr (j : σ') : splitExponent (Finsupp.single (Sum.inr j : σ ⊕ σ') 1) = (0, Finsupp.single j 1) := by
  rw [show Finsupp.single (Sum.inr j : σ ⊕ σ') 1 = Finsupp.embDomain (embInr σ σ') (Finsupp.single j 1) by
    rw [Finsupp.embDomain_single]; rfl, splitExponent_embDomain_embInr]

lemma substCoeffs_X (φ : K →+* MvPowerSeries σ K) (j : σ') :
    substCoeffs φ (X j) = (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ') K) := by
  classical
  ext d
  rw [coeff_substCoeffs, coeff_X, coeff_X]
  have key : d = Finsupp.single (Sum.inr j) 1 ↔ (splitExponent d).1 = 0 ∧ (splitExponent d).2 = Finsupp.single j 1 := by
    constructor
    · rintro rfl; rw [splitExponent_single_inr]; exact ⟨rfl, rfl⟩
    · intro h
      apply Finsupp.sumFinsuppEquivProdFinsupp.injective
      show splitExponent d = splitExponent _
      rw [splitExponent_single_inr]; exact Prod.ext h.1 h.2
  by_cases h2 : (splitExponent d).2 = Finsupp.single j 1
  · rw [if_pos h2, map_one, coeff_one]
    by_cases h1 : (splitExponent d).1 = 0
    · rw [if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
    · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
  · rw [if_neg h2, map_zero, map_zero, if_neg (fun h => h2 (key.1 h).2)]

noncomputable def substCoeffsSwap (φ : K →+* MvPowerSeries σ' K) : MvPowerSeries σ K →+* MvPowerSeries (σ ⊕ σ') K :=
  (rename (Equiv.sumComm σ' σ)).toRingHom.comp (substCoeffs φ)

lemma coeff_substCoeffsSwap (φ : K →+* MvPowerSeries σ' K) (A : MvPowerSeries σ K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (substCoeffsSwap φ A) = coeff (splitExponent d).2 (φ (coeff (splitExponent d).1 A)) := by
  let d' : (σ' ⊕ σ) →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm ((splitExponent d).2, (splitExponent d).1)
  have hd : d = Finsupp.embDomain (Equiv.sumComm σ' σ).toEmbedding d' := by
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    refine Prod.ext ?_ ?_ <;> ext y
    · show d (Sum.inl y) = Finsupp.embDomain (Equiv.sumComm σ' σ).toEmbedding d' ((Equiv.sumComm σ' σ).toEmbedding (Sum.inr y))
      exact (Finsupp.embDomain_apply_self (Equiv.sumComm σ' σ).toEmbedding d' (Sum.inr y)).symm
    · show d (Sum.inr y) = Finsupp.embDomain (Equiv.sumComm σ' σ).toEmbedding d' ((Equiv.sumComm σ' σ).toEmbedding (Sum.inl y))
      exact (Finsupp.embDomain_apply_self (Equiv.sumComm σ' σ).toEmbedding d' (Sum.inl y)).symm
  have h1 : coeff d (substCoeffsSwap φ A) = coeff d' (substCoeffs φ A) := by
    rw [hd]
    exact coeff_embDomain_rename (Equiv.sumComm σ' σ).toEmbedding (substCoeffs φ A) d'
  rw [h1, coeff_substCoeffs, splitExponent_sumFinsuppEquivProdFinsupp_symm]

lemma substCoeffsSwap_C (φ : K →+* MvPowerSeries σ' K) (a : K) :
    substCoeffsSwap (σ := σ) φ (C a) = rename (embInr σ σ') (φ a) := by
  classical
  ext d
  rw [coeff_substCoeffsSwap, coeff_rename_embInr, coeff_C]
  split_ifs with h
  · rfl
  · rw [map_zero, map_zero]

lemma killCompl_embInr_substCoeffsSwap (φ : K →+* MvPowerSeries σ' K) (A : MvPowerSeries σ K) :
    killCompl (embInr σ σ') (substCoeffsSwap φ A) = φ (constantCoeff A) := by
  ext y
  rw [coeff_killCompl, coeff_substCoeffsSwap, splitExponent_embDomain_embInr, coeff_zero_eq_constantCoeff_apply]

end
end Desingularization.SemistableReduction.BallFamilies.TranslationBallCommutes
