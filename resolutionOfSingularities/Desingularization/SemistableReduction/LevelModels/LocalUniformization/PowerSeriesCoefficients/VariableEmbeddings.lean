import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ExponentSplitting
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MoveCommutesWithBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

section
variable {K : Type*} [CommRing K] {σ σ' : Type}

abbrev inlEmbedding (σ σ' : Type) : σ ↪ σ ⊕ σ' := Function.Embedding.inl
abbrev inrEmbedding (σ σ' : Type) : σ' ↪ σ ⊕ σ' := Function.Embedding.inr

lemma splitExponent_embDomain_inlEmbedding (x : σ →₀ ℕ) : splitExponent (Finsupp.embDomain (inlEmbedding σ σ') x) = (x, 0) := by
  refine Prod.ext ?_ ?_ <;> ext y
  · show Finsupp.embDomain (inlEmbedding σ σ') x (inlEmbedding σ σ' y) = x y
    exact Finsupp.embDomain_apply_self _ _ _
  · show Finsupp.embDomain (inlEmbedding σ σ') x (Sum.inr y) = 0
    exact Finsupp.embDomain_of_notMem_range _ _ _ (by simp)

lemma splitExponent_embDomain_inrEmbedding (y : σ' →₀ ℕ) : splitExponent (Finsupp.embDomain (inrEmbedding σ σ') y) = (0, y) := by
  refine Prod.ext ?_ ?_ <;> ext x
  · show Finsupp.embDomain (inrEmbedding σ σ') y (Sum.inl x) = 0
    exact Finsupp.embDomain_of_notMem_range _ _ _ (by simp)
  · show Finsupp.embDomain (inrEmbedding σ σ') y (inrEmbedding σ σ' x) = y x
    exact Finsupp.embDomain_apply_self _ _ _

lemma eq_embDomain_inlEmbedding (d : (σ ⊕ σ') →₀ ℕ) (h : (splitExponent d).2 = 0) : d = Finsupp.embDomain (inlEmbedding σ σ') (splitExponent d).1 := by
  apply Finsupp.sumFinsuppEquivProdFinsupp.injective
  show splitExponent d = splitExponent _
  rw [splitExponent_embDomain_inlEmbedding]
  exact Prod.ext rfl h

lemma eq_embDomain_inrEmbedding (d : (σ ⊕ σ') →₀ ℕ) (h : (splitExponent d).1 = 0) : d = Finsupp.embDomain (inrEmbedding σ σ') (splitExponent d).2 := by
  apply Finsupp.sumFinsuppEquivProdFinsupp.injective
  show splitExponent d = splitExponent _
  rw [splitExponent_embDomain_inrEmbedding]
  exact Prod.ext h rfl

open Classical in
lemma coeff_rename_inlEmbedding (A : MvPowerSeries σ K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (rename (inlEmbedding σ σ') A) = if (splitExponent d).2 = 0 then coeff (splitExponent d).1 A else 0 := by
  split_ifs with h
  · conv_lhs => rw [eq_embDomain_inlEmbedding d h]
    exact coeff_embDomain_rename _ _ _
  · apply coeff_rename_eq_zero
    rintro ⟨x, hx⟩
    apply h
    rw [← hx, ← Finsupp.embDomain_eq_mapDomain, splitExponent_embDomain_inlEmbedding]

open Classical in
lemma coeff_rename_inrEmbedding (A : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (rename (inrEmbedding σ σ') A) = if (splitExponent d).1 = 0 then coeff (splitExponent d).2 A else 0 := by
  split_ifs with h
  · conv_lhs => rw [eq_embDomain_inrEmbedding d h]
    exact coeff_embDomain_rename _ _ _
  · apply coeff_rename_eq_zero
    rintro ⟨x, hx⟩
    apply h
    rw [← hx, ← Finsupp.embDomain_eq_mapDomain, splitExponent_embDomain_inrEmbedding]

lemma coeff_eq_zero_of_killCompl_inlEmbedding_eq_zero {W : MvPowerSeries (σ ⊕ σ') K} (h : killCompl (inlEmbedding σ σ') W = 0) (d : (σ ⊕ σ') →₀ ℕ)
    (hd : (splitExponent d).2 = 0) : coeff d W = 0 := by
  rw [eq_embDomain_inlEmbedding d hd, ← coeff_killCompl, h, map_zero]

lemma coeff_eq_of_killCompl_inrEmbedding_eq {W W' : MvPowerSeries (σ ⊕ σ') K} (h : killCompl (inrEmbedding σ σ') W = killCompl (inrEmbedding σ σ') W')
    (d : (σ ⊕ σ') →₀ ℕ) (hd : (splitExponent d).1 = 0) : coeff d W = coeff d W' := by
  rw [eq_embDomain_inrEmbedding d hd, ← coeff_killCompl, h, coeff_killCompl]

lemma killCompl_inrEmbedding_rename_inlEmbedding (A : MvPowerSeries σ K) :
    killCompl (inrEmbedding σ σ') (rename (inlEmbedding σ σ') A) = C (constantCoeff A) := by
  classical
  ext y
  rw [coeff_killCompl, coeff_rename_inlEmbedding, splitExponent_embDomain_inrEmbedding, coeff_C]
  by_cases h : y = 0 <;> simp [h, coeff_zero_eq_constantCoeff_apply]

lemma killCompl_inlEmbedding_X_inr (i : σ') : killCompl (inlEmbedding σ σ') (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ') K) = 0 :=
  killCompl_X_eq_zero (by simp)

lemma killCompl_inrEmbedding_X_inr (i : σ') : killCompl (inrEmbedding σ σ') (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ') K) = X i :=
  killCompl_X i

lemma mapCoeffsSum_C (φ : K →+* MvPowerSeries σ K) (a : K) :
    mapCoeffsSum (σ' := σ') φ (C a) = rename (inlEmbedding σ σ') (φ a) := by
  classical
  ext d
  rw [coeff_mapCoeffsSum, coeff_rename_inlEmbedding, coeff_C]
  split_ifs with h
  · rfl
  · rw [map_zero, map_zero]

lemma splitExponent_single_inr (j : σ') : splitExponent (Finsupp.single (Sum.inr j : σ ⊕ σ') 1) = (0, Finsupp.single j 1) := by
  rw [show Finsupp.single (Sum.inr j : σ ⊕ σ') 1 = Finsupp.embDomain (inrEmbedding σ σ') (Finsupp.single j 1) by
    rw [Finsupp.embDomain_single]; rfl, splitExponent_embDomain_inrEmbedding]

lemma mapCoeffsSum_X (φ : K →+* MvPowerSeries σ K) (j : σ') :
    mapCoeffsSum φ (X j) = (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ') K) := by
  classical
  ext d
  rw [coeff_mapCoeffsSum, coeff_X, coeff_X]
  have key : d = Finsupp.single (Sum.inr j) 1 ↔ (splitExponent d).1 = 0 ∧ (splitExponent d).2 = Finsupp.single j 1 := by
    constructor
    · rintro rfl
      rw [splitExponent_single_inr]
      exact ⟨rfl, rfl⟩
    · intro h
      apply Finsupp.sumFinsuppEquivProdFinsupp.injective
      show splitExponent d = splitExponent _
      rw [splitExponent_single_inr]
      exact Prod.ext h.1 h.2
  by_cases h2 : (splitExponent d).2 = Finsupp.single j 1
  · rw [if_pos h2, map_one, coeff_one]
    by_cases h1 : (splitExponent d).1 = 0
    · rw [if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
    · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
  · rw [if_neg h2, map_zero, map_zero, if_neg (fun h => h2 (key.1 h).2)]

noncomputable def mapCoeffsSumSwap (φ : K →+* MvPowerSeries σ' K) : MvPowerSeries σ K →+* MvPowerSeries (σ ⊕ σ') K :=
  (rename (Equiv.sumComm σ' σ)).toRingHom.comp (mapCoeffsSum φ)

lemma coeff_mapCoeffsSumSwap (φ : K →+* MvPowerSeries σ' K) (A : MvPowerSeries σ K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (mapCoeffsSumSwap φ A) = coeff (splitExponent d).2 (φ (coeff (splitExponent d).1 A)) := by
  let d' : (σ' ⊕ σ) →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm ((splitExponent d).2, (splitExponent d).1)
  have hd : d = Finsupp.embDomain (Equiv.sumComm σ' σ).toEmbedding d' := by
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    refine Prod.ext ?_ ?_ <;> ext y
    · show d (Sum.inl y) = Finsupp.embDomain (Equiv.sumComm σ' σ).toEmbedding d' ((Equiv.sumComm σ' σ).toEmbedding (Sum.inr y))
      exact (Finsupp.embDomain_apply_self (Equiv.sumComm σ' σ).toEmbedding d' (Sum.inr y)).symm
    · show d (Sum.inr y) = Finsupp.embDomain (Equiv.sumComm σ' σ).toEmbedding d' ((Equiv.sumComm σ' σ).toEmbedding (Sum.inl y))
      exact (Finsupp.embDomain_apply_self (Equiv.sumComm σ' σ).toEmbedding d' (Sum.inl y)).symm
  have h1 : coeff d (mapCoeffsSumSwap φ A) = coeff d' (mapCoeffsSum φ A) := by
    rw [hd]
    exact coeff_embDomain_rename (Equiv.sumComm σ' σ).toEmbedding (mapCoeffsSum φ A) d'
  rw [h1, coeff_mapCoeffsSum, splitExponent_symm_apply]

lemma mapCoeffsSumSwap_C (φ : K →+* MvPowerSeries σ' K) (a : K) :
    mapCoeffsSumSwap (σ := σ) φ (C a) = rename (inrEmbedding σ σ') (φ a) := by
  classical
  ext d
  rw [coeff_mapCoeffsSumSwap, coeff_rename_inrEmbedding, coeff_C]
  split_ifs with h
  · rfl
  · rw [map_zero, map_zero]

lemma killCompl_inrEmbedding_mapCoeffsSumSwap (φ : K →+* MvPowerSeries σ' K) (A : MvPowerSeries σ K) :
    killCompl (inrEmbedding σ σ') (mapCoeffsSumSwap φ A) = φ (constantCoeff A) := by
  ext y
  rw [coeff_killCompl, coeff_mapCoeffsSumSwap, splitExponent_embDomain_inrEmbedding, coeff_zero_eq_constantCoeff_apply]

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MoveCommutesWithBall
