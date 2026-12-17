import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SubstZeroRight
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SubstZeroRight
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

lemma hasCoeffsIn_X {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {τ : Type} (R : Subalgebra vk.integer K) (s : τ) :
    HasCoeffsIn (R : Set K) (X s : MvPowerSeries τ K) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

lemma exists_leftInverse_subst {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : PowerSeriesExtensionProperties vk) {K : Type u} [Field K] [Algebra k K] {σ σ' : Type}
    [Finite σ] [Finite σ'] (R : Subalgebra vk.integer K) (g : σ' → MvPowerSeries (σ ⊕ σ') K)
    (hg1 : ∀ i, HasCoeffsIn (R : Set K) (g i) ∧ ∀ d : (σ ⊕ σ') →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g i) = coeff d (X (Sum.inr i)))
    (hg2 : ∀ i, ∀ d : (σ ⊕ σ') →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g i) = 0) :
    ∃ c' : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') K, HasCoeffsInWithoutConstant (R : Set K) c' ∧
      (∀ F, subst c' (subst (Sum.elim (fun j => X (Sum.inl j)) g) F) = F) ∧
      (∀ j, c' (Sum.inl j) = X (Sum.inl j)) ∧
      ∀ i, ∀ d : (σ ⊕ σ') →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (c' (Sum.inr i)) = 0 := by
  classical
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite σ'
  set c : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') K := Sum.elim (fun j => X (Sum.inl j)) g with hcdef
  have hg0 : ∀ i, constantCoeff (g i) = 0 := by
    intro i
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hg2 i 0 (by simp)
  have hc0 : HasCoeffsInWithoutConstant (R : Set K) c := by
    intro s
    cases s with
    | inl j => exact ⟨hasCoeffsIn_X R _, by simp [c]⟩
    | inr i => exact ⟨(hg1 i).1, by simpa [c] using hg0 i⟩
  have hM : (Matrix.of fun u l => coeff (Finsupp.single (id l) 1) (c u)) = 1 := by
    ext u l
    simp only [Matrix.of_apply, id, Matrix.one_apply]
    cases u with
    | inl j =>
      by_cases h : l = Sum.inl j
      · subst h; simp [c]
      · rw [if_neg (Ne.symm h)]
        simp only [c, Sum.elim_inl, coeff_X]
        rw [if_neg]
        intro h'
        exact h ((Finsupp.single_left_inj one_ne_zero).mp h')
    | inr i =>
      cases l with
      | inl j' =>
        simp only [c, Sum.elim_inr]
        rw [hg2 i _ (by rw [snd_sumFinsuppEquivProdFinsupp_eq_zero_iff]; intro i''; simp)]
        simp
      | inr i' =>
        simp only [c, Sum.elim_inr]
        rw [(hg1 i).2 _ (by rw [fst_sumFinsuppEquivProdFinsupp_eq_zero_iff]; intro j; simp), coeff_X]
        by_cases h : i' = i
        · subst h; simp
        · rw [if_neg, if_neg]
          · intro h'; exact h (Sum.inr_injective h'.symm)
          · intro h'; exact h (Sum.inr_injective ((Finsupp.single_left_inj one_ne_zero).mp h'))
  have hdet : IsUnitIn R (Matrix.det (Matrix.of fun u l => coeff (Finsupp.single (id l) 1) (c u))) := by
    rw [hM, Matrix.det_one]
    exact ⟨R.one_mem, one_ne_zero, by simp⟩
  obtain ⟨c', hc'0, hinv⟩ := hB.inv c id hc0 hdet
  have hcS : HasSubst c := hasSubst_of_constantCoeff_zero (fun s => (hc0 s).2)
  have hc'S : HasSubst c' := hasSubst_of_constantCoeff_zero (fun s => (hc'0 s).2)
  have hl : ∀ j, c' (Sum.inl j) = X (Sum.inl j) := by
    intro j
    have h := hinv (X (Sum.inl j))
    rw [subst_X hcS] at h
    simp only [c, Sum.elim_inl] at h
    rwa [subst_X hc'S] at h
  refine ⟨c', hc'0, hinv, hl, ?_⟩
  set e : σ' → MvPowerSeries (σ ⊕ σ') K := fun i => subst substZeroRight (c' (Sum.inr i)) with hedef
  have hE : ∀ i, subst (Sum.elim (fun j => X (Sum.inl j)) e) (g i) = 0 := by
    intro i
    have h := hinv (X (Sum.inr i))
    rw [subst_X hcS] at h
    simp only [c, Sum.elim_inr] at h
    have h2 := congrArg (subst (substZeroRight (K := K) (σ := σ) (σ' := σ'))) h
    rw [subst_comp_subst_apply hc'S hasSubst_substZeroRight, subst_X hasSubst_substZeroRight] at h2
    have hfun : (fun s => subst substZeroRight (c' s)) = Sum.elim (fun j => X (Sum.inl j)) e := by
      funext s
      cases s with
      | inl j => rw [hl j, subst_X hasSubst_substZeroRight]; rfl
      | inr i => rfl
    rw [hfun] at h2
    simpa [substZeroRight] using h2
  have he0 : ∀ i, constantCoeff (e i) = 0 := by
    intro i
    rw [← coeff_zero_eq_constantCoeff_apply, hedef]
    simp only
    rw [coeff_subst_eq_of_snd_eq_zero _ 0 (by simp), coeff_zero_eq_constantCoeff_apply]
    exact (hc'0 _).2
  have hgh : ∀ i, ∀ d : (σ ⊕ σ') →₀ ℕ, coeff d (g i - X (Sum.inr i)) ≠ 0 →
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 ≠ 0 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 ≠ 0 := by
    intro i d hd
    refine ⟨fun h1 => hd ?_, fun h2 => hd ?_⟩
    · rw [map_sub, (hg1 i).2 d h1, sub_self]
    · rw [map_sub, hg2 i d h2, coeff_X, if_neg, sub_zero]
      rintro rfl
      rw [snd_sumFinsuppEquivProdFinsupp_eq_zero_iff] at h2
      simpa using h2 i
  have hez := eq_zero_of_subst_eq_zero g e hgh he0 hE
  intro i d hd
  rw [← coeff_subst_eq_of_snd_eq_zero _ d hd]
  have := congrFun hez i
  simp only [hedef] at this
  rw [this]
  simp

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SubstZeroRight
