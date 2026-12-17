import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionBlowupConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveCodimZero
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma sumFinsuppEquivProdFinsupp_single_inl {σ₁ σ₂ : Type} (i : σ₁) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl i : σ₁ ⊕ σ₂) 1) = (Finsupp.single i 1, 0) := by
  ext y
  · simp
  · simp

lemma sumFinsuppEquivProdFinsupp_single_inr {σ₁ σ₂ : Type} (j : σ₂) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr j : σ₁ ⊕ σ₂) 1) = (0, Finsupp.single j 1) := by
  ext y
  · simp
  · simp

lemma coeff_single_inl_composeExpansions {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (h₂ : ∀ f, constantCoeff (τ₂ f) = f) (f : K) (i : σ₁) :
    coeff (Finsupp.single (Sum.inl i) 1) (composeExpansions τ₁ τ₂ f) = coeff (Finsupp.single i 1) (τ₁ f) := by
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [sumFinsuppEquivProdFinsupp_single_inl]
  simp only [coeff_zero_eq_constantCoeff_apply, h₂]

lemma coeff_single_inr_composeExpansions {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (h₁ : ∀ f, constantCoeff (τ₁ f) = f) (f : K) (j : σ₂) :
    coeff (Finsupp.single (Sum.inr j) 1) (composeExpansions τ₁ τ₂ f) = coeff (Finsupp.single j 1) (τ₂ f) := by
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [sumFinsuppEquivProdFinsupp_single_inr]
  simp only [coeff_zero_eq_constantCoeff_apply, h₁]

lemma constantCoeff_composeExpansions {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (h₁ : ∀ f, constantCoeff (τ₁ f) = f) (h₂ : ∀ f, constantCoeff (τ₂ f) = f) (f : K) :
    constantCoeff (composeExpansions τ₁ τ₂ f) = f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  have : Finsupp.sumFinsuppEquivProdFinsupp (0 : (σ₁ ⊕ σ₂) →₀ ℕ) = (0, 0) := by
    ext y <;> simp
  rw [this]
  simp only [coeff_zero_eq_constantCoeff_apply, h₁, h₂]

lemma constantCoeff_expansionOfList (l : List (LocalPresentation vk K)) (f : K) : constantCoeff ((expansionOfList l).τ f) = f := by
  induction l generalizing f with
  | nil => exact constantCoeff_C _
  | cons p l ih => exact constantCoeff_composeExpansions _ _ p.id0 ih f

lemma exists_coeff_single_expansionOfList_eq_of_mem (l : List (LocalPresentation vk K)) (q : LocalPresentation vk K) (hq : q ∈ l) :
    ∃ ι : Fin q.N → (expansionOfList l).σ, ∀ f j,
      coeff (Finsupp.single (ι j) 1) ((expansionOfList l).τ f) = coeff (Finsupp.single j 1) (q.τ f) := by
  induction l with
  | nil => simp at hq
  | cons p l ih =>
    rcases List.mem_cons.1 hq with rfl | hq'
    · exact ⟨fun j => Sum.inl j, fun f j => coeff_single_inl_composeExpansions _ _ (constantCoeff_expansionOfList l) f j⟩
    · obtain ⟨ι, hι⟩ := ih hq'
      exact ⟨fun j => Sum.inr (ι j), fun f j => (coeff_single_inr_composeExpansions _ _ p.id0 f (ι j)).trans (hι f j)⟩

lemma logSubmersive_of_coeff_single_comp (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (s s' : PowerSeriesExpansion K) (φ : s.σ → s'.σ)
    (hφ : ∀ f v, coeff (Finsupp.single (φ v) 1) (s'.τ f) = coeff (Finsupp.single v 1) (s.τ f)) :
    LogSubmersive π R s → LogSubmersive π R s' := by
  rintro ⟨c, a, h⟩
  refine ⟨c, φ ∘ a, ?_⟩
  convert h using 3
  ext i l
  rcases i with i | i | i <;> simp [coeff_C_mul, hφ]

lemma logSubmersive_expansionOfList_of_mem_pair (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (l : List (LocalPresentation vk K)) (t p : LocalPresentation vk K)
    (ht : t ∈ l) (hp : p ∈ l) : LogSubmersive π R (expansionOfList [t, p]) → LogSubmersive π R (expansionOfList l) := by
  obtain ⟨ιt, ht'⟩ := exists_coeff_single_expansionOfList_eq_of_mem l t ht
  obtain ⟨ιp, hp'⟩ := exists_coeff_single_expansionOfList_eq_of_mem l p hp
  let φ : Fin t.N ⊕ (Fin p.N ⊕ (expansionOfList ([] : List (LocalPresentation vk K))).σ) → (expansionOfList l).σ :=
    Sum.elim ιt (Sum.elim ιp (fun e => (show Empty from e).elim))
  refine logSubmersive_of_coeff_single_comp π R (expansionOfList [t, p]) _ φ ?_
  intro f v
  rcases v with i | i | e
  · have h1 := coeff_single_inl_composeExpansions (σ₂ := (expansionOfList [p]).σ) t.τ (expansionOfList [p]).τ (constantCoeff_expansionOfList [p]) f i
    exact (ht' f i).trans h1.symm
  · have h1 := coeff_single_inr_composeExpansions (σ₁ := Fin t.N) t.τ (expansionOfList [p]).τ t.id0 f (Sum.inl i)
    have h2 := coeff_single_inl_composeExpansions (σ₂ := (expansionOfList ([] : List (LocalPresentation vk K))).σ) p.τ (expansionOfList []).τ (constantCoeff_expansionOfList []) f i
    exact (hp' f i).trans (h2.symm.trans h1.symm)
  · exact (show Empty from e).elim

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveCodimZero
