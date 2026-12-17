import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionUnderBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogSubmersions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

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

lemma coeff_single_inl_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (h₂ : ∀ f, constantCoeff (τ₂ f) = f) (f : K) (i : σ₁) :
    coeff (Finsupp.single (Sum.inl i) 1) (compExpansion τ₁ τ₂ f) = coeff (Finsupp.single i 1) (τ₁ f) := by
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [sumFinsuppEquivProdFinsupp_single_inl]
  simp only [coeff_zero_eq_constantCoeff_apply, h₂]

lemma coeff_single_inr_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (h₁ : ∀ f, constantCoeff (τ₁ f) = f) (f : K) (j : σ₂) :
    coeff (Finsupp.single (Sum.inr j) 1) (compExpansion τ₁ τ₂ f) = coeff (Finsupp.single j 1) (τ₂ f) := by
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [sumFinsuppEquivProdFinsupp_single_inr]
  simp only [coeff_zero_eq_constantCoeff_apply, h₁]

lemma constantCoeff_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (h₁ : ∀ f, constantCoeff (τ₁ f) = f) (h₂ : ∀ f, constantCoeff (τ₂ f) = f) (f : K) :
    constantCoeff (compExpansion τ₁ τ₂ f) = f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  have hz : Finsupp.sumFinsuppEquivProdFinsupp (0 : (σ₁ ⊕ σ₂) →₀ ℕ) = (0, 0) := by
    ext y <;> simp
  rw [hz]
  simp only [coeff_zero_eq_constantCoeff_apply, h₁, h₂]

lemma constantCoeff_wordExpansion (l : List (LocalPresentation k K)) (f : K) : constantCoeff ((wordExpansion l).τ f) = f := by
  induction l generalizing f with
  | nil => exact constantCoeff_C _
  | cons p l ih => exact constantCoeff_compExpansion _ _ p.id0 ih f

lemma exists_coeff_single_wordExpansion_eq (l : List (LocalPresentation k K)) (q : LocalPresentation k K) (hq : q ∈ l) :
    ∃ ι : Fin q.N → (wordExpansion l).σ, ∀ f j,
      coeff (Finsupp.single (ι j) 1) ((wordExpansion l).τ f) = coeff (Finsupp.single j 1) (q.τ f) := by
  induction l with
  | nil => simp at hq
  | cons p l ih =>
    rcases List.mem_cons.1 hq with rfl | hq'
    · exact ⟨fun j => Sum.inl j, fun f j => coeff_single_inl_compExpansion _ _ (constantCoeff_wordExpansion l) f j⟩
    · obtain ⟨ι, hι⟩ := ih hq'
      exact ⟨fun j => Sum.inr (ι j), fun f j => (coeff_single_inr_compExpansion _ _ p.id0 f (ι j)).trans (hι f j)⟩

lemma isLogSubmersive_of_coeff_single_comp_eq (π : IdealSheaf k K) (R : Subalgebra k K) (s s' : SeriesExpansion K) (φ : s.σ → s'.σ)
    (hφ : ∀ f v, coeff (Finsupp.single (φ v) 1) (s'.τ f) = coeff (Finsupp.single v 1) (s.τ f)) :
    IsLogSubmersive π R s → IsLogSubmersive π R s' := by
  rintro ⟨c, a, h⟩
  refine ⟨c, φ ∘ a, ?_⟩
  convert h using 3
  ext i l
  rcases i with i | i | i <;> simp [coeff_C_mul, hφ]

lemma isLogSubmersive_wordExpansion_of_pair (π : IdealSheaf k K) (R : Subalgebra k K) (l : List (LocalPresentation k K)) (t p : LocalPresentation k K)
    (ht : t ∈ l) (hp : p ∈ l) : IsLogSubmersive π R (wordExpansion [t, p]) → IsLogSubmersive π R (wordExpansion l) := by
  obtain ⟨ιt, ht'⟩ := exists_coeff_single_wordExpansion_eq l t ht
  obtain ⟨ιp, hp'⟩ := exists_coeff_single_wordExpansion_eq l p hp
  let φ : Fin t.N ⊕ (Fin p.N ⊕ (wordExpansion ([] : List (LocalPresentation k K))).σ) → (wordExpansion l).σ :=
    Sum.elim ιt (Sum.elim ιp (fun e => (show Empty from e).elim))
  refine isLogSubmersive_of_coeff_single_comp_eq π R (wordExpansion [t, p]) _ φ ?_
  intro f v
  rcases v with i | i | e
  · have h1 := coeff_single_inl_compExpansion (σ₂ := (wordExpansion [p]).σ) t.τ (wordExpansion [p]).τ (constantCoeff_wordExpansion [p]) f i
    exact (ht' f i).trans h1.symm
  · have h1 := coeff_single_inr_compExpansion (σ₁ := Fin t.N) t.τ (wordExpansion [p]).τ t.id0 f (Sum.inl i)
    have h2 := coeff_single_inl_compExpansion (σ₂ := (wordExpansion ([] : List (LocalPresentation k K))).σ) p.τ (wordExpansion []).τ (constantCoeff_wordExpansion []) f i
    exact (hp' f i).trans (h2.symm.trans h1.symm)
  · exact (show Empty from e).elim

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogSubmersions
