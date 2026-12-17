import Desingularization.SemistableReduction.SncBlowups.CubeLocalUniformization
import Desingularization.SemistableReduction.SncBlowups.RenameVariables
import Desingularization.SemistableReduction.SeriesFamilies.CompExpand
import Desingularization.SemistableReduction.SeriesFamilies.SubstRenameCompatibility
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.TorusCarriedAndCubeTorusProduct
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def compExpandAlgHom (hA : CoeffSpanProperties k) {σ σ' : Type} (τ₁ : SeriesAlgHom k K σ) (τ₂ : SeriesAlgHom k K σ') : SeriesAlgHom k K (σ ⊕ σ') :=
  Classical.choose (hA.exists_powerSeriesHom_compose τ₁ τ₂)

theorem bundledProduct_apply (hA : CoeffSpanProperties k) {σ σ' : Type} (τ₁ : SeriesAlgHom k K σ) (τ₂ : SeriesAlgHom k K σ') (f : K) :
    compExpandAlgHom hA τ₁ τ₂ f = compExpand τ₁ τ₂ f := Classical.choose_spec (hA.exists_powerSeriesHom_compose τ₁ τ₂) f

def unitSumFinEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) :=
  (Equiv.sumComm Unit (Fin n)).trans ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm)

theorem sumSuccEquiv_inr (n : ℕ) (b : Fin n) : unitSumFinEquiv n (Sum.inr b) = b.succ := by simp [unitSumFinEquiv]

noncomputable def iterCompExpand (hA : CoeffSpanProperties k) : (n : ℕ) → (Fin n → SeriesAlgHom k K Unit) → SeriesAlgHom k K (Fin n)
  | 0, _ => Desingularization.SemistableReduction.BallFamilies.FlattenSeries.constantSeriesAlgHom k K (Fin 0)
  | n + 1, T => Desingularization.SemistableReduction.SingularLocusIdeals.Rename.rename (unitSumFinEquiv n) (compExpandAlgHom hA (T 0) (iterCompExpand hA n fun b => T b.succ))

theorem iteratedProduct_zero (hA : CoeffSpanProperties k) (T : Fin 0 → SeriesAlgHom k K Unit) (f : K) : iterCompExpand hA 0 T f = C f :=
  Desingularization.SemistableReduction.BallFamilies.FlattenSeries.constantSeriesAlgHom_apply f

theorem iteratedProduct_succ (hA : CoeffSpanProperties k) (n : ℕ) (T : Fin (n + 1) → SeriesAlgHom k K Unit) (f : K) :
    iterCompExpand hA (n + 1) T f = rename (unitSumFinEquiv n) (compExpand (T 0) (iterCompExpand hA n fun b => T b.succ) f) := by
  rw [iterCompExpand, Desingularization.SemistableReduction.SingularLocusIdeals.Rename.rename_apply, bundledProduct_apply]

theorem iteratedProduct_preserves (hA : CoeffSpanProperties k) {R : Subalgebra k K} : ∀ (n : ℕ) (T : Fin n → SeriesAlgHom k K Unit),
    (∀ b, PreservesCoeffs (T b) (R : Set K)) → PreservesCoeffs (iterCompExpand hA n T) (R : Set K)
  | 0, T, _ => by
    intro f hf d
    rw [iteratedProduct_zero, coeff_C]
    split_ifs
    · exact hf
    · exact R.zero_mem
  | n + 1, T, hT => by
    intro f hf d
    rw [iteratedProduct_succ, Desingularization.SemistableReduction.SingularLocusIdeals.Rename.coeff_rename_equiv]
    exact Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_preservesCoeffs (hT 0) (iteratedProduct_preserves hA n _ fun b => hT b.succ) f hf _

theorem mapsToUnitMultiple_iterCompExpand (hA : CoeffSpanProperties k) {R : Subalgebra k K} {x : K} : ∀ (n : ℕ) (T : Fin n → SeriesAlgHom k K Unit),
    (∀ b, PreservesCoeffs (T b) (R : Set K)) → (∀ b, MapsToUnitMultiple (R : Set K) (T b) x) → MapsToUnitMultiple (R : Set K) (iterCompExpand hA n T) x
  | 0, T, _, _ => by
    refine ⟨1, fun d => ?_, by simp, by rw [iteratedProduct_zero, mul_one]⟩
    rw [coeff_one]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  | n + 1, T, hT, hS => by
    obtain ⟨u, hu, hu1, he⟩ := Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_mapsToUnitMultiple (T 0) (iterCompExpand hA n fun b => T b.succ) (hT 0) (hS 0)
      (mapsToUnitMultiple_iterCompExpand hA n _ (fun b => hT b.succ) fun b => hS b.succ)
    refine ⟨rename (unitSumFinEquiv n) u, fun d => ?_, ?_, ?_⟩
    · rw [Desingularization.SemistableReduction.SingularLocusIdeals.Rename.coeff_rename_equiv]; exact hu _
    · rw [constantCoeff_rename]; exact hu1
    · rw [iteratedProduct_succ, he, map_mul, rename_C]

theorem iteratedProduct_eq_C_of_forall_eq_C (hA : CoeffSpanProperties k) : ∀ (n : ℕ) (T : Fin n → SeriesAlgHom k K Unit) (g : K),
    (∀ b, T b g = C g) → iterCompExpand hA n T g = C g
  | 0, T, g, _ => iteratedProduct_zero hA T g
  | n + 1, T, g, h => by
    rw [iteratedProduct_succ, Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.compExpand_of_eq_C (T 0) _ g (iteratedProduct_eq_C_of_forall_eq_C hA n _ g fun b => h b.succ), h 0,
      rename_C, rename_C]

theorem map_mul_eq_C_of_eq_zero_or_one {σ : Type} (τ : SeriesAlgHom k K σ) {g : K} (hg : τ g = C g) {c : K} (hc : c = 0 ∨ c = 1) :
    τ (g * c) = C (g * c) := by
  rcases hc with rfl | rfl
  · simp
  · rw [mul_one, hg]

theorem map_coeff_C_mul_one_add_X_of_map_eq_C {σ σ' : Type} (τ : SeriesAlgHom k K σ) {g : K} (hg : τ g = C g) (j : σ') (e : σ' →₀ ℕ) :
    τ (coeff e (C g * (1 + X j) : MvPowerSeries σ' K)) = C (coeff e (C g * (1 + X j) : MvPowerSeries σ' K)) := by
  classical
  rw [coeff_C_mul, map_add, mul_add, map_add, map_add, map_mul_eq_C_of_eq_zero_or_one τ hg, map_mul_eq_C_of_eq_zero_or_one τ hg]
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_one]; split_ifs <;> simp

theorem iteratedProduct_eq_C_mul_one_add_X (hA : CoeffSpanProperties k) : ∀ (n : ℕ) (T : Fin n → SeriesAlgHom k K Unit) (g : K) (b₀ : Fin n),
    T b₀ g = C g * (1 + X ()) → (∀ b, b ≠ b₀ → T b g = C g) → iterCompExpand hA n T g = C g * (1 + X b₀)
  | 0, _, _, b₀, _, _ => b₀.elim0
  | n + 1, T, g, b₀, h₀, h => by
    induction b₀ using Fin.cases with
    | zero =>
      rw [iteratedProduct_succ, Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.compExpand_of_eq_C (T 0) _ g
        (iteratedProduct_eq_C_of_forall_eq_C hA n _ g fun b => h b.succ (Fin.succ_ne_zero b)), h₀]
      simp only [map_mul, map_add, map_one, rename_C, rename_X]
      rfl
    | succ b' =>
      have hT0 : T 0 g = C g := h 0 (Fin.succ_ne_zero b').symm
      have hIH := iteratedProduct_eq_C_mul_one_add_X hA n (fun b => T b.succ) g b' h₀ fun b hb => h b.succ fun hb' => hb (Fin.succ_injective _ hb')
      rw [iteratedProduct_succ, Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.compExpand_of_expand_coeff_eq_C (T 0) _ g (fun e => by rw [hIH]; exact map_coeff_C_mul_one_add_X_of_map_eq_C (T 0) hT0 b' e), hIH]
      simp only [map_mul, map_add, map_one, rename_C, rename_X]
      rw [Function.Embedding.inr_apply, sumSuccEquiv_inr]

end Desingularization.SemistableReduction.SingularLocusIdeals.TorusCarriedAndCubeTorusProduct
