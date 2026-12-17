import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LocalPrincipalizationOrCube
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RenameVariables
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CompositionExpansion
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SubstRename
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def compExpansionHom (hA : PowerSeriesMapProperties k) {σ σ' : Type} (τ₁ : PowerSeriesHom k K σ) (τ₂ : PowerSeriesHom k K σ') : PowerSeriesHom k K (σ ⊕ σ') :=
  Classical.choose (hA.exists_powerSeriesHom_compose τ₁ τ₂)

theorem mkHom_apply (hA : PowerSeriesMapProperties k) {σ σ' : Type} (τ₁ : PowerSeriesHom k K σ) (τ₂ : PowerSeriesHom k K σ') (f : K) :
    compExpansionHom hA τ₁ τ₂ f = compExpansion τ₁ τ₂ f := Classical.choose_spec (hA.exists_powerSeriesHom_compose τ₁ τ₂) f

def unitSumFinEquivFinSucc (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) :=
  (Equiv.sumComm Unit (Fin n)).trans ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm)

theorem finSuccSum_inr (n : ℕ) (b : Fin n) : unitSumFinEquivFinSucc n (Sum.inr b) = b.succ := by simp [unitSumFinEquivFinSucc]

noncomputable def iteratedCompExpansionHom (hA : PowerSeriesMapProperties k) : (n : ℕ) → (Fin n → PowerSeriesHom k K Unit) → PowerSeriesHom k K (Fin n)
  | 0, _ => Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.constantAlgHom k K (Fin 0)
  | n + 1, T => Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.renameVars (unitSumFinEquivFinSucc n) (compExpansionHom hA (T 0) (iteratedCompExpansionHom hA n fun b => T b.succ))

theorem productHom_zero (hA : PowerSeriesMapProperties k) (T : Fin 0 → PowerSeriesHom k K Unit) (f : K) : iteratedCompExpansionHom hA 0 T f = C f :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.apply_eq_C f

theorem productHom_succ (hA : PowerSeriesMapProperties k) (n : ℕ) (T : Fin (n + 1) → PowerSeriesHom k K Unit) (f : K) :
    iteratedCompExpansionHom hA (n + 1) T f = rename (unitSumFinEquivFinSucc n) (compExpansion (T 0) (iteratedCompExpansionHom hA n fun b => T b.succ) f) := by
  rw [iteratedCompExpansionHom, Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.renameVars_apply, mkHom_apply]

theorem productHom_mapsTo (hA : PowerSeriesMapProperties k) {R : Subalgebra k K} : ∀ (n : ℕ) (T : Fin n → PowerSeriesHom k K Unit),
    (∀ b, Preserves (T b) (R : Set K)) → Preserves (iteratedCompExpansionHom hA n T) (R : Set K)
  | 0, T, _ => by
    intro f hf d
    rw [productHom_zero, coeff_C]
    split_ifs
    · exact hf
    · exact R.zero_mem
  | n + 1, T, hT => by
    intro f hf d
    rw [productHom_succ, Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.coeff_rename_equiv]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.preserves_compExpansion (hT 0) (productHom_mapsTo hA n _ fun b => hT b.succ) f hf _

theorem isUnitMultiple_productHom (hA : PowerSeriesMapProperties k) {R : Subalgebra k K} {x : K} : ∀ (n : ℕ) (T : Fin n → PowerSeriesHom k K Unit),
    (∀ b, Preserves (T b) (R : Set K)) → (∀ b, IsUnitMultiple (R : Set K) (T b) x) → IsUnitMultiple (R : Set K) (iteratedCompExpansionHom hA n T) x
  | 0, T, _, _ => by
    refine ⟨1, fun d => ?_, by simp, by rw [productHom_zero, mul_one]⟩
    rw [coeff_one]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  | n + 1, T, hT, hS => by
    obtain ⟨u, hu, hu1, he⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.isUnitMultiple_compExpansion (T 0) (iteratedCompExpansionHom hA n fun b => T b.succ) (hT 0) (hS 0)
      (isUnitMultiple_productHom hA n _ (fun b => hT b.succ) fun b => hS b.succ)
    refine ⟨rename (unitSumFinEquivFinSucc n) u, fun d => ?_, ?_, ?_⟩
    · rw [Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.coeff_rename_equiv]; exact hu _
    · rw [constantCoeff_rename]; exact hu1
    · rw [productHom_succ, he, map_mul, rename_C]

theorem productHom_eq_C_of_forall_eq_C (hA : PowerSeriesMapProperties k) : ∀ (n : ℕ) (T : Fin n → PowerSeriesHom k K Unit) (g : K),
    (∀ b, T b g = C g) → iteratedCompExpansionHom hA n T g = C g
  | 0, T, g, _ => productHom_zero hA T g
  | n + 1, T, g, h => by
    rw [productHom_succ, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced.compExpansion_of_eq_C (T 0) _ g (productHom_eq_C_of_forall_eq_C hA n _ g fun b => h b.succ), h 0,
      rename_C, rename_C]

theorem apply_mul_eq_C_of_eq_zero_or_one {σ : Type} (τ : PowerSeriesHom k K σ) {g : K} (hg : τ g = C g) {c : K} (hc : c = 0 ∨ c = 1) :
    τ (g * c) = C (g * c) := by
  rcases hc with rfl | rfl
  · simp
  · rw [mul_one, hg]

theorem apply_coeff_C_mul_one_add_X_eq_C {σ σ' : Type} (τ : PowerSeriesHom k K σ) {g : K} (hg : τ g = C g) (j : σ') (e : σ' →₀ ℕ) :
    τ (coeff e (C g * (1 + X j) : MvPowerSeries σ' K)) = C (coeff e (C g * (1 + X j) : MvPowerSeries σ' K)) := by
  classical
  rw [coeff_C_mul, map_add, mul_add, map_add, map_add, apply_mul_eq_C_of_eq_zero_or_one τ hg, apply_mul_eq_C_of_eq_zero_or_one τ hg]
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_one]; split_ifs <;> simp

theorem productHom_eq_C_mul_one_add_X (hA : PowerSeriesMapProperties k) : ∀ (n : ℕ) (T : Fin n → PowerSeriesHom k K Unit) (g : K) (b₀ : Fin n),
    T b₀ g = C g * (1 + X ()) → (∀ b, b ≠ b₀ → T b g = C g) → iteratedCompExpansionHom hA n T g = C g * (1 + X b₀)
  | 0, _, _, b₀, _, _ => b₀.elim0
  | n + 1, T, g, b₀, h₀, h => by
    induction b₀ using Fin.cases with
    | zero =>
      rw [productHom_succ, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced.compExpansion_of_eq_C (T 0) _ g
        (productHom_eq_C_of_forall_eq_C hA n _ g fun b => h b.succ (Fin.succ_ne_zero b)), h₀]
      simp only [map_mul, map_add, map_one, rename_C, rename_X]
      rfl
    | succ b' =>
      have hT0 : T 0 g = C g := h 0 (Fin.succ_ne_zero b').symm
      have hIH := productHom_eq_C_mul_one_add_X hA n (fun b => T b.succ) g b' h₀ fun b hb => h b.succ fun hb' => hb (Fin.succ_injective _ hb')
      rw [productHom_succ, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced.compExpansion_of_forall_coeff_eq_C (T 0) _ g (fun e => by rw [hIH]; exact apply_coeff_C_mul_one_add_X_eq_C (T 0) hT0 b' e), hIH]
      simp only [map_mul, map_add, map_one, rename_C, rename_X]
      rw [Function.Embedding.inr_apply, finSuccSum_inr]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct
