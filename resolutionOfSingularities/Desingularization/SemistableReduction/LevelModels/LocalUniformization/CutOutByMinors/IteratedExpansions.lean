import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SeeingModelsOfCubes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RenameVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ComposeExpansions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ComposeExpansionsRenameSubst
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IteratedExpansion
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

noncomputable def composeExpansionsHom (hA : CoeffSpanProperties vk) {σ σ' : Type} (τ₁ : PowerSeriesHom vk K σ) (τ₂ : PowerSeriesHom vk K σ') : PowerSeriesHom vk K (σ ⊕ σ') :=
  Classical.choose (hA.exists_powerSeriesHom_compose τ₁ τ₂)

theorem doubleExpansionHom_apply (hA : CoeffSpanProperties vk) {σ σ' : Type} (τ₁ : PowerSeriesHom vk K σ) (τ₂ : PowerSeriesHom vk K σ') (f : K) :
    composeExpansionsHom hA τ₁ τ₂ f = composeExpansions τ₁ τ₂ f := Classical.choose_spec (hA.exists_powerSeriesHom_compose τ₁ τ₂) f

def unitSumFinEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) :=
  (Equiv.sumComm Unit (Fin n)).trans ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm)

theorem consEquiv_inr (n : ℕ) (b : Fin n) : unitSumFinEquiv n (Sum.inr b) = b.succ := by simp [unitSumFinEquiv]

noncomputable def iteratedComposeExpansions (hA : CoeffSpanProperties vk) : (n : ℕ) → (Fin n → PowerSeriesHom vk K Unit) → PowerSeriesHom vk K (Fin n)
  | 0, _ => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.constantAlgHom k K (Fin 0)
  | n + 1, T => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RenameVariables.renameVars (unitSumFinEquiv n) (composeExpansionsHom hA (T 0) (iteratedComposeExpansions hA n fun b => T b.succ))

theorem iteratedExpansion_zero (hA : CoeffSpanProperties vk) (T : Fin 0 → PowerSeriesHom vk K Unit) (f : K) : iteratedComposeExpansions hA 0 T f = C f :=
  Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.constantAlgHom_apply f

theorem iteratedExpansion_succ (hA : CoeffSpanProperties vk) (n : ℕ) (T : Fin (n + 1) → PowerSeriesHom vk K Unit) (f : K) :
    iteratedComposeExpansions hA (n + 1) T f = rename (unitSumFinEquiv n) (composeExpansions (T 0) (iteratedComposeExpansions hA n fun b => T b.succ) f) := by
  rw [iteratedComposeExpansions, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RenameVariables.renameVars_apply, doubleExpansionHom_apply]

theorem mapsCoeffsInto_iteratedExpansion (hA : CoeffSpanProperties vk) {R : Subalgebra vk.integer K} : ∀ (n : ℕ) (T : Fin n → PowerSeriesHom vk K Unit),
    (∀ b, MapsCoeffsInto (T b) (R : Set K)) → MapsCoeffsInto (iteratedComposeExpansions hA n T) (R : Set K)
  | 0, T, _ => by
    intro f hf d
    rw [iteratedExpansion_zero, coeff_C]
    split_ifs
    · exact hf
    · exact R.zero_mem
  | n + 1, T, hT => by
    intro f hf d
    rw [iteratedExpansion_succ, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RenameVariables.coeff_rename_equiv]
    exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.mapsCoeffsInto_composeExpansions_of_mapsCoeffsInto (hT 0) (mapsCoeffsInto_iteratedExpansion hA n _ fun b => hT b.succ) f hf _

theorem scalesByUnit_iteratedComposeExpansions (hA : CoeffSpanProperties vk) {R : Subalgebra vk.integer K} {x : K} : ∀ (n : ℕ) (T : Fin n → PowerSeriesHom vk K Unit),
    (∀ b, MapsCoeffsInto (T b) (R : Set K)) → (∀ b, ScalesByUnit (R : Set K) (T b) x) → ScalesByUnit (R : Set K) (iteratedComposeExpansions hA n T) x
  | 0, T, _, _ => by
    refine ⟨1, fun d => ?_, by simp, by rw [iteratedExpansion_zero, mul_one]⟩
    rw [coeff_one]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  | n + 1, T, hT, hS => by
    obtain ⟨u, hu, hu1, he⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.composeExpansions_multipliesByUnit (T 0) (iteratedComposeExpansions hA n fun b => T b.succ) (hT 0) (hS 0)
      (scalesByUnit_iteratedComposeExpansions hA n _ (fun b => hT b.succ) fun b => hS b.succ)
    refine ⟨rename (unitSumFinEquiv n) u, fun d => ?_, ?_, ?_⟩
    · rw [Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RenameVariables.coeff_rename_equiv]; exact hu _
    · rw [constantCoeff_rename]; exact hu1
    · rw [iteratedExpansion_succ, he, map_mul, rename_C]

theorem iteratedExpansion_eq_C_of_forall_eq_C (hA : CoeffSpanProperties vk) : ∀ (n : ℕ) (T : Fin n → PowerSeriesHom vk K Unit) (g : K),
    (∀ b, T b g = C g) → iteratedComposeExpansions hA n T g = C g
  | 0, T, g, _ => iteratedExpansion_zero hA T g
  | n + 1, T, g, h => by
    rw [iteratedExpansion_succ, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusCommutationLiftsToCube.composeExpansions_of_eq_C (T 0) _ g (iteratedExpansion_eq_C_of_forall_eq_C hA n _ g fun b => h b.succ), h 0,
      rename_C, rename_C]

theorem apply_mul_eq_C_of_eq_zero_or_one {σ : Type} (τ : PowerSeriesHom vk K σ) {g : K} (hg : τ g = C g) {c : K} (hc : c = 0 ∨ c = 1) :
    τ (g * c) = C (g * c) := by
  rcases hc with rfl | rfl
  · simp
  · rw [mul_one, hg]

theorem apply_coeff_C_mul_one_add_X_eq_C {σ σ' : Type} (τ : PowerSeriesHom vk K σ) {g : K} (hg : τ g = C g) (j : σ') (e : σ' →₀ ℕ) :
    τ (coeff e (C g * (1 + X j) : MvPowerSeries σ' K)) = C (coeff e (C g * (1 + X j) : MvPowerSeries σ' K)) := by
  classical
  rw [coeff_C_mul, map_add, mul_add, map_add, map_add, apply_mul_eq_C_of_eq_zero_or_one τ hg, apply_mul_eq_C_of_eq_zero_or_one τ hg]
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_one]; split_ifs <;> simp

theorem iteratedExpansion_eq_C_mul_one_add_X (hA : CoeffSpanProperties vk) : ∀ (n : ℕ) (T : Fin n → PowerSeriesHom vk K Unit) (g : K) (b₀ : Fin n),
    T b₀ g = C g * (1 + X ()) → (∀ b, b ≠ b₀ → T b g = C g) → iteratedComposeExpansions hA n T g = C g * (1 + X b₀)
  | 0, _, _, b₀, _, _ => b₀.elim0
  | n + 1, T, g, b₀, h₀, h => by
    induction b₀ using Fin.cases with
    | zero =>
      rw [iteratedExpansion_succ, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusCommutationLiftsToCube.composeExpansions_of_eq_C (T 0) _ g
        (iteratedExpansion_eq_C_of_forall_eq_C hA n _ g fun b => h b.succ (Fin.succ_ne_zero b)), h₀]
      simp only [map_mul, map_add, map_one, rename_C, rename_X]
      rfl
    | succ b' =>
      have hT0 : T 0 g = C g := h 0 (Fin.succ_ne_zero b').symm
      have hIH := iteratedExpansion_eq_C_mul_one_add_X hA n (fun b => T b.succ) g b' h₀ fun b hb => h b.succ fun hb' => hb (Fin.succ_injective _ hb')
      rw [iteratedExpansion_succ, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusCommutationLiftsToCube.composeExpansions_of_forall_coeff_eq_C (T 0) _ g (fun e => by rw [hIH]; exact apply_coeff_C_mul_one_add_X_eq_C (T 0) hT0 b' e), hIH]
      simp only [map_mul, map_add, map_one, rename_C, rename_X]
      rw [Function.Embedding.inr_apply, consEquiv_inr]

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IteratedExpansion
