import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RescaleComposition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

noncomputable def translate {τ : Type} (a : K) (b : Bool) (Y : MvPowerSeries τ K) : MvPowerSeries τ K :=
  if b then C a * (1 + Y) else C a + Y

theorem rename_translate {τ τ' : Type} (f : τ → τ') [Filter.TendstoCofinite f] (a : K) (b : Bool) (Y : MvPowerSeries τ K) :
    rename f (translate a b Y) = translate a b (rename f Y) := by
  cases b <;> simp [translate, map_mul, map_add]

theorem killCompl_translate {τ τ' : Type} (e : τ ↪ τ') (a : K) (b : Bool) (Y : MvPowerSeries τ' K) :
    killCompl e (translate a b Y) = translate a b (killCompl e Y) := by
  cases b <;> simp [translate, map_mul, map_add, killCompl_C]

theorem translate_zero {τ : Type} (a : K) (b : Bool) : translate a b (0 : MvPowerSeries τ K) = C a := by
  cases b <;> simp [translate]

theorem hasCoeffsIn_C {τ : Type} (S : Subalgebra vk.integer K) {a : K} (ha : a ∈ S) : HasCoeffsIn (S : Set K) (C a : MvPowerSeries τ K) := by
  classical
  intro d; rw [coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem

theorem hasCoeffsIn_X {τ : Type} (S : Subalgebra vk.integer K) (j : τ) : HasCoeffsIn (S : Set K) (X j : MvPowerSeries τ K) := by
  classical
  intro d; rw [coeff_X]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem hasCoeffsIn_add {τ : Type} {S : Subalgebra vk.integer K} {F G : MvPowerSeries τ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F + G) := by
  intro d; rw [map_add]; exact S.add_mem (hF d) (hG d)

theorem hasCoeffsIn_translate_X {τ : Type} (S : Subalgebra vk.integer K) {a : K} (ha : a ∈ S) (b : Bool) (j : τ) :
    HasCoeffsIn (S : Set K) (translate a b (X j : MvPowerSeries τ K)) := by
  cases b
  · exact hasCoeffsIn_add (hasCoeffsIn_C S ha) (hasCoeffsIn_X S j)
  · exact hasCoeffsIn_mul (hasCoeffsIn_C S ha) (hasCoeffsIn_add (hasCoeffsIn_one S) (hasCoeffsIn_X S j))

noncomputable def constantAlgHom {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] (τ : Type) : PowerSeriesHom vk K τ :=
  (Algebra.ofId K (MvPowerSeries τ K)).restrictScalars k

theorem constantAlgHom_apply {τ : Type} (f : K) : constantAlgHom vk τ f = C f := by
  simp [constantAlgHom, MvPowerSeries.algebraMap_apply]

theorem rescale_C {τ : Type} (v a : K) : rescale (fun _ => v) (C a : MvPowerSeries τ K) = C a := by
  classical
  ext d
  rw [coeff_rescale_const, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem constantCoeff_rescale {τ : Type} (v : K) (F : MvPowerSeries τ K) :
    constantCoeff (rescale (fun _ => v) F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale_const, map_zero Finsupp.degree, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

def unitSumFinEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => Fin.last n) Fin.castSucc
  invFun j := if h : (j : ℕ) < n then Sum.inr ⟨j, h⟩ else Sum.inl ()
  left_inv := by
    rintro (⟨⟩ | j)
    · simp
    · simp
  right_inv := by
    intro j
    by_cases h : (j : ℕ) < n
    · simp [h]
    · simp only [h, dif_neg, not_false_eq_true, Sum.elim_inl]
      ext; simp; omega

theorem unitSumFinEquiv_inl (n : ℕ) : unitSumFinEquiv n (Sum.inl ()) = Fin.last n := rfl
theorem unitSumFinEquiv_inr (n : ℕ) (j : Fin n) : unitSumFinEquiv n (Sum.inr j) = Fin.castSucc j := rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates
