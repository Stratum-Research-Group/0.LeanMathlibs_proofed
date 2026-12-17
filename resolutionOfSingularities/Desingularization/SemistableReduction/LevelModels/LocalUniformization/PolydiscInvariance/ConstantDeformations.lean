import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ExtensionFixingAndVariableTorus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}

theorem scalesByUnit_renameVars (e : σ ≃ σ') (τ : PowerSeriesHom vk K σ) {S : Set K} {m : K} (h : ScalesByUnit S τ m) : ScalesByUnit S (renameVars e τ) m := by
  obtain ⟨u, hu, hu1, hm⟩ := h
  refine ⟨renameEquiv K e u, (hasCoeffsIn_renameEquiv_iff e u S).2 hu, ?_, ?_⟩
  · rw [renameEquiv_eq_rename, constantCoeff_rename, hu1]
  · rw [renameVars_apply, hm, map_mul, renameEquiv_C]

theorem preservesCoordinates_renameVars {η : SeminormPoint vk K} (C₁ : FramedSemistableRing η) (e : σ ≃ σ') (τ : PowerSeriesHom vk K σ) (h : C₁.PreservesCoordinates τ) : C₁.PreservesCoordinates (renameVars e τ) :=
  ⟨(mapsCoeffsInto_renameVars_iff e τ _).2 h.1, fun i => scalesByUnit_renameVars e τ (h.2.1 i), fun j => scalesByUnit_renameVars e τ (h.2.2 j)⟩

theorem mapsCoeffsInto_const (S : Subalgebra vk.integer K) : MapsCoeffsInto (const vk σ : K → MvPowerSeries σ K) (S : Set K) := by
  classical
  intro f hf d
  rw [const_apply, coeff_C]
  split_ifs
  · exact hf
  · exact S.zero_mem

theorem scalesByUnit_const (S : Subalgebra vk.integer K) (m : K) : ScalesByUnit (S : Set K) (const vk σ : K → MvPowerSeries σ K) m := by
  classical
  refine ⟨1, fun d => ?_, map_one _, by rw [const_apply, mul_one]⟩
  rw [coeff_one]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem preservesCoordinates_const {η : SeminormPoint vk K} (C₁ : FramedSemistableRing η) : C₁.PreservesCoordinates (const vk σ : K → MvPowerSeries σ K) :=
  ⟨mapsCoeffsInto_const C₁.R, fun i => scalesByUnit_const C₁.R _, fun j => scalesByUnit_const C₁.R _⟩

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  have : x = algebraMap A K ⟨x, hx⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem normalization_le_of_isNormal (hB : SpecLocalizationProperties vk) {A S : Subalgebra vk.integer K} (hS : IsNormal S) (hAS : A ≤ S) : GlobalPrincipalization.normalization A ≤ S := by
  rw [GlobalPrincipalization.normalization, Algebra.adjoin_le_iff]
  intro x hx
  apply hS
  rw [hB.normal_val]
  intro O hO hSO
  exact (hB.normal_val.1 hx) O hO (le_trans hAS hSO)

section
variable {η : SeminormPoint vk K} (hRS : SemistableChartLogCoordinates vk) (C₁ : FramedSemistableRing η)
include hRS

theorem isMonomial_one : C₁.IsMonomial 1 := ⟨1, 0, 0, one_ne_zero, by
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, map_one, mul_one, div_one]; exact isUnitIn_one _⟩

theorem isMonomial_mul {f g : K} (hf : C₁.IsMonomial f) (hg : C₁.IsMonomial g) : C₁.IsMonomial (f * g) := ((hRS.mon C₁).2.2.2.1 f g hf hg).1

theorem isMonomial_inv {f : K} (hf : C₁.IsMonomial f) : C₁.IsMonomial f⁻¹ := ((hRS.mon C₁).2.2.2.1 f f hf hf).2.1

theorem isMonomial_pow {f : K} (hf : C₁.IsMonomial f) (n : ℕ) : C₁.IsMonomial (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMonomial_one hRS C₁
  | succ n ih => rw [pow_succ]; exact isMonomial_mul hRS C₁ ih hf

theorem isMonomial_zpow {f : K} (hf : C₁.IsMonomial f) (n : ℤ) : C₁.IsMonomial (f ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact isMonomial_pow hRS C₁ hf m
  · rw [zpow_neg, zpow_natCast]; exact isMonomial_inv hRS C₁ (isMonomial_pow hRS C₁ hf m)

theorem isMonomial_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, C₁.IsMonomial (f i)) : C₁.IsMonomial (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isMonomial_one hRS C₁
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isMonomial_mul hRS C₁ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
