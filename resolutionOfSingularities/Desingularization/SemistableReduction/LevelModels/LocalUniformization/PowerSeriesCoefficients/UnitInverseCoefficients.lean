import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.UnitsWithCoeffsIn
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_submodule_mul (z : Subalgebra vk.integer K) (M : Submodule z K) {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (M : Set K) G) : HasCoeffsIn (M : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  apply Submodule.sum_mem
  intro p _
  have : coeff p.1 F * coeff p.2 G = (⟨coeff p.1 F, hF p.1⟩ : z) • coeff p.2 G := rfl
  rw [this]
  exact M.smul_mem _ (hG p.2)

theorem hasCoeffsIn_mul (z : Subalgebra vk.integer K) {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) : HasCoeffsIn (z : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => z.mul_mem (hF p.1) (hG p.2)

theorem hasCoeffsIn_C_mul (z : Subalgebra vk.integer K) {F : MvPowerSeries σ K} {a : K} (ha : a ∈ z)
    (hF : HasCoeffsIn (z : Set K) F) : HasCoeffsIn (z : Set K) (C a * F) := by
  intro d
  rw [coeff_C_mul]
  exact z.mul_mem ha (hF d)

theorem hasCoeffsIn_iff_exists_map (z : Subalgebra vk.integer K) (F : MvPowerSeries σ K) :
    HasCoeffsIn (z : Set K) F ↔ ∃ F' : MvPowerSeries σ z, map (z.val : z →+* K) F' = F := by
  constructor
  · intro h
    let F' : MvPowerSeries σ z := fun d => ⟨coeff d F, h d⟩
    refine ⟨F', ?_⟩
    ext d
    rw [coeff_map]
    rfl
  · rintro ⟨F', rfl⟩ d
    rw [coeff_map]
    exact (coeff d F').2

theorem exists_hasCoeffsIn_mul_eq_one_of_constantCoeff (z : Subalgebra vk.integer K) {u : MvPowerSeries σ K} (hu : HasCoeffsIn (z : Set K) u)
    (h1 : constantCoeff u = 1) : ∃ v, HasCoeffsIn (z : Set K) v ∧ u * v = 1 := by
  obtain ⟨u', rfl⟩ := (hasCoeffsIn_iff_exists_map z u).1 hu
  have hc : constantCoeff u' = 1 := by
    apply Subtype.ext
    have : (z.val : z →+* K) (constantCoeff u') = 1 := by
      rw [← h1]
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map]
    simpa using this
  have hU : IsUnit u' := by
    rw [isUnit_iff_constantCoeff, hc]
    exact isUnit_one
  obtain ⟨v', hv'⟩ := hU.exists_right_inv
  refine ⟨map (z.val : z →+* K) v', (hasCoeffsIn_iff_exists_map z _).2 ⟨v', rfl⟩, ?_⟩
  rw [← map_mul, hv', map_one]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.UnitsWithCoeffsIn
