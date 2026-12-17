import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialsAndUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant.MonomialDenominators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasCoeffsIn_C {σ : Type} {Z : Subalgebra vk.integer K} {a : K} (ha : a ∈ Z) : HasCoeffsIn (Z : Set K) (C a : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact Z.zero_mem

theorem hasCoeffsIn_mul {σ : Type} {Z : Subalgebra vk.integer K} {a b : MvPowerSeries σ K} (ha : HasCoeffsIn (Z : Set K) a)
    (hb : HasCoeffsIn (Z : Set K) b) : HasCoeffsIn (Z : Set K) (a * b) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun q _ => Subalgebra.mul_mem _ (ha _) (hb _)

def coeffsInSubalgebra {σ : Type} (Z : Subalgebra vk.integer K) (τ : PowerSeriesHom vk K σ) : Subalgebra vk.integer K where
  carrier := {f | HasCoeffsIn (Z : Set K) (τ f)}
  mul_mem' := by
    intro a b ha hb; simp only [Set.mem_setOf_eq, map_mul]; exact hasCoeffsIn_mul ha hb
  add_mem' := by
    intro a b ha hb d; simp only [Set.mem_setOf_eq, map_add]; exact Z.add_mem (ha d) (hb d)
  algebraMap_mem' := by
    intro c
    show HasCoeffsIn (Z : Set K) (τ (algebraMap vk.integer K c))
    rw [IsScalarTower.algebraMap_apply vk.integer k K, AlgHom.commutes, MvPowerSeries.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply vk.integer k K]
    exact hasCoeffsIn_C (Z.algebraMap_mem c)

theorem mem_iff_hasCoeffsIn {σ : Type} {Z : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {f : K} : f ∈ coeffsInSubalgebra Z τ ↔ HasCoeffsIn (Z : Set K) (τ f) :=
  Iff.rfl

theorem inv_mem_of_isUnitIn_of_isDeformationMap (hS : CoeffSpanProperties vk) {σ : Type} {Z : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} (hτ : IsDeformationMap τ) {f : K}
    (hf : f ∈ coeffsInSubalgebra Z τ) (hu : IsUnitIn Z f) : f⁻¹ ∈ coeffsInSubalgebra Z τ := by
  have h := hS.coefIn_inv (R := Z) (F := τ f) hf (by rw [hτ f]; exact hu)
  have h1 : τ f * τ f⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu.2.1, map_one]
  have e : τ f⁻¹ = (τ f)⁻¹ := by
    calc τ f⁻¹ = (τ f)⁻¹ * (τ f * τ f⁻¹) := by rw [← mul_assoc, mul_comm (τ f)⁻¹, h.2, one_mul]
      _ = (τ f)⁻¹ := by rw [h1, mul_one]
  show HasCoeffsIn (Z : Set K) (τ f⁻¹)
  rw [e]
  exact h.1

theorem le_of_mem_spec_of_inv_mem (hB : SpecLocalizationProperties vk) {D R Z T : Subalgebra vk.integer K} (hRsp : R ∈ spec D) (hRZ : R ≤ Z) (hDT : D ≤ T)
    (hinv : ∀ f ∈ T, IsUnitIn Z f → f⁻¹ ∈ T) : R ≤ T := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := ((hB.spec_iff).1 hRsp).2.2 x hx
  rw [div_eq_mul_inv]
  exact T.mul_mem (hDT ha) (hinv b (hDT hb) (isUnitIn_mono hRZ hbu))

theorem le_away (z : Subalgebra vk.integer K) (p : K) : z ≤ away z p := fun x hx => Algebra.subset_adjoin (Or.inl hx)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant.MonomialDenominators
