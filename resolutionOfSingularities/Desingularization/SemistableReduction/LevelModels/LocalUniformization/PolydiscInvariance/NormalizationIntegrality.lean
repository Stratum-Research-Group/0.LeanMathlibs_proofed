import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateDirections
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem coefIn_mul {S : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := fun d => by
  classical
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => S.mul_mem (hF _) (hG _)

theorem mem_normalization_iff {A : Subalgebra vk.integer K} {x : K} : x ∈ GlobalPrincipalization.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap vk.integer A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem isIntegral_mono {A B : Subalgebra vk.integer K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) : IsIntegral B x := by
  let _ : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := fun y hy =>
  mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := (⟨y, hy⟩ : A)))

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_mono {R S : Subalgebra vk.integer K} (h : R ≤ S) {x : K} (hx : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem exists_isIntegral_div_of_isIntegral_localization (hB : SpecLocalizationProperties vk) {A B : Subalgebra vk.integer K} (hAB : IsLocalizationOf A B) {x : K} (hx : IsIntegral B x) :
    ∃ g, IsIntegral A g ∧ ∃ s ∈ A, IsUnitIn B s ∧ x = g / s := by
  let _ : Algebra A B := (Subalgebra.inclusion hAB.1).toRingHom.toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M : Submonoid A :=
    { carrier := {a | IsUnitIn B (a : K)}
      mul_mem' := fun ha hb => isUnitIn_mul ha hb
      one_mem' := ⟨B.one_mem, one_ne_zero, by simp⟩ }
  have : IsLocalization M B :=
    { map_units := fun a => (hB.isU_iff (algebraMap A B a)).1 a.2
      surj := fun z => by
        obtain ⟨a, ha, b, hb, hbu, hz⟩ := hAB.2 z z.2
        refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, hbu⟩), ?_⟩
        apply Subtype.ext
        show (z : K) * b = a
        rw [hz, div_mul_cancel₀ _ hbu.2.1]
      exists_of_eq := fun {a b} h => ⟨1, by
        have : (a : K) = b := congrArg (fun z : B => (z : K)) h
        rw [Subtype.ext this]⟩ }
  obtain ⟨⟨m, hm⟩, hmx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x hx
  refine ⟨(m : K) * x, ?_, m, m.2, hm, ?_⟩
  · simpa [Submonoid.smul_def, Algebra.smul_def] using hmx
  · rw [mul_div_cancel_left₀ _ hm.2.1]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
