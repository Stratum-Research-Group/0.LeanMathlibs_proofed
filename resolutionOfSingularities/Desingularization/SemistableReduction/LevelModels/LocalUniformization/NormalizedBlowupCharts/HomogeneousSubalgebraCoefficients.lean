import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CoordinateTranslationExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type} {j : ℕ}

theorem hasCoeffsIn_C_mul_of_hasCoeffsIn_bot {S : Subalgebra vk.integer K} {m : K} {u : MvPowerSeries σ K} (hm : m ∈ S)
    (hu : HasCoeffsIn ((⊥ : Subalgebra vk.integer K) : Set K) u) : HasCoeffsIn (S : Set K) (C m * u) := by
  intro d
  rw [coeff_C_mul]
  exact S.mul_mem hm ((bot_le : (⊥ : Subalgebra vk.integer K) ≤ S) (hu d))

theorem hasCoeffsIn_apply_of_scalesByUnit_bot {S : Subalgebra vk.integer K} {t : K → MvPowerSeries σ K} {m : K} (hm : m ∈ S)
    (h : ScalesByUnit ((⊥ : Subalgebra vk.integer K) : Set K) t m) : HasCoeffsIn (S : Set K) (t m) := by
  obtain ⟨u, hu, -, hτ⟩ := h
  rw [hτ]
  exact hasCoeffsIn_C_mul_of_hasCoeffsIn_bot hm hu

theorem hasCoeffsIn_sum {S : Subalgebra vk.integer K} {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, HasCoeffsIn (S : Set K) (F i)) : HasCoeffsIn (S : Set K) (∑ i ∈ s, F i) := by
  intro d
  rw [map_sum]
  exact Subalgebra.sum_mem _ fun i hi => h i hi d

theorem mapsCoeffsInto_of_isHomogeneousSubalgebra (hGrad : GradedSubalgebraProperties vk) (G : TorusGrading vk K j) (t : PowerSeriesHom vk K σ)
    (hsc : ∀ f, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f → ScalesByUnit ((⊥ : Subalgebra vk.integer K) : Set K) t f) {A : Subalgebra vk.integer K} (hA : G.IsHomogeneousSubalgebra A) :
    MapsCoeffsInto t A := by
  intro f hf
  obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hA hf
  rw [map_sum]
  exact hasCoeffsIn_sum s _ fun l _ => hasCoeffsIn_apply_of_scalesByUnit_bot (hc l).2 (hsc _ ⟨l, (hc l).1⟩)

theorem mapsCoeffsInto_of_mem_spec (hGrad : GradedSubalgebraProperties vk) (hBase : SpecLocalizationProperties vk) (hKeep : CoeffPreservationProperties vk) (G : TorusGrading vk K j) (t : PowerSeriesHom vk K σ)
    (hmove : IsDeformationMap t) (hsc : ∀ f, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f → ScalesByUnit ((⊥ : Subalgebra vk.integer K) : Set K) t f) {A R : Subalgebra vk.integer K}
    (hA : G.IsHomogeneousSubalgebra A) (hR : R ∈ spec A) : MapsCoeffsInto t R :=
  hKeep.kloc t hmove (mapsCoeffsInto_of_isHomogeneousSubalgebra hGrad G t hsc hA) (hBase.spec_iff.1 hR).2

theorem hasCoeffsIn_of_mul_eq_of_isUnitIn (hA : CoeffSpanProperties vk) {S : Subalgebra vk.integer K} {F G H : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) (hU : IsUnitIn S (constantCoeff G)) (h : H * G = F) : HasCoeffsIn (S : Set K) H := by
  obtain ⟨hinv, hmul⟩ := hA.coefIn_inv hG hU
  have hH : H = F * G⁻¹ := by rw [← h, mul_assoc, hmul, mul_one]
  rw [hH]
  exact hasCoeffsIn_mul hF hinv
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
