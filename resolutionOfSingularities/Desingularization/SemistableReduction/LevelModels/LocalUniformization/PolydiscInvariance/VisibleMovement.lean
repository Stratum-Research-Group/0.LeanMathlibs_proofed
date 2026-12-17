import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SubstSubSelfNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VisibleDescends
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}

theorem hasCoeffsIn_and_coeff_mem_nonunitsIn_of_isLocalizationOf (hA : CoeffSpanProperties vk) (hB : SpecLocalizationProperties vk) {z ξ : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ) (hzξ : IsLocalizationOf z ξ) {α : PowerSeriesHom vk K σ'}
    (hαm : IsDeformationMap α) (hαz : MapsCoeffsInto α (z : Set K)) (h1 : ∀ f ∈ z, ∀ a, a ≠ 0 → coeff a (α f) ∈ nonunitsIn ξ)
    {f : K} (hf : f ∈ ξ) : HasCoeffsIn (ξ : Set K) (α f) ∧ ∀ d, d ≠ 0 → coeff d (α f) ∈ nonunitsIn ξ := by
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hzξ.2 f hf
  have hb0 : b ≠ 0 := hbU.2.1
  have hαa : HasCoeffsIn (ξ : Set K) (α a) := fun d => hzξ.1 (hαz a ha d)
  have hαb : HasCoeffsIn (ξ : Set K) (α b) := fun d => hzξ.1 (hαz b hb d)
  have hinv := inv_hasCoeffsIn_and_coeff_mem_nonunitsIn hA hB hξ hαb (by rw [hαm]; exact hbU) (fun d hd => h1 b hb d hd)
  have hquot : α (a / b) = α a * (α b)⁻¹ := by
    calc α (a / b) = α (a / b) * (α b * (α b)⁻¹) := by
          rw [MvPowerSeries.mul_inv_cancel _ (by rw [hαm]; exact hb0), mul_one]
      _ = α (a / b * b) * (α b)⁻¹ := by rw [map_mul]; ring
      _ = _ := by rw [div_mul_cancel₀ a hb0]
  rw [hquot]
  refine ⟨?_, ?_⟩
  · exact mem_powerSeriesWithCoeffsIn.mp ((powerSeriesWithCoeffsIn ξ _).mul_mem (mem_powerSeriesWithCoeffsIn.mpr hαa) (mem_powerSeriesWithCoeffsIn.mpr hinv.1))
  · exact coeff_mul_mem_nonunitsIn_of_ne_zero hB hξ (AddMonoidHom.id _) hαa hinv.1 (fun d hd => h1 a ha d hd) hinv.2

theorem not_movesVisibly_of_isUnitIn_div (hA : CoeffSpanProperties vk) (hB : SpecLocalizationProperties vk) {z ξ : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ) (hzξ : IsLocalizationOf z ξ)
    {α : PowerSeriesHom vk K σ'} (hαm : IsDeformationMap α) (hαz : MapsCoeffsInto α (z : Set K))
    (h1 : ∀ f ∈ z, ∀ a, a ≠ 0 → coeff a (α f) ∈ nonunitsIn ξ) {M M' : Set K}
    (hM : ∀ m ∈ M, m ≠ 0 ∧ ∃ V : MvPowerSeries σ' K, HasCoeffsIn (z : Set K) V ∧ α m = C m * V ∧
      ∀ a, a ≠ 0 → coeff a V ∈ nonunitsIn ξ)
    (hM' : ∀ m' ∈ M', ∃ m ∈ M, IsUnitIn ξ (m' / m)) : ¬ MovesVisibly ξ M' α := by
  rintro ⟨d, hd, (⟨f, hf, hU⟩ | ⟨m', hm', hU⟩)⟩
  · exact ((hasCoeffsIn_and_coeff_mem_nonunitsIn_of_isLocalizationOf hA hB hξ hzξ hαm hαz h1 hf).2 d hd).2 hU
  · obtain ⟨m, hm, hw⟩ := hM' m' hm'
    obtain ⟨hm0, V, hVz, hαmV, hVn⟩ := hM m hm
    obtain ⟨w, hwU, rfl⟩ : ∃ w, IsUnitIn ξ w ∧ m' = m * w :=
      ⟨m' / m, hw, by rw [mul_div_cancel₀ _ hm0]⟩
    have hw0 : w ≠ 0 := hwU.2.1
    have hαw := hasCoeffsIn_and_coeff_mem_nonunitsIn_of_isLocalizationOf hA hB hξ hzξ hαm hαz h1 hwU.1
    have hVξ : HasCoeffsIn (ξ : Set K) V := fun a => hzξ.1 (hVz a)
    have hprod := coeff_mul_mem_nonunitsIn_of_ne_zero hB hξ (AddMonoidHom.id _) hVξ hαw.1 hVn hαw.2 d hd
    have hc : coeff d (α (m * w)) / (m * w) = coeff d (V * α w) * w⁻¹ := by
      rw [map_mul, hαmV, mul_assoc, coeff_C_mul]; field_simp
    rw [hc] at hU
    exact (mul_mem_nonunitsIn_right hprod hwU.2.2).2 hU

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VisibleDescends
