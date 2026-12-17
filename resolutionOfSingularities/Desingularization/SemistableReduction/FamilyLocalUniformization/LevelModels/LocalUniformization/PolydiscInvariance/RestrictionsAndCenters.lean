import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.AdjoinParametersOfInvariantSetup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

variable {η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K}

theorem isUnit_of_hasCenter_of_toFun_eq_one {R : Subalgebra vk.integer K} (hc : η.HasCenter R) {f : K} (hf : f ∈ R) (h1 : η.v f = 1) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R f := by
  by_contra h
  have := ((hc.2 f hf).2).2 h
  rw [h1] at this; exact lt_irrefl _ this

section
variable {K' : Type u} [Field K'] [Algebra k K'] {s : ℕ}

theorem hasCenter_comap_of_isRestriction {η' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K'} {i : K →ₐ[k] K'} (hr : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsRestriction i η' η) {R' : Subalgebra vk.integer K'}
    (hc : η'.HasCenter R') : η.HasCenter (R'.comap (i.restrictScalars vk.integer)) := by
  have hU : ∀ f, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (R'.comap (i.restrictScalars vk.integer)) f ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' (i f) := by
    intro f
    simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn, Subalgebra.mem_comap, AlgHom.coe_restrictScalars', map_inv₀, ne_eq, map_eq_zero_iff i i.injective]
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]; exact hc.1 hf
  · rw [hU, hr.2]; exact hc.2 (i f) hf

theorem algHom_apply_eq_self_of_isPurelyTranscendentalBy {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsPurelyTranscendentalBy i v) (φ : K' →ₐ[k] K')
    (h1 : ∀ f, φ (i f) = i f) (h2 : ∀ b, φ (v b) = v b) (x : K') : φ x = x := by
  let S : Subalgebra k K' := AlgHom.equalizer φ (AlgHom.id k K')
  let F : IntermediateField k K' := S.toIntermediateField fun y hy => by
    change φ y⁻¹ = y⁻¹
    rw [map_inv₀]; exact congrArg _ hy
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · exact h1 f
    · exact h2 b
  rw [hV.2] at hle
  exact hle (IntermediateField.mem_top (x := x))

theorem exists_pow_mul_mem_adjoin_of_pow_mul_mem {i : K →ₐ[k] K'} {v : Fin s → K'} {A S : Subalgebra vk.integer K} {b : K} (hb : b ∈ S)
    (hbA : ∀ f ∈ A, ∃ m : ℕ, b ^ m * f ∈ S) :
    ∀ f ∈ Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v), ∃ m : ℕ,
      (i b) ^ m * f ∈ Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v) := by
  set S' := Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v)
  have hb' : i b ∈ S' := Algebra.subset_adjoin (Or.inl ⟨b, hb, rfl⟩)
  have hle : Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v) ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.awaySubalgebra S' (i b) hb' := by
    refine Algebra.adjoin_le ?_
    rintro y (⟨f, hf, rfl⟩ | ⟨c, rfl⟩)
    · obtain ⟨m, hm⟩ := hbA f hf
      exact ⟨m, by rw [← map_pow, ← map_mul]; exact Algebra.subset_adjoin (Or.inl ⟨_, hm, rfl⟩)⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)⟩
  exact fun f hf => hle hf

theorem isDeformationMap_of_isExtensionFixing {σ : Type} {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsPurelyTranscendentalBy i v) {α : K → MvPowerSeries σ K}
    (hα : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsDeformationMap α) (α' : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K' σ) (hE : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsExtensionFixing i v α α') : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsDeformationMap α' := by
  let φ : K' →ₐ[k] K' :=
    { (MvPowerSeries.constantCoeff).comp (α' : K' →+* MvPowerSeries σ K') with
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, AlgHom.commutes]
        rw [MvPowerSeries.algebraMap_apply, constantCoeff_C] }
  intro f
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.algHom_apply_eq_self_of_isPurelyTranscendentalBy hV φ (fun g => ?_) (fun b => ?_) f
  · change constantCoeff (α' (i g)) = i g
    rw [← coeff_zero_eq_constantCoeff_apply, hE.1, coeff_zero_eq_constantCoeff_apply, hα]
  · change constantCoeff (α' (v b)) = v b
    rw [hE.2, constantCoeff_C]

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries
