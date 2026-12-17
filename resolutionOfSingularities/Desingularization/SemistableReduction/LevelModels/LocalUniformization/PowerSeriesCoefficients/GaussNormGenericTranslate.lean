import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeminormPointLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormAttained
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteLevelDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization MvPowerSeries
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem gaussNorm_eq_one_iff (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hL : CommutativeAlgebra.CoeffSpanFGOfFiniteLevel vk) (w : SeminormPoint vk K) {z : Subalgebra vk.integer K} (hz : CommutativeAlgebra.IsPoint z)
    (hw : w.HasCenter z) {σ : Type} {F : MvPowerSeries σ K} (hFl : HasCoeffsInFieldOfDefinition vk F) (hF : HasCoeffsIn (z : Set K) F) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F = 1 ↔ ∃ d, IsUnitIn z (coeff d F) := by
  have hle : ∀ d, w.v (coeff d F) ≤ 1 := fun d => (hw.2 _ (hF d)).1
  have bdd : BddAbove (Set.range fun d => w.v (coeff d F)) := ⟨1, by rintro _ ⟨d, rfl⟩; exact hle d⟩
  constructor
  · intro he
    obtain ⟨d, hd⟩ := GaussNormMultiplicativity.exists_gaussNorm_eq_of_coeffIdealFG hB (hL (Or.inl hz) hFl hF) (GaussNormMultiplicativity.isBoundedMulSeminorm_toFun_of_hasCenter hw) hF
    have hd' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F = w.v (coeff d F) := hd
    exact ⟨d, (isUnitIn_iff_of_hasCenter hw (hF d)).2 (hd'.symm.trans he)⟩
  · rintro ⟨d, hd⟩
    have h1 : w.v (coeff d F) = 1 := (isUnitIn_iff_of_hasCenter hw (hF d)).1 hd
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm
    exact le_antisymm (ciSup_le hle) (h1.symm.le.trans (le_ciSup bdd d))

theorem isGenericTranslate_of_toFun_eq_gaussNorm (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hL : CommutativeAlgebra.CoeffSpanFGOfFiniteLevel vk) (hM : CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel vk) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type}
    {z ξ : Subalgebra vk.integer K} {w η : SeminormPoint vk K} (τ : PowerSeriesHom vk K σ),
    CommutativeAlgebra.IsPoint z → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → MapsCoeffsInto τ z → w.HasCenter z → η.HasCenter ξ → ξ ∈ spec z →
    (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (τ f)) → IsGenericTranslate τ z ξ := by
  intro K _ _ σ z ξ w η τ hz hτ hK hw hη hξ he
  refine ⟨hξ, fun f hf => ?_⟩
  obtain ⟨p, hp, hpe⟩ := hξ
  have hfξ : f ∈ ξ := hpe ▸ le_localizationAt z p hf
  rw [isUnitIn_iff_of_hasCenter hη hfξ, he f hf]
  exact gaussNorm_eq_one_iff hB hL w hz hw (hM τ hτ f) (hK f hf)
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints
