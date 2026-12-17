import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialImages
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K₁ K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K₁] [Algebra k K₁] [Field K'] [Algebra k K']

theorem isExtensionFixing_of_eq_map_comp {σ ι ι' : Type} {i₀ : K →ₐ[k] K₁} {w : ι → K₁} (hV₀ : IsPurelyTranscendentalBy i₀ w) {i₁ : K₁ →ₐ[k] K'}
    {v' : ι' → K'} {τ₁ : PowerSeriesHom vk K₁ σ} {τ' : PowerSeriesHom vk K' σ}
    (h1 : ∀ f, τ' (i₁ (i₀ f)) = MvPowerSeries.map (i₁ : K₁ →+* K') (τ₁ (i₀ f)))
    (h2 : ∀ a, τ' (i₁ (w a)) = MvPowerSeries.map (i₁ : K₁ →+* K') (τ₁ (w a)))
    (h3 : ∀ b, τ' (v' b) = C (v' b)) : IsExtensionFixing i₁ v' τ₁ τ' := by
  have e : τ'.comp i₁ = (mvPowerSeriesMapAlgHom i₁ σ).comp τ₁ := by
    refine ExtensionFixing.algHom_ext_of_adjoin_eq_top _ hV₀.2 _ _ ?_
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact h1 f
    · exact h2 a
  refine ⟨fun g d => ?_, h3⟩
  have := congrArg (fun F => coeff d F) (DFunLike.congr_fun e g)
  simpa [mapAlgHom_apply, coeff_map] using this

theorem isExtensionFixing_torusPresentation_torusPresentationOfVar_zero (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {s : ℕ} {i : K →ₐ[k] K'} {v : Fin (s + 1) → K'} (hV : IsPurelyTranscendentalBy i v)
    {i₁ : RatFunc K →ₐ[k] K'} (hi₁ : ∀ f, i₁ (algebraMap K (RatFunc K) f) = i f) (hi₁X : i₁ RatFunc.X = v 0) :
    IsExtensionFixing i₁ (fun b : Fin s => v b.succ) (torusPresentation hPowerSeriesExtension hlev isPurelyTranscendentalBy_toRatFunc_X).τ (torusPresentationOfVar hPowerSeriesExtension hlev hV 0).τ := by
  refine isExtensionFixing_of_eq_map_comp (vk := vk) isPurelyTranscendentalBy_toRatFunc_X (fun f => ?_) (fun a => ?_) (fun b => ?_)
  · show (torusPresentationOfVar hPowerSeriesExtension hlev hV 0).τ (i₁ (algebraMap K (RatFunc K) f)) = _
    rw [hi₁, torusPresentationOfVar_expansion_apply_base hPowerSeriesExtension hlev hV, torusPresentation_expansion_apply hPowerSeriesExtension hlev isPurelyTranscendentalBy_toRatFunc_X, map_C]
    show C (i f) = C (i₁ (algebraMap K (RatFunc K) f)); rw [hi₁]
  · rw [Fin.fin_one_eq_zero a]
    simp only [Matrix.cons_val_fin_one]
    rw [hi₁X, torusPresentationOfVar_expansion_apply_var hPowerSeriesExtension hlev hV, if_pos rfl, torusPresentation_expansion_variable hPowerSeriesExtension hlev isPurelyTranscendentalBy_toRatFunc_X, map_mul, map_C, map_add, map_one, map_X,
      show ((i₁ : RatFunc K →+* K') RatFunc.X) = v 0 from hi₁X]
  · rw [torusPresentationOfVar_expansion_apply_var hPowerSeriesExtension hlev hV, if_neg (Fin.succ_ne_zero b)]

theorem renameVariables_torusPresentationOfVar_succ_apply (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {s : ℕ} {i : K →ₐ[k] K'} {v : Fin (s + 1) → K'} (hV : IsPurelyTranscendentalBy i v)
    {i₁ : RatFunc K →ₐ[k] K'} (hi₁ : ∀ f, i₁ (algebraMap K (RatFunc K) f) = i f) (hi₁X : i₁ RatFunc.X = v 0)
    (b : Fin s) :
    (∀ g, RenameVariables.renameVariables (vk := vk) finOneEquivUnit (torusPresentationOfVar hPowerSeriesExtension hlev hV b.succ).τ (i₁ g) = C (i₁ g)) ∧
    ∀ b', RenameVariables.renameVariables (vk := vk) finOneEquivUnit (torusPresentationOfVar hPowerSeriesExtension hlev hV b.succ).τ (v b'.succ) =
      if b' = b then C (v b'.succ) * (1 + X ()) else C (v b'.succ) := by
  have hT := isVariableTorus_renameVariables_torusPresentationOfVar hPowerSeriesExtension hlev hV b.succ
  refine ⟨fun g => ?_, fun b' => ?_⟩
  · have e : (RenameVariables.renameVariables (vk := vk) finOneEquivUnit (torusPresentationOfVar hPowerSeriesExtension hlev hV b.succ).τ).comp i₁ = (ExtensionFixing.const vk Unit).comp i₁ := by
      refine ExtensionFixing.algHom_ext_of_adjoin_eq_top _ isPurelyTranscendentalBy_toRatFunc_X.2 _ _ ?_
      rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
      · simp only [AlgHom.comp_apply, ExtensionFixing.const_apply]
        show RenameVariables.renameVariables (vk := vk) finOneEquivUnit (torusPresentationOfVar hPowerSeriesExtension hlev hV b.succ).τ (i₁ (algebraMap K (RatFunc K) f)) = _
        rw [hi₁, hT.1 f, show i₁ (toRatFunc k K f) = i f from hi₁ f]
      · rw [Fin.fin_one_eq_zero a]
        simp only [AlgHom.comp_apply, ExtensionFixing.const_apply, Matrix.cons_val_fin_one]
        rw [hi₁X, hT.2 0, if_neg (Fin.succ_ne_zero b).symm]
    have := DFunLike.congr_fun e g
    simpa [ExtensionFixing.const_apply] using this
  · rw [hT.2 b'.succ]
    by_cases h : b' = b
    · subst h; simp
    · rw [if_neg (fun h' => h (Fin.succ_injective _ h')), if_neg h]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
