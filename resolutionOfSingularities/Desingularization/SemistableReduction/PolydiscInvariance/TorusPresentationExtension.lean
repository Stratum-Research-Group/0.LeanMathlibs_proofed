import Desingularization.SemistableReduction.PolydiscInvariance.MonomialsUnderCenteredMaps
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K₁ K' : Type u} [Field k] [Field K] [Algebra k K] [Field K₁] [Algebra k K₁] [Field K'] [Algebra k K']

theorem extendsFixing_of_comp_agree {σ ι ι' : Type} {i₀ : K →ₐ[k] K₁} {w : ι → K₁} (hV₀ : IsPureTranscendentalExtension i₀ w) {i₁ : K₁ →ₐ[k] K'}
    {v' : ι' → K'} {τ₁ : SeriesAlgHom k K₁ σ} {τ' : SeriesAlgHom k K' σ}
    (h1 : ∀ f, τ' (i₁ (i₀ f)) = MvPowerSeries.map (i₁ : K₁ →+* K') (τ₁ (i₀ f)))
    (h2 : ∀ a, τ' (i₁ (w a)) = MvPowerSeries.map (i₁ : K₁ →+* K') (τ₁ (w a)))
    (h3 : ∀ b, τ' (v' b) = C (v' b)) : ExtendsFixing i₁ v' τ₁ τ' := by
  have e : τ'.comp i₁ = (mapAlgHom i₁ σ).comp τ₁ := by
    refine ExtendedPresentation.algHom_ext_of_adjoin_eq_top _ hV₀.2 _ _ ?_
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact h1 f
    · exact h2 a
  refine ⟨fun g d => ?_, h3⟩
  have := congrArg (fun F => coeff d F) (DFunLike.congr_fun e g)
  simpa [mapAlgHom_apply, coeff_map] using this

theorem extendsFixing_torusPresentation_torusPresentationOfVar_zero (hDeformationExtensionProperties : DeformationExtensionProperties k) {s : ℕ} {i : K →ₐ[k] K'} {v : Fin (s + 1) → K'} (hV : IsPureTranscendentalExtension i v)
    {i₁ : RatFunc K →ₐ[k] K'} (hi₁ : ∀ f, i₁ (algebraMap K (RatFunc K) f) = i f) (hi₁X : i₁ RatFunc.X = v 0) :
    ExtendsFixing i₁ (fun b : Fin s => v b.succ) (torusPresentation hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc).τ (torusPresentationOfVar hDeformationExtensionProperties hV 0).τ := by
  refine extendsFixing_of_comp_agree isPureTranscendentalExtension_toRatFunc (fun f => ?_) (fun a => ?_) (fun b => ?_)
  · show (torusPresentationOfVar hDeformationExtensionProperties hV 0).τ (i₁ (algebraMap K (RatFunc K) f)) = _
    rw [hi₁, torusPresentationOfVar_expand_algHom hDeformationExtensionProperties hV, torusPresentation_expand_algHom hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc, map_C]
    show C (i f) = C (i₁ (algebraMap K (RatFunc K) f)); rw [hi₁]
  · rw [Fin.fin_one_eq_zero a]
    simp only [Matrix.cons_val_fin_one]
    rw [hi₁X, torusPresentationOfVar_expand_var hDeformationExtensionProperties hV, if_pos rfl, torusPresentation_expand_var hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc, map_mul, map_C, map_add, map_one, map_X,
      show ((i₁ : RatFunc K →+* K') RatFunc.X) = v 0 from hi₁X]
  · rw [torusPresentationOfVar_expand_var hDeformationExtensionProperties hV, if_neg (Fin.succ_ne_zero b)]

theorem rename_torusPresentationOfVar_succ_apply (hDeformationExtensionProperties : DeformationExtensionProperties k) {s : ℕ} {i : K →ₐ[k] K'} {v : Fin (s + 1) → K'} (hV : IsPureTranscendentalExtension i v)
    {i₁ : RatFunc K →ₐ[k] K'} (hi₁ : ∀ f, i₁ (algebraMap K (RatFunc K) f) = i f) (hi₁X : i₁ RatFunc.X = v 0)
    (b : Fin s) :
    (∀ g, VariableRenaming.rename finOneEquivUnit (torusPresentationOfVar hDeformationExtensionProperties hV b.succ).τ (i₁ g) = C (i₁ g)) ∧
    ∀ b', VariableRenaming.rename finOneEquivUnit (torusPresentationOfVar hDeformationExtensionProperties hV b.succ).τ (v b'.succ) =
      if b' = b then C (v b'.succ) * (1 + X ()) else C (v b'.succ) := by
  have hT := isVariableTorus_rename_torusPresentationOfVar hDeformationExtensionProperties hV b.succ
  refine ⟨fun g => ?_, fun b' => ?_⟩
  · have e : (VariableRenaming.rename finOneEquivUnit (torusPresentationOfVar hDeformationExtensionProperties hV b.succ).τ).comp i₁ = (ExtendedPresentation.constSeriesAlgHom k Unit).comp i₁ := by
      refine ExtendedPresentation.algHom_ext_of_adjoin_eq_top _ isPureTranscendentalExtension_toRatFunc.2 _ _ ?_
      rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
      · simp only [AlgHom.comp_apply, ExtendedPresentation.constSeriesAlgHom_apply]
        show VariableRenaming.rename finOneEquivUnit (torusPresentationOfVar hDeformationExtensionProperties hV b.succ).τ (i₁ (algebraMap K (RatFunc K) f)) = _
        rw [hi₁, hT.1 f, show i₁ (toRatFunc k K f) = i f from hi₁ f]
      · rw [Fin.fin_one_eq_zero a]
        simp only [AlgHom.comp_apply, ExtendedPresentation.constSeriesAlgHom_apply, Matrix.cons_val_fin_one]
        rw [hi₁X, hT.2 0, if_neg (Fin.succ_ne_zero b).symm]
    have := DFunLike.congr_fun e g
    simpa [ExtendedPresentation.constSeriesAlgHom_apply] using this
  · rw [hT.2 b'.succ]
    by_cases h : b' = b
    · subst h; simp
    · rw [if_neg (fun h' => h (Fin.succ_injective _ h')), if_neg h]

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
