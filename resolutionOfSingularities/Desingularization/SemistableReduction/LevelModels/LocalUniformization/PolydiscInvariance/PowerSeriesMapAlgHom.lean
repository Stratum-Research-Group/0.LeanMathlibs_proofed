import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.Recentering
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K₁ K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K₁] [Algebra k K₁] [Field K'] [Algebra k K']

noncomputable def mvPowerSeriesMapAlgHom (i : K →ₐ[k] K') (σ : Type) : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ K' :=
  { MvPowerSeries.map (i : K →+* K') with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe]
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, map_C]
      congr 1; exact i.commutes c }

theorem mapAlgHom_apply (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) : mvPowerSeriesMapAlgHom i σ F = MvPowerSeries.map (i : K →+* K') F := rfl

theorem isExtensionFixing_comp {σ : Type} {ι ι' : Type} {i₀ : K →ₐ[k] K₁} {w : ι → K₁} (hV₀ : IsPurelyTranscendentalBy i₀ w) {i : K →ₐ[k] K'}
    {i₁ : K₁ →ₐ[k] K'} {v' : ι' → K'} (hi : ∀ f, i₁ (i₀ f) = i f)
    {τ : K → MvPowerSeries σ K} {τ₁ : PowerSeriesHom vk K₁ σ} {τ' : PowerSeriesHom vk K' σ}
    (h₁ : IsExtensionFixing i₀ w τ τ₁) (h' : ∀ f d, coeff d (τ' (i f)) = i (coeff d (τ f)))
    (hw : ∀ a, τ' (i₁ (w a)) = C (i₁ (w a))) (hv' : ∀ b, τ' (v' b) = C (v' b)) : IsExtensionFixing i₁ v' τ₁ τ' := by
  have e : τ'.comp i₁ = (mvPowerSeriesMapAlgHom i₁ σ).comp τ₁ := by
    refine ExtensionFixing.algHom_ext_of_adjoin_eq_top _ hV₀.2 _ _ ?_
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · simp only [AlgHom.comp_apply, mapAlgHom_apply]
      rw [hi, isExtensionFixing_apply_eq_map h₁, MvPowerSeries.map_map]
      ext d; rw [h' f d, coeff_map]; exact (hi _).symm
    · simp only [AlgHom.comp_apply, mapAlgHom_apply]
      rw [hw a, h₁.2 a, map_C]; rfl
  refine ⟨fun g d => ?_, hv'⟩
  have := congrArg (fun F => coeff d F) (DFunLike.congr_fun e g)
  simpa [mapAlgHom_apply, coeff_map] using this

theorem rescaleBy_one_apply {σ : Type} (τ : K → MvPowerSeries σ K) (f : K) : rescaleBy (fun _ => (1 : K)) τ f = τ f := by
  ext d; rw [rescaleBy, coeff_rescale_const, one_pow, one_mul]

theorem scalesByUnit_rescaleBy_of_mem {σ : Type} {R : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K} {m h : K} (hh : h ∈ R)
    (hs : ScalesByUnit (R : Set K) τ m) : ScalesByUnit (R : Set K) (rescaleBy (fun _ => h) τ) m := by
  obtain ⟨U, hU, hU0, he⟩ := hs
  refine ⟨rescale (fun _ => h) U, fun d => ?_, ?_, ?_⟩
  · rw [coeff_rescale_const]; exact R.mul_mem (R.pow_mem hh _) (hU d)
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale_const, coeff_zero_eq_constantCoeff_apply, hU0]; simp
  · rw [rescaleBy, he, map_mul, rescale_const_C]

theorem mapsCoeffsInto_rename {σ τ : Type} (e : σ ≃ τ) {B : K → MvPowerSeries σ K} {S : Set K} (h : MapsCoeffsInto B S) :
    MapsCoeffsInto (fun f => rename e (B f)) S := by
  intro f hf d
  rw [RenameVariables.coeff_rename_equiv]; exact h f hf _

theorem scalesByUnit_rename {σ τ : Type} (e : σ ≃ τ) {B : K → MvPowerSeries σ K} {S : Set K} {m : K}
    (h : ScalesByUnit S B m) : ScalesByUnit S (fun f => rename e (B f)) m := by
  obtain ⟨U, hU, hU0, he⟩ := h
  refine ⟨rename e U, fun d => by rw [RenameVariables.coeff_rename_equiv]; exact hU _, by rw [constantCoeff_rename, hU0], ?_⟩
  show rename e (B m) = C m * rename e U
  rw [he, map_mul, rename_C]

theorem mapsCoeffsInto_rescaleBy_renameVariables {σ τ : Type} (e : σ ≃ τ) {B : PowerSeriesHom vk K σ} {H : K} {S : Set K}
    (h : MapsCoeffsInto (rescaleBy (fun _ => H) B) S) : MapsCoeffsInto (rescaleBy (fun _ => H) (RenameVariables.renameVariables e B)) S := by
  intro f hf d
  have h1 := h f hf (Finsupp.equivMapDomain e.symm d)
  simp only [rescaleBy, coeff_rescale] at h1 ⊢
  rw [RenameVariables.renameVariables_apply, RenameVariables.coeff_rename_equiv]
  rw [RenameVariables.prod_const_pow_equivMapDomain] at h1
  exact h1

theorem isGaussPointOfBall_renameVariables {σ τ : Type} (e : σ ≃ τ) {η η₁ : SeminormPoint vk K} {B : PowerSeriesHom vk K σ} {A : Subalgebra vk.integer K} {m : ℝ}
    (h : IsGaussPointOfBall η B A m η₁) : IsGaussPointOfBall η (RenameVariables.renameVariables e B) A m η₁ := by
  refine ⟨h.1, fun f hf => ⟨⟨fun d => ?_, fun d => ?_⟩, ?_⟩⟩
  · rw [RenameVariables.renameVariables_apply, RenameVariables.coeff_rename_equiv]; exact (h.2 f hf).1.1 _
  · rw [RenameVariables.renameVariables_apply, RenameVariables.coeff_rename_equiv]
    have := (h.2 f hf).1.2 (Finsupp.equivMapDomain e.symm d)
    rwa [RenameVariables.radiusPow_const_equivMapDomain] at this
  · obtain ⟨d, hd⟩ := (h.2 f hf).2
    refine ⟨Finsupp.equivMapDomain e d, ?_⟩
    rw [RenameVariables.coeff_renameVariables, RenameVariables.degree_equivMapDomain]; exact hd

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
