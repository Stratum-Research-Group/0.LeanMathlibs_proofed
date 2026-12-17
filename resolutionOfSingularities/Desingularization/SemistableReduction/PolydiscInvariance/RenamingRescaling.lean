import Desingularization.SemistableReduction.PolydiscInvariance.Recentering
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K₁ K' : Type u} [Field k] [Field K] [Algebra k K] [Field K₁] [Algebra k K₁] [Field K'] [Algebra k K']

noncomputable def mapAlgHom (i : K →ₐ[k] K') (σ : Type) : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ K' :=
  { MvPowerSeries.map (i : K →+* K') with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe]
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, map_C]
      congr 1; exact i.commutes c }

theorem mapAlgHom_apply (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) : mapAlgHom i σ F = MvPowerSeries.map (i : K →+* K') F := rfl

theorem extendsFixing_comp {σ : Type} {ι ι' : Type} {i₀ : K →ₐ[k] K₁} {w : ι → K₁} (hV₀ : IsPureTranscendentalExtension i₀ w) {i : K →ₐ[k] K'}
    {i₁ : K₁ →ₐ[k] K'} {v' : ι' → K'} (hi : ∀ f, i₁ (i₀ f) = i f)
    {τ : K → MvPowerSeries σ K} {τ₁ : SeriesAlgHom k K₁ σ} {τ' : SeriesAlgHom k K' σ}
    (h₁ : ExtendsFixing i₀ w τ τ₁) (h' : ∀ f d, coeff d (τ' (i f)) = i (coeff d (τ f)))
    (hw : ∀ a, τ' (i₁ (w a)) = C (i₁ (w a))) (hv' : ∀ b, τ' (v' b) = C (v' b)) : ExtendsFixing i₁ v' τ₁ τ' := by
  have e : τ'.comp i₁ = (mapAlgHom i₁ σ).comp τ₁ := by
    refine ExtendedPresentation.algHom_ext_of_adjoin_eq_top _ hV₀.2 _ _ ?_
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · simp only [AlgHom.comp_apply, mapAlgHom_apply]
      rw [hi, extendsFixing_apply_eq_map h₁, MvPowerSeries.map_map]
      ext d; rw [h' f d, coeff_map]; exact (hi _).symm
    · simp only [AlgHom.comp_apply, mapAlgHom_apply]
      rw [hw a, h₁.2 a, map_C]; rfl
  refine ⟨fun g d => ?_, hv'⟩
  have := congrArg (fun F => coeff d F) (DFunLike.congr_fun e g)
  simpa [mapAlgHom_apply, coeff_map] using this

theorem rescaleSeries_one {σ : Type} (τ : K → MvPowerSeries σ K) (f : K) : rescaleSeries (fun _ => (1 : K)) τ f = τ f := by
  ext d; rw [rescaleSeries, coeff_rescale_const, one_pow, one_mul]

theorem mapsToUnitMultiple_rescaleSeries {σ : Type} {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {m h : K} (hh : h ∈ R)
    (hs : MapsToUnitMultiple (R : Set K) τ m) : MapsToUnitMultiple (R : Set K) (rescaleSeries (fun _ => h) τ) m := by
  obtain ⟨U, hU, hU0, he⟩ := hs
  refine ⟨rescale (fun _ => h) U, fun d => ?_, ?_, ?_⟩
  · rw [coeff_rescale_const]; exact R.mul_mem (R.pow_mem hh _) (hU d)
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale_const, coeff_zero_eq_constantCoeff_apply, hU0]; simp
  · rw [rescaleSeries, he, map_mul, rescale_const_C]

theorem preservesCoeffs_rename {σ τ : Type} (e : σ ≃ τ) {B : K → MvPowerSeries σ K} {S : Set K} (h : PreservesCoeffs B S) :
    PreservesCoeffs (fun f => rename e (B f)) S := by
  intro f hf d
  rw [VariableRenaming.coeff_rename_eq_coeff_equivMapDomain_symm]; exact h f hf _

theorem mapsToUnitMultiple_rename {σ τ : Type} (e : σ ≃ τ) {B : K → MvPowerSeries σ K} {S : Set K} {m : K}
    (h : MapsToUnitMultiple S B m) : MapsToUnitMultiple S (fun f => rename e (B f)) m := by
  obtain ⟨U, hU, hU0, he⟩ := h
  refine ⟨rename e U, fun d => by rw [VariableRenaming.coeff_rename_eq_coeff_equivMapDomain_symm]; exact hU _, by rw [constantCoeff_rename, hU0], ?_⟩
  show rename e (B m) = C m * rename e U
  rw [he, map_mul, rename_C]

theorem preservesCoeffs_rescaleSeries_rename {σ τ : Type} (e : σ ≃ τ) {B : SeriesAlgHom k K σ} {H : K} {S : Set K}
    (h : PreservesCoeffs (rescaleSeries (fun _ => H) B) S) : PreservesCoeffs (rescaleSeries (fun _ => H) (VariableRenaming.rename e B)) S := by
  intro f hf d
  have h1 := h f hf (Finsupp.equivMapDomain e.symm d)
  simp only [rescaleSeries, coeff_rescale] at h1 ⊢
  rw [VariableRenaming.rename_apply, VariableRenaming.coeff_rename_eq_coeff_equivMapDomain_symm]
  rw [VariableRenaming.prod_const_pow_equivMapDomain] at h1
  exact h1

theorem isGaussPointOfBall_rename {σ τ : Type} (e : σ ≃ τ) {η η₁ : Desingularization.LogRegularModels.SeminormPoint k K} {B : SeriesAlgHom k K σ} {A : Subalgebra k K} {m : ℝ}
    (h : IsGaussPointOfBall η B A m η₁) : IsGaussPointOfBall η (VariableRenaming.rename e B) A m η₁ := by
  refine ⟨h.1, fun f hf => ⟨⟨fun d => ?_, fun d => ?_⟩, ?_⟩⟩
  · rw [VariableRenaming.rename_apply, VariableRenaming.coeff_rename_eq_coeff_equivMapDomain_symm]; exact (h.2 f hf).1.1 _
  · rw [VariableRenaming.rename_apply, VariableRenaming.coeff_rename_eq_coeff_equivMapDomain_symm]
    have := (h.2 f hf).1.2 (Finsupp.equivMapDomain e.symm d)
    rwa [VariableRenaming.radiusPow_const_equivMapDomain] at this
  · obtain ⟨d, hd⟩ := (h.2 f hf).2
    refine ⟨Finsupp.equivMapDomain e d, ?_⟩
    rw [VariableRenaming.coeff_equivMapDomain_rename_apply, VariableRenaming.degree_equivMapDomain]; exact hd

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
