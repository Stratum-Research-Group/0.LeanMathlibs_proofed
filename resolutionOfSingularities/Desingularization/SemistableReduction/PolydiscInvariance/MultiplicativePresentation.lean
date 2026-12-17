import Desingularization.SemistableReduction.PolydiscInvariance.CoordinateTorusInvariance
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

noncomputable def rename (e : σ ≃ σ') (τ : SeriesAlgHom k K σ) : SeriesAlgHom k K σ' :=
  ((renameEquiv K e).toAlgHom.restrictScalars k).comp τ

theorem renameEquiv_eq_rename (e : σ ≃ σ') (F : MvPowerSeries σ K) : renameEquiv K e F = MvPowerSeries.rename (⇑e) F := rfl

theorem rename_apply (e : σ ≃ σ') (τ : SeriesAlgHom k K σ) (f : K) : rename e τ f = renameEquiv K e (τ f) := rfl

theorem coeff_renameEquiv (e : σ ≃ σ') (F : MvPowerSeries σ K) (x : σ' →₀ ℕ) :
    coeff x (renameEquiv K e F) = coeff (Finsupp.equivMapDomain e.symm x) F := by
  have hx : x = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm x) := by
    ext a
    obtain ⟨b, rfl⟩ := e.surjective a
    show x (e b) = (Finsupp.embDomain e.toEmbedding _) (e.toEmbedding b)
    rw [Finsupp.embDomain_apply]; simp
  rw [renameEquiv_eq_rename]; conv_lhs => rw [hx]
  exact coeff_embDomain_rename e.toEmbedding F _

theorem hasCoeffsIn_renameEquiv_iff (e : σ ≃ σ') (F : MvPowerSeries σ K) (S : Set K) :
    HasCoeffsIn S (renameEquiv K e F) ↔ HasCoeffsIn S F := by
  constructor
  · intro h d
    have := h (Finsupp.equivMapDomain e d)
    have hd : Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e d) = d := by ext a; simp
    rwa [coeff_renameEquiv, hd] at this
  · intro h d; rw [coeff_renameEquiv]; exact h _

theorem renameEquiv_C (e : σ ≃ σ') (a : K) : renameEquiv K e (C a : MvPowerSeries σ K) = C a := by
  rw [renameEquiv_eq_rename, rename_C]

theorem isDeformation_rename (e : σ ≃ σ') {τ : SeriesAlgHom k K σ} (h : IsDeformation τ) : IsDeformation (rename e τ) := by
  intro f; rw [rename_apply, renameEquiv_eq_rename, constantCoeff_rename, h f]

theorem preservesCoeffs_rename_iff (e : σ ≃ σ') (τ : SeriesAlgHom k K σ) (S : Set K) : PreservesCoeffs (rename e τ) S ↔ PreservesCoeffs τ S := by
  constructor
  · intro h f hf; exact (hasCoeffsIn_renameEquiv_iff e _ S).1 (h f hf)
  · intro h f hf; exact (hasCoeffsIn_renameEquiv_iff e _ S).2 (h f hf)

theorem mapsToUnitMultiple_of_rename (e : σ ≃ σ') (τ : SeriesAlgHom k K σ) {S : Set K} {m : K} (h : MapsToUnitMultiple S (rename e τ) m) :
    MapsToUnitMultiple S τ m := by
  obtain ⟨u, hu, hu1, hm⟩ := h
  refine ⟨(renameEquiv K e).symm u, ?_, ?_, ?_⟩
  · rw [renameEquiv_symm]; exact (hasCoeffsIn_renameEquiv_iff e.symm u S).2 hu
  · rw [renameEquiv_symm, renameEquiv_eq_rename, constantCoeff_rename, hu1]
  · have : τ m = (renameEquiv K e).symm (rename e τ m) := by rw [rename_apply, AlgEquiv.symm_apply_apply]
    rw [this, hm, map_mul, ← renameEquiv_C e.symm m, ← renameEquiv_symm]

theorem preservesChart_of_rename {η : Desingularization.LogRegularModels.SeminormPoint k K} (C₁ : LogCoordinateSystem η) (e : σ ≃ σ') (τ : SeriesAlgHom k K σ) (h : C₁.PreservesChart (rename e τ)) :
    C₁.PreservesChart τ :=
  ⟨(preservesCoeffs_rename_iff e τ _).1 h.1, fun i => mapsToUnitMultiple_of_rename e τ (h.2 i)⟩

theorem radiusPow_equivMapDomain (e : σ ≃ σ') (r : ℝ) (x : σ' →₀ ℕ) :
    radiusPow (fun _ : σ => r) (Finsupp.equivMapDomain e.symm x) = radiusPow (fun _ : σ' => r) x := by
  unfold radiusPow; rw [Finsupp.prod_equivMapDomain]

theorem isInvariantUnderPolydisc_rename (e : σ ≃ σ') {w : Desingularization.LogRegularModels.SeminormPoint k K} {r : ℝ} {τ : SeriesAlgHom k K σ} (h : IsInvariantUnderPolydisc w (fun _ => r) τ) :
    IsInvariantUnderPolydisc w (fun _ => r) (rename e τ) := by
  intro f hf
  refine ⟨(hasCoeffsIn_renameEquiv_iff e _ _).2 (h f hf).1, fun d => ?_⟩
  rw [rename_apply, coeff_renameEquiv, ← radiusPow_equivMapDomain e r d]
  exact (h f hf).2 _

theorem isInvariantUnderBall_of_isCoordinateBall {η : Desingularization.LogRegularModels.SeminormPoint k K} {ι : Type} [Fintype ι] (q : SeriesAlgHom k K ι) (x : ι → K) (ε : ι → Bool) (r : ℝ)
    (hr : 0 < r) (hb : IsCoordinateBall k q x ε) (hf : IsInvariantUnderPolydisc η (fun _ => r) q) : IsInvariantUnderBall η := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, rename e q, x ∘ e.symm, ε ∘ e.symm, r, hr, ⟨isDeformation_rename e hb.1, ?_, ?_, ?_, ?_⟩, isInvariantUnderPolydisc_rename e hf⟩
  · intro f; rw [e.symm.surjective.range_comp x]; exact hb.2.1 f
  · rw [hb.2.2.1, Fintype.card_fin]
  · intro i
    have h := hb.2.2.2.1 (e.symm i)
    simp only [Function.comp_apply, rename_apply, h]
    split_ifs <;> simp [map_mul, map_add, renameEquiv_eq_rename, rename_C, rename_X]
  · intro i hi; exact hb.2.2.2.2 (e.symm i) hi

noncomputable def multiplicativePresentationOfDeformation (τ : SeriesAlgHom k K Unit) (h : IsDeformation τ) : LocalPresentation k K where
  N := 1
  τ := rename finOneEquiv.symm τ
  id0 := isDeformation_rename _ h
  T := 0
  ε := fun _ => true
  expand_radius := by rw [map_zero, map_zero]

theorem multiplicativePresentationOfDeformation_expand (τ : SeriesAlgHom k K Unit) (h : IsDeformation τ) : (multiplicativePresentationOfDeformation τ h).τ = rename finOneEquiv.symm τ := rfl

section
variable {K' : Type u} [Field K'] [Algebra k K'] {ι : Type}

noncomputable def extendPresentation (hG : GaussExtensionProperties k) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalExtension i v) (q : LocalPresentation k K) : LocalPresentation k K' where
  N := q.N
  τ := Classical.choose ((hG.extM hV).1 q.τ q.id0)
  id0 := (Classical.choose_spec ((hG.extM hV).1 q.τ q.id0)).1
  T := i q.T
  ε := q.ε
  expand_radius := by
    classical
    ext d
    rw [(Classical.choose_spec ((hG.extM hV).1 q.τ q.id0)).2.1, q.expand_radius, coeff_C, coeff_C]
    split_ifs <;> simp

theorem extendsFixing_extendPresentation (hG : GaussExtensionProperties k) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalExtension i v) (q : LocalPresentation k K) :
    ExtendsFixing i v q.τ (extendPresentation hG hV q).τ := (Classical.choose_spec ((hG.extM hV).1 q.τ q.id0)).2

theorem exists_isVariableTorus (hDeformationExtensionProperties : DeformationExtensionProperties k) {s : ℕ} {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalExtension i v) (b : Fin s) :
    ∃ τ : SeriesAlgHom k K' Unit, IsVariableTorus i v b τ := by
  classical
  obtain ⟨τ, -, h1, h2⟩ := hDeformationExtensionProperties.ext i v ((constSeriesAlgHom k Unit).comp i)
    (fun b' => if b' = b then C (v b') * (1 + X ()) else C (v b')) hV.1 hV.2
    (fun f => by simp only [AlgHom.comp_apply, constSeriesAlgHom_apply, constantCoeff_C])
    (fun b' => by split_ifs <;> simp)
  exact ⟨τ, fun f => by rw [h1]; simp only [AlgHom.comp_apply, constSeriesAlgHom_apply], h2⟩

end
end Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
