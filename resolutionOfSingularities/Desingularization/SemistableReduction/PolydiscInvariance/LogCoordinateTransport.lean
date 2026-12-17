import Desingularization.SemistableReduction.PolydiscInvariance.FrameCorrespondence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (κ : K ≃ₐ[k] K')

theorem image_nonUnits (R : Subalgebra k K) : (κ : K → K') '' Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.nonUnits (mapSubalgebra κ R) := by
  ext y; rw [mem_image_iff_symm_mem, mem_nonUnits_mapSubalgebra]

theorem image_radical (R : Subalgebra k K) (S : Set K) : (κ : K → K') '' Desingularization.LogRegularModels.radical R S = Desingularization.LogRegularModels.radical (mapSubalgebra κ R) ((κ : K → K') '' S) := by
  ext y; rw [mem_image_iff_symm_mem, mem_radical_mapSubalgebra]

theorem apply_aeval {σ : Type} (W : σ → K) (p : MvPolynomial σ k) :
    κ (MvPolynomial.aeval W p) = MvPolynomial.aeval (fun i => κ (W i)) p :=
  MvPolynomial.comp_aeval_apply (f := W) (κ : K →ₐ[k] K') p

theorem optionElim_comp {d : ℕ} (f : K) (W : Fin d → K) :
    (fun o : Option (Fin d) => Option.elim o (κ f) (fun i => κ (W i))) = fun o => κ (Option.elim o f W) := by
  funext o; cases o <;> rfl

theorem isResidueTranscendenceBasis_mapSubalgebra {R : Subalgebra k K} {d : ℕ} {W : Fin d → K} (h : Desingularization.LogRegularModels.IsResidueTranscendenceBasis R W) :
    Desingularization.LogRegularModels.IsResidueTranscendenceBasis (mapSubalgebra κ R) (fun i => κ (W i)) := by
  refine ⟨fun p hp => ?_, fun f hf => ?_⟩
  · rw [← apply_aeval, isUnitIn_mapSubalgebra_iff]; simpa using h.1 p hp
  · rw [mem_mapSubalgebra] at hf
    obtain ⟨q, hq, hq'⟩ := h.2 _ hf
    refine ⟨q, hq, ?_⟩
    have e := optionElim_comp κ (κ.symm f) W
    simp only [AlgEquiv.apply_symm_apply] at e
    rw [e, ← apply_aeval, mem_nonUnits_mapSubalgebra]; simpa using hq'

theorem coe_prod_units_map_zpow {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    (((∏ i, (Units.map (κ : K →* K') (e i)) ^ a i : K'ˣ)) : K') = κ ((∏ i, e i ^ a i : Kˣ) : K) := by
  have hm : Units.map (κ : K →* K') (∏ i, e i ^ a i) = ∏ i, (Units.map (κ : K →* K') (e i)) ^ a i := by
    rw [map_prod]; simp only [map_zpow]
  rw [← hm]; rfl

noncomputable def transportLogCoord {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) {πR' : Set K'}
    (hπ : πR' = (κ : K → K') '' πR) : Desingularization.LogRegularModels.LogCoordinates (mapSubalgebra κ R) πR' where
  r := C.r
  c := C.c
  d := C.d
  e := fun i => Units.map (κ : K →* K') (C.e i)
  Q := C.Q
  y := fun i => κ (C.y i)
  W := fun i => κ (C.W i)
  fg := C.fg
  sat := C.sat
  gen := C.gen
  maxl := by
    rw [← image_nonUnits, C.maxl, image_spanIn]
    congr 1
    rw [Set.image_union, ← Set.range_comp]
    congr 1
    ext y; simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, ⟨a, ha, ha0, rfl⟩, rfl⟩; exact ⟨a, ha, ha0, (coe_prod_units_map_zpow κ C.e a).symm⟩
    · rintro ⟨a, ha, ha0, rfl⟩; exact ⟨_, ⟨a, ha, ha0, rfl⟩, (coe_prod_units_map_zpow κ C.e a).symm⟩
  res := isResidueTranscendenceBasis_mapSubalgebra κ C.res
  sep := by
    intro f hf
    rw [mem_mapSubalgebra] at hf
    obtain ⟨q, hq1, hq2⟩ := C.sep _ hf
    refine ⟨q, ?_, ?_⟩
    all_goals
      have e := optionElim_comp κ (κ.symm f) C.W
      simp only [AlgEquiv.apply_symm_apply] at e
      rw [e, ← apply_aeval]
    · rw [mem_nonUnits_mapSubalgebra]; simpa using hq1
    · rw [isUnitIn_mapSubalgebra_iff]; simpa using hq2
  dim := by rw [← κ.trdeg_eq]; exact C.dim
  bdry := by
    obtain ⟨a₀, ha₀, h1, h2⟩ := C.bdry
    refine ⟨a₀, ha₀, h1, ?_⟩
    rw [hπ, ← image_radical, h2, image_radical, Set.image_singleton, coe_prod_units_map_zpow]

theorem transportLogCoord_monomialBase {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) {πR' : Set K'}
    (hπ : πR' = (κ : K → K') '' πR) (i : Fin C.r) : ((transportLogCoord κ C hπ).e i : K') = κ (C.e i) := rfl

noncomputable def transportSeriesAlgHom {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) : K' →ₐ[k] MvPowerSeries σ K' :=
  (MvPowerSeries.mapAlgHom (σ := σ) (κ : K →ₐ[k] K')).comp (τ.comp (κ.symm : K' →ₐ[k] K))

theorem transportSeriesAlgHom_apply {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (f : K) :
    transportSeriesAlgHom κ τ (κ f) = MvPowerSeries.map (κ : K →+* K') (τ f) := by
  simp [transportSeriesAlgHom, MvPowerSeries.mapAlgHom_apply]

theorem gaussNorm_map {σ : Type} {ζ : Desingularization.LogRegularModels.SeminormPoint k K} {ζ' : Desingularization.LogRegularModels.SeminormPoint k K'} (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ)
    (F : MvPowerSeries σ K) : Desingularization.SemistableReduction.BallPresentations.gaussNorm ζ' (MvPowerSeries.map (κ : K →+* K') F) = Desingularization.SemistableReduction.BallPresentations.gaussNorm ζ F := by
  unfold Desingularization.SemistableReduction.BallPresentations.gaussNorm; congr 1; funext d
  rw [MvPowerSeries.coeff_map, toFun_eq_toFun_symm κ h]; simp

theorem hasLogTaylorExpansion_mapSubalgebra {π : Desingularization.LogRegularModels.IdealSheaf k K} {π' : Desingularization.LogRegularModels.IdealSheaf k K'} {R : Subalgebra k K} (hπ : π' (mapSubalgebra κ R) = (κ : K → K') '' π R)
    {P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop} {P' : ∀ σ : Type, (K' → MvPowerSeries σ K') → Prop}
    (hP : ∀ σ (τ : K →ₐ[k] MvPowerSeries σ K), P σ τ → P' σ (transportSeriesAlgHom κ τ)) (h : HasLogTaylorExpansion π R P) :
    HasLogTaylorExpansion π' (mapSubalgebra κ R) P' := by
  obtain ⟨C, τ, h0, hT, hPτ⟩ := h
  refine ⟨transportLogCoord κ C hπ, transportSeriesAlgHom κ τ, fun y => ?_, ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, hP _ τ hPτ⟩
  · show constantCoeff (MvPowerSeries.map (κ : K →+* K') (τ (κ.symm y))) = y
    rw [MvPowerSeries.constantCoeff_map, h0]; simp
  · show MvPowerSeries.map (κ : K →+* K') (τ (κ.symm (κ (C.e i : K)))) =
      MvPowerSeries.C (κ (C.e i : K)) * (1 + MvPowerSeries.C 1 * X (Sum.inl i))
    rw [AlgEquiv.symm_apply_apply, hT.1 i]
    simp only [map_mul, map_add, map_one, MvPowerSeries.map_C, MvPowerSeries.map_X]
    rfl
  · show MvPowerSeries.map (κ : K →+* K') (τ (κ.symm (κ (C.y i)))) =
      MvPowerSeries.C (κ (C.y i)) + MvPowerSeries.C 1 * X (Sum.inr (Sum.inl i))
    rw [AlgEquiv.symm_apply_apply, hT.2.1 i]
    simp only [map_mul, map_add, map_one, MvPowerSeries.map_C, MvPowerSeries.map_X]
    rfl
  · show MvPowerSeries.map (κ : K →+* K') (τ (κ.symm (κ (C.W i)))) =
      MvPowerSeries.C (κ (C.W i)) + MvPowerSeries.C 1 * X (Sum.inr (Sum.inr i))
    rw [AlgEquiv.symm_apply_apply, hT.2.2 i]
    simp only [map_mul, map_add, map_one, MvPowerSeries.map_C, MvPowerSeries.map_X]
    rfl

end Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
