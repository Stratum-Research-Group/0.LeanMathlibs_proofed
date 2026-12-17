import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FramesCorrespond
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (κ : K ≃ₐ[k] K')

theorem image_nonunitsIn (R : Subalgebra vk.integer K) : (κ : K → K') '' nonunitsIn R = nonunitsIn (mapSubalgebra κ R) := by
  ext y
  rw [mem_image_iff_symm_apply_mem, mem_nonunitsIn_mapSubalgebra_iff]

theorem image_radical (R : Subalgebra vk.integer K) (S : Set K) : (κ : K → K') '' radical R S = radical (mapSubalgebra κ R) ((κ : K → K') '' S) := by
  ext y
  rw [mem_image_iff_symm_apply_mem, mem_radical_mapSubalgebra_image_iff]

theorem map_aeval {σ : Type} (W : σ → K) (p : MvPolynomial σ k) :
    κ (MvPolynomial.aeval W p) = MvPolynomial.aeval (fun i => κ (W i)) p :=
  MvPolynomial.comp_aeval_apply (f := W) (κ : K →ₐ[k] K') p

theorem comp_optionElim {d : ℕ} (f : K) (W : Fin d → K) :
    (fun o : Option (Fin d) => Option.elim o (κ f) (fun i => κ (W i))) = fun o => κ (Option.elim o f W) := by
  funext o
  cases o <;> rfl

theorem isResidueTranscendenceBasis_mapSubalgebra {R : Subalgebra vk.integer K} {d : ℕ} {W : Fin d → K} (h : IsResidueTranscendenceBasis R W) :
    IsResidueTranscendenceBasis (mapSubalgebra κ R) (fun i => κ (W i)) := by
  refine ⟨fun p hp => ?_, fun f hf => ?_⟩
  · rw [← map_aeval, isUnitIn_mapSubalgebra_iff]
    simpa using h.1 p hp
  · rw [mem_mapSubalgebra] at hf
    obtain ⟨q, hq, hq'⟩ := h.2 _ hf
    refine ⟨q, hq, ?_⟩
    have e := comp_optionElim κ (κ.symm f) W
    simp only [AlgEquiv.apply_symm_apply] at e
    rw [e, ← map_aeval, mem_nonunitsIn_mapSubalgebra_iff]
    simpa using hq'

theorem coe_prod_unitsMap_zpow {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    (((∏ i, (Units.map (κ : K →* K') (e i)) ^ a i : K'ˣ)) : K') = κ ((∏ i, e i ^ a i : Kˣ) : K) := by
  have hm : Units.map (κ : K →* K') (∏ i, e i ^ a i) = ∏ i, (Units.map (κ : K →* K') (e i)) ^ a i := by
    rw [map_prod]
    simp only [map_zpow]
  rw [← hm]
  rfl

theorem monomialTerm_unitsMap {r : ℕ} (e : Fin r → Kˣ) (q : k × (Fin r → ℤ)) :
    monomialTerm (fun i => Units.map (κ : K →* K') (e i)) q = κ (monomialTerm e q) := by
  unfold monomialTerm
  rw [map_mul, coe_prod_unitsMap_zpow, AlgEquiv.commutes]

noncomputable def transportLogCoord {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) {πR' : Set K'}
    (hπ : πR' = (κ : K → K') '' πR) : LogCoordinates (mapSubalgebra κ R) πR' where
  r := C.r
  c := C.c
  d := C.d
  e := fun i => Units.map (κ : K →* K') (C.e i)
  m := C.m
  t := C.t
  y := fun i => κ (C.y i)
  W := fun i => κ (C.W i)
  hor := fun h => ⟨(C.hor h).1, fun a => by rw [mem_mapSubalgebra, AlgEquiv.commutes]; exact (C.hor h).2 a⟩
  sharp := C.sharp
  maxl := by
    rw [← image_nonunitsIn, C.maxl, image_span]
    congr 1
    rw [Set.image_union, ← Set.range_comp]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, ⟨a, ha, ha0, ha1, rfl⟩, rfl⟩
      exact ⟨a, ha, ha0, ha1, (monomialTerm_unitsMap κ C.e a).symm⟩
    · rintro ⟨a, ha, ha0, ha1, rfl⟩
      exact ⟨_, ⟨a, ha, ha0, ha1, rfl⟩, (monomialTerm_unitsMap κ C.e a).symm⟩
  res := isResidueTranscendenceBasis_mapSubalgebra κ C.res
  sep := by
    intro f hf
    rw [mem_mapSubalgebra] at hf
    obtain ⟨q, hq0, hq1, hq2⟩ := C.sep _ hf
    refine ⟨q, hq0, ?_, ?_⟩
    all_goals
      have e := comp_optionElim κ (κ.symm f) C.W
      simp only [AlgEquiv.apply_symm_apply] at e
      rw [e, ← map_aeval]
    · rw [mem_nonunitsIn_mapSubalgebra_iff]; simpa using hq1
    · rw [isUnitIn_mapSubalgebra_iff]; simpa using hq2
  dim := by rw [← κ.trdeg_eq]; exact C.dim
  bdry := by
    obtain ⟨a₀, ha₀, h1, h2⟩ := C.bdry
    refine ⟨a₀, ha₀, h1, ?_⟩
    rw [hπ, ← image_radical, h2, image_radical, Set.image_singleton, AlgEquiv.commutes]

theorem transportLogCoord_monomialBase {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) {πR' : Set K'}
    (hπ : πR' = (κ : K → K') '' πR) (i : Fin C.r) : ((transportLogCoord κ C hπ).e i : K') = κ (C.e i) := rfl

noncomputable def transportTaylor {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) : K' →ₐ[k] MvPowerSeries σ K' :=
  (MvPowerSeries.mapAlgHom (σ := σ) (κ : K →ₐ[k] K')).comp (τ.comp (κ.symm : K' →ₐ[k] K))

theorem transportTaylor_apply {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (f : K) :
    transportTaylor κ τ (κ f) = MvPowerSeries.map (κ : K →+* K') (τ f) := by
  simp [transportTaylor, MvPowerSeries.mapAlgHom_apply]

theorem gaussNorm_map_of_isRestriction {σ : Type} {ζ : SeminormPoint vk K} {ζ' : SeminormPoint vk K'} (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ)
    (F : MvPowerSeries σ K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm ζ' (MvPowerSeries.map (κ : K →+* K') F) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm ζ F := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm
  congr 1
  funext d
  rw [MvPowerSeries.coeff_map, toFun_eq_of_isRestriction κ h]
  simp

theorem hasLogTaylorExpansion_mapSubalgebra {π : IdealSheaf vk K} {π' : IdealSheaf vk K'} {R : Subalgebra vk.integer K} (hπ : π' (mapSubalgebra κ R) = (κ : K → K') '' π R)
    {P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop} {P' : ∀ σ : Type, (K' → MvPowerSeries σ K') → Prop}
    (hP : ∀ σ (τ : K →ₐ[k] MvPowerSeries σ K), P σ τ → P' σ (transportTaylor κ τ)) (h : HasLogTaylorExpansion π R P) :
    HasLogTaylorExpansion π' (mapSubalgebra κ R) P' := by
  obtain ⟨C, τ, h0, hT, hPτ⟩ := h
  refine ⟨transportLogCoord κ C hπ, transportTaylor κ τ, fun y => ?_, ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, hP _ τ hPτ⟩
  · show constantCoeff (MvPowerSeries.map (κ : K →+* K') (τ (κ.symm y))) = y
    rw [MvPowerSeries.constantCoeff_map, h0]
    simp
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

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
