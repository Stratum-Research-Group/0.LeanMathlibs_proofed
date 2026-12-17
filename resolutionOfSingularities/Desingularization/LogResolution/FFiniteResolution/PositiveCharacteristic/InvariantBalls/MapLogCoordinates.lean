import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.FrameCorrespondence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (κ : K ≃ₐ[k] K')

theorem image_nonUnitsIn (R : Subalgebra k K) : (κ : K → K') '' nonUnitsIn R = nonUnitsIn (mapSubalgebra κ R) := by
  ext y; rw [mem_image_iff_symm_mem, mem_nonUnitsIn_mapSubalgebra]

theorem image_radicalIn (R : Subalgebra k K) (S : Set K) : (κ : K → K') '' radicalIn R S = radicalIn (mapSubalgebra κ R) ((κ : K → K') '' S) := by
  ext y; rw [mem_image_iff_symm_mem, mem_radicalIn_mapSubalgebra_image]

theorem isResiduePBasisLift_mapSubalgebra {R : Subalgebra k K} {d : ℕ} {W : Fin d → K} (h : IsResiduePBasisLift R W) :
    IsResiduePBasisLift (mapSubalgebra κ R) (fun i => κ (W i)) := by
  have he : ringExpChar K' = ringExpChar K := by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K', Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]
  unfold IsResiduePBasisLift at h ⊢
  rw [he]
  obtain ⟨h1, h2, h3⟩ := h
  have hsum : ∀ c : (Fin d → Fin (ringExpChar K)) → K,
      κ (∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ ringExpChar K) =
        ∑ β, (∏ i, κ (W i) ^ (β i : ℕ)) * κ (c β) ^ ringExpChar K := fun c => by
    simp only [map_sum, map_mul, map_prod, map_pow]
  refine ⟨fun i => ?_, fun f hf => ?_, fun c hc hs β => ?_⟩
  · rw [mem_mapSubalgebra, AlgEquiv.symm_apply_apply]; exact h1 i
  · rw [mem_mapSubalgebra] at hf
    obtain ⟨c, hcR, hc⟩ := h2 _ hf
    refine ⟨fun β => κ (c β), fun β => by rw [mem_mapSubalgebra, AlgEquiv.symm_apply_apply]; exact hcR β, ?_⟩
    rw [← image_nonUnitsIn]
    refine ⟨_, hc, ?_⟩
    rw [map_sub, hsum, AlgEquiv.apply_symm_apply]
  · have hc' : ∀ β, κ.symm (c β) ∈ R := fun β => by have := hc β; rwa [mem_mapSubalgebra] at this
    have hs' : ∑ β, (∏ i, W i ^ (β i : ℕ)) * (κ.symm (c β)) ^ ringExpChar K ∈ nonUnitsIn R := by
      rw [← image_nonUnitsIn] at hs
      obtain ⟨x, hx, hxe⟩ := hs
      have : x = ∑ β, (∏ i, W i ^ (β i : ℕ)) * (κ.symm (c β)) ^ ringExpChar K := by
        apply κ.injective
        rw [hxe, hsum]; simp only [AlgEquiv.apply_symm_apply]
      rwa [← this]
    have := h3 _ hc' hs' β
    rw [← image_nonUnitsIn]; exact ⟨_, this, by simp⟩

theorem coe_prod_map_zpow {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    (((∏ i, (Units.map (κ : K →* K') (e i)) ^ a i : K'ˣ)) : K') = κ ((∏ i, e i ^ a i : Kˣ) : K) := by
  have hm : Units.map (κ : K →* K') (∏ i, e i ^ a i) = ∏ i, (Units.map (κ : K →* K') (e i)) ^ a i := by
    rw [map_prod]; simp only [map_zpow]
  rw [← hm]; rfl

noncomputable def mapLogCoord {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {πR' : Set K'}
    (hπ : πR' = (κ : K → K') '' πR) : LogCoordinates (mapSubalgebra κ R) πR' where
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
    rw [← image_nonUnitsIn, C.maxl, image_spanIn]
    congr 1
    rw [Set.image_union, ← Set.range_comp]
    congr 1
    ext y; simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, ⟨a, ha, ha0, rfl⟩, rfl⟩; exact ⟨a, ha, ha0, (coe_prod_map_zpow κ C.e a).symm⟩
    · rintro ⟨a, ha, ha0, rfl⟩; exact ⟨_, ⟨a, ha, ha0, rfl⟩, (coe_prod_map_zpow κ C.e a).symm⟩
  res := isResiduePBasisLift_mapSubalgebra κ C.res
  dim := IsPDegree.of_ringEquiv κ.toRingEquiv C.dim
  bdry := by
    obtain ⟨a₀, ha₀, h1, h2⟩ := C.bdry
    refine ⟨a₀, ha₀, h1, ?_⟩
    rw [hπ, ← image_radicalIn, h2, image_radicalIn, Set.image_singleton, coe_prod_map_zpow]

theorem mapLogCoord_baseUnits {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {πR' : Set K'}
    (hπ : πR' = (κ : K → K') '' πR) (i : Fin C.r) : ((mapLogCoord κ C hπ).e i : K') = κ (C.e i) := rfl

noncomputable def mapTaylor {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K' :=
  Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom ((MvPowerSeries.map (σ := σ) (κ : K →+* K')).comp
    ((τ : K →+* MvPowerSeries σ K).comp ((κ.symm : K' →ₐ[k] K) : K' →+* K)))

theorem mapTaylor_apply {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (f : K) :
    mapTaylor κ τ (κ f) = MvPowerSeries.map (κ : K →+* K') (τ f) := by
  show MvPowerSeries.map (κ : K →+* K') (τ (κ.symm (κ f))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem gaussNorm_map_of_isRestriction {σ : Type} {ζ : SeminormPoint k K} {ζ' : SeminormPoint k K'} (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ)
    (F : MvPowerSeries σ K) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ' (MvPowerSeries.map (κ : K →+* K') F) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ F := by
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm; congr 1; funext d
  rw [MvPowerSeries.coeff_map, toFun_apply_eq_of_isRestriction κ h]; simp

theorem hasTaylorFamily_mapSubalgebra {π : IdealSheaf k K} {π' : IdealSheaf k K'} {R : Subalgebra k K} (hπ : π' (mapSubalgebra κ R) = (κ : K → K') '' π R)
    {P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop} {P' : ∀ σ : Type, (K' → MvPowerSeries σ K') → Prop}
    (hP : ∀ σ (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K), P σ τ → P' σ (mapTaylor κ τ)) (h : HasTaylorFamily π R P) :
    HasTaylorFamily π' (mapSubalgebra κ R) P' := by
  obtain ⟨C, τ, h0, hT, hPτ⟩ := h
  refine ⟨mapLogCoord κ C hπ, mapTaylor κ τ, fun y => ?_, ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, hP _ τ hPτ⟩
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

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
