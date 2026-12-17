import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MapIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

structure FramesCorrespond {j j' : ℕ} (F : TorusVarietyWithBoundary k K j) (F' : TorusVarietyWithBoundary k K' j') (κ : K ≃ₐ[k] K') : Prop where
  X : F'.X = mapSpace κ F.X
  π : ∀ R ∈ F.X, F'.π (mapSubalgebra κ R) = (κ : K → K') '' F.π R
  hom : ∀ x, BirationalSubalgebras.IsHomogeneous F.G x ↔ BirationalSubalgebras.IsHomogeneous F'.G (κ x)

variable (κ : K ≃ₐ[k] K')

theorem FramesCorrespond.symm {j j' : ℕ} {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K' j'} (h : FramesCorrespond F F' κ) : FramesCorrespond F' F κ.symm := by
  refine ⟨?_, fun R' hR' => ?_, fun y => ?_⟩
  · rw [h.X, mapSpace_symm_mapSpace]
  · have hR : mapSubalgebra κ.symm R' ∈ F.X := by rw [h.X] at hR'; exact hR'
    have := h.π _ hR
    rw [mapSubalgebra_mapSubalgebra_symm] at this
    rw [this, symm_image_image]
  · rw [h.hom (κ.symm y)]; simp

theorem pullback_congr {W : BirationalSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) : pullback W J = pullback W J' := by
  funext S; unfold pullback; congr 1; ext f
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rw [← h R hR]; exact hf⟩
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rw [h R hR]; exact hf⟩

theorem FramesCorrespond.pullback_boundaryIdeal {j j' : ℕ} {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K' j'} (h : FramesCorrespond F F' κ) :
    pullback F'.X F'.π = mapIdeal κ (pullback F.X F.π) := by
  rw [mapIdeal_pullback, h.X]
  apply pullback_congr
  intro R' hR'
  rw [← mapSubalgebra_mapSubalgebra_symm κ R', h.π _ hR', mapIdeal_mapSubalgebra]

theorem torusInvariant_mapSubalgebra_of_isHomogeneous (hGr : GradedSubalgebraProperties k) {j j' : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' j'}
    (hom : ∀ x, BirationalSubalgebras.IsHomogeneous G x → BirationalSubalgebras.IsHomogeneous G' (κ x)) {A : Subalgebra k K} (hA : G.IsGradedSubalgebra A) : G'.IsGradedSubalgebra (mapSubalgebra κ A) := by
  classical
  intro y hy
  have hy' : κ.symm y ∈ A := (mem_mapSubalgebra κ).1 hy
  obtain ⟨s, c, hc, he⟩ := hGr.decomp hA hy'
  have hy2 : y = ∑ l ∈ s, κ (c l) := by
    rw [← map_sum, ← he]; simp
  rw [hy2]
  refine Submodule.sum_mem _ fun l _ => ?_
  obtain ⟨l', hl'⟩ := hom (c l) ⟨l, (hc l).1⟩
  refine Submodule.mem_iSup_of_mem l' ⟨hl', ?_⟩
  show κ (c l) ∈ mapSubalgebra κ A
  rw [mem_mapSubalgebra]; simpa using (hc l).2

theorem isHomogeneousIdeal_mapSpace (hB : SubalgebraSpecProperties k) (hGr : GradedSubalgebraProperties k) {j j' : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' j'}
    (hom : ∀ x, BirationalSubalgebras.IsHomogeneous G x ↔ BirationalSubalgebras.IsHomogeneous G' (κ x)) {W : BirationalSpace k K} {J : IdealSheaf k K} (h : G.IsHomogeneousIdeal W J) :
    G'.IsHomogeneousIdeal (mapSpace κ W) (mapIdeal κ J) := by
  intro A' hA' hinv hsub
  have hA : GlobalPresentations.IsAffineChart (mapSubalgebra κ.symm A') := (isAffineChart_mapSubalgebra_iff κ.symm hB).2 hA'
  have hinvA : G.IsGradedSubalgebra (mapSubalgebra κ.symm A') := torusInvariant_mapSubalgebra_of_isHomogeneous κ.symm hGr (fun y hy => by rw [hom]; simpa using hy) hinv
  have hsub' : spec (mapSubalgebra κ.symm A') ⊆ W := by
    intro R hR
    have : mapSubalgebra κ R ∈ spec A' := by
      rw [← mapSubalgebra_mapSubalgebra_symm κ A']; exact (mapSubalgebra_mem_spec_iff κ hB).2 (by simpa using hR)
    have := hsub this; rwa [mapSubalgebra_mem_mapSpace_iff] at this
  obtain ⟨S, hSA, hShom, hJS⟩ := h _ hA hinvA hsub'
  refine ⟨(κ : K → K') '' S, fun y hy => ?_, fun y hy => ?_, fun R' hR' => ?_⟩
  · rw [mem_image_iff_symm_mem] at hy; have := hSA hy; rw [SetLike.mem_coe, mem_mapSubalgebra] at this; simpa using this
  · rw [mem_image_iff_symm_mem] at hy; have := (hom _).1 (hShom _ hy); simp only [AlgEquiv.apply_symm_apply] at this; exact this
  · have hR : mapSubalgebra κ.symm R' ∈ spec (mapSubalgebra κ.symm A') := (mapSubalgebra_mem_spec_iff κ.symm hB).2 hR'
    unfold mapIdeal; rw [hJS _ hR, image_spanIn, mapSubalgebra_mapSubalgebra_symm]

theorem isAdmissibleIdeal_mapIdeal (hB : SubalgebraSpecProperties k) (hGr : GradedSubalgebraProperties k) {j j' : ℕ} {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K' j'}
    (hF : FramesCorrespond F F' κ) {J : IdealSheaf k K} (h : F.IsAdmissibleIdeal F.X J) : F'.IsAdmissibleIdeal F'.X (mapIdeal κ J) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [hF.X]; exact isCoherentIdeal_mapSpace κ hB h1
  · rw [hF.X]; exact isHomogeneousIdeal_mapSpace κ hB hGr hF.hom h2
  · rw [hF.pullback_boundaryIdeal, hF.X]; exact isCosupportedIn_mapSpace κ h3

section
variable {ζ : SeminormPoint k K} {ζ' : SeminormPoint k K'}

theorem support_eq_mapSubalgebra_of_isRestriction (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) : ζ'.R = mapSubalgebra κ ζ.R := by
  ext y; rw [mem_mapSubalgebra, h.1, Subalgebra.mem_comap]; simp

theorem toFun_apply_eq_of_isRestriction (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) (y : K') : ζ'.v y = ζ.v (κ.symm y) := by
  rw [h.2]; simp

theorem hasCenter_mapSubalgebra_iff (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) {R : Subalgebra k K} :
    ζ'.HasCenterOn (mapSubalgebra κ R) ↔ ζ.HasCenterOn R := by
  unfold SeminormPoint.HasCenterOn
  rw [support_eq_mapSubalgebra_of_isRestriction κ h, mapSubalgebra_le_mapSubalgebra_iff]
  refine and_congr_right fun _ => ⟨fun H f hf => ?_, fun H y hy => ?_⟩
  · have := H (κ f) ((mem_mapSubalgebra κ).2 (by simpa using hf))
    rw [toFun_apply_eq_of_isRestriction κ h, isUnitIn_mapSubalgebra_iff] at this; simpa using this
  · rw [mem_mapSubalgebra] at hy; rw [toFun_apply_eq_of_isRestriction κ h, isUnitIn_mapSubalgebra_iff]; exact H _ hy

theorem idealNorm_mapSpace (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) (W : BirationalSpace k K) (J : IdealSheaf k K) :
    idealNorm (mapSpace κ W) (mapIdeal κ J) ζ' = idealNorm W J ζ := by
  unfold idealNorm; congr 1; ext t
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨R', hR', hc, f, hf, rfl⟩
    rw [← mapSubalgebra_mapSubalgebra_symm κ R'] at hc hf
    rw [hasCenter_mapSubalgebra_iff κ h] at hc; rw [mapIdeal_mapSubalgebra, mem_image_iff_symm_mem] at hf
    exact ⟨_, hR', hc, _, hf, toFun_apply_eq_of_isRestriction κ h f⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    refine ⟨mapSubalgebra κ R, (mapSubalgebra_mem_mapSpace_iff κ).2 hR, (hasCenter_mapSubalgebra_iff κ h).2 hc, κ f, by rw [mapIdeal_mapSubalgebra]; exact ⟨f, hf, rfl⟩, ?_⟩
    rw [toFun_apply_eq_of_isRestriction κ h]; simp

end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
