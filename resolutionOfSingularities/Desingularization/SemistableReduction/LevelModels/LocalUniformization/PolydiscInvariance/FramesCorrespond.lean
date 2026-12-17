import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MapSpace
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

structure FramesCorrespond {j j' : ℕ} (F : EquivariantVarietyWithBoundary vk K j) (F' : EquivariantVarietyWithBoundary vk K' j') (κ : K ≃ₐ[k] K') : Prop where
  X : F'.X = mapSpace κ F.X
  π : ∀ R ∈ F.X, F'.π (mapSubalgebra κ R) = (κ : K → K') '' F.π R
  hom : ∀ x, CommutativeAlgebra.IsHomogeneous F.G x ↔ CommutativeAlgebra.IsHomogeneous F'.G (κ x)

variable (κ : K ≃ₐ[k] K')

theorem FramesCorrespond.symm {j j' : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {F' : EquivariantVarietyWithBoundary vk K' j'} (h : FramesCorrespond F F' κ) : FramesCorrespond F' F κ.symm := by
  refine ⟨?_, fun R' hR' => ?_, fun y => ?_⟩
  · rw [h.X, mapSpace_symm_mapSpace]
  · have hR : mapSubalgebra κ.symm R' ∈ F.X := by rw [h.X] at hR'; exact hR'
    have hπ := h.π _ hR
    rw [mapSubalgebra_mapSubalgebra_symm] at hπ
    rw [hπ, image_symm_image]
  · rw [h.hom (κ.symm y)]; simp

theorem pullback_congr {W : ModelSpace vk K} {J J' : IdealSheaf vk K} (h : ∀ R ∈ W, J R = J' R) : pullback W J = pullback W J' := by
  funext S; unfold pullback; congr 1; ext f
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rw [← h R hR]; exact hf⟩
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rw [h R hR]; exact hf⟩

theorem FramesCorrespond.pullback_boundaryIdeal {j j' : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {F' : EquivariantVarietyWithBoundary vk K' j'} (h : FramesCorrespond F F' κ) :
    pullback F'.X F'.π = mapIdeal κ (pullback F.X F.π) := by
  rw [mapIdeal_pullback, h.X]
  apply pullback_congr
  intro R' hR'
  rw [← mapSubalgebra_mapSubalgebra_symm κ R', h.π _ hR', mapIdeal_apply_mapSubalgebra]

theorem isHomogeneousSubalgebra_mapSubalgebra (hGr : GradedSubalgebraProperties vk) {j j' : ℕ} {G : TorusGrading vk K j} {G' : TorusGrading vk K' j'}
    (hom : ∀ x, CommutativeAlgebra.IsHomogeneous G x → CommutativeAlgebra.IsHomogeneous G' (κ x)) {A : Subalgebra vk.integer K} (hA : G.IsHomogeneousSubalgebra A) : G'.IsHomogeneousSubalgebra (mapSubalgebra κ A) := by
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

theorem isHomogeneousIdeal_mapSpace (hB : SpecLocalizationProperties vk) (hGr : GradedSubalgebraProperties vk) {j j' : ℕ} {G : TorusGrading vk K j} {G' : TorusGrading vk K' j'}
    (hom : ∀ x, CommutativeAlgebra.IsHomogeneous G x ↔ CommutativeAlgebra.IsHomogeneous G' (κ x)) {W : ModelSpace vk K} {J : IdealSheaf vk K} (h : G.IsHomogeneousIdeal W J) :
    G'.IsHomogeneousIdeal (mapSpace κ W) (mapIdeal κ J) := by
  intro A' hA' hinv hsub
  have hA : GlobalPrincipalization.IsAffineChart (mapSubalgebra κ.symm A') := (isAffineChart_mapSubalgebra_iff κ.symm hB).2 hA'
  have hinvA : G.IsHomogeneousSubalgebra (mapSubalgebra κ.symm A') := isHomogeneousSubalgebra_mapSubalgebra κ.symm hGr (fun y hy => by rw [hom]; simpa using hy) hinv
  have hsub' : spec (mapSubalgebra κ.symm A') ⊆ W := by
    intro R hR
    have h1 : mapSubalgebra κ R ∈ spec A' := by
      rw [← mapSubalgebra_mapSubalgebra_symm κ A']; exact (mapSubalgebra_mem_spec_iff κ hB).2 (by simpa using hR)
    have h2 := hsub h1; rwa [mapSubalgebra_mem_mapSpace_iff] at h2
  obtain ⟨S, hSA, hShom, hJS⟩ := h _ hA hinvA hsub'
  refine ⟨(κ : K → K') '' S, fun y hy => ?_, fun y hy => ?_, fun R' hR' => ?_⟩
  · rw [mem_image_iff_symm_apply_mem] at hy; have h3 := hSA hy; rw [SetLike.mem_coe, mem_mapSubalgebra] at h3; simpa using h3
  · rw [mem_image_iff_symm_apply_mem] at hy; have h3 := (hom _).1 (hShom _ hy); simp only [AlgEquiv.apply_symm_apply] at h3; exact h3
  · have hR : mapSubalgebra κ.symm R' ∈ spec (mapSubalgebra κ.symm A') := (mapSubalgebra_mem_spec_iff κ.symm hB).2 hR'
    unfold mapIdeal; rw [hJS _ hR, image_span, mapSubalgebra_mapSubalgebra_symm]

theorem isAdmissibleIdeal_mapIdeal (hB : SpecLocalizationProperties vk) (hGr : GradedSubalgebraProperties vk) {j j' : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {F' : EquivariantVarietyWithBoundary vk K' j'}
    (hF : FramesCorrespond F F' κ) {J : IdealSheaf vk K} (h : F.IsAdmissibleIdeal F.X J) : F'.IsAdmissibleIdeal F'.X (mapIdeal κ J) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [hF.X]; exact isCoherentIdealSheaf_mapSpace κ hB h1
  · rw [hF.X]; exact isHomogeneousIdeal_mapSpace κ hB hGr hF.hom h2
  · rw [hF.pullback_boundaryIdeal, hF.X]; exact isCosupportedIn_mapSpace κ h3

section
variable {ζ : SeminormPoint vk K} {ζ' : SeminormPoint vk K'}

theorem support_eq_mapSubalgebra_of_isRestriction (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) : ζ'.R = mapSubalgebra κ ζ.R := by
  ext y; rw [mem_mapSubalgebra, h.1, Subalgebra.mem_comap]; simp

theorem toFun_eq_of_isRestriction (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) (y : K') : ζ'.v y = ζ.v (κ.symm y) := by
  rw [h.2]; simp

theorem hasCenter_mapSubalgebra_iff (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) {R : Subalgebra vk.integer K} :
    ζ'.HasCenter (mapSubalgebra κ R) ↔ ζ.HasCenter R := by
  unfold SeminormPoint.HasCenter
  rw [support_eq_mapSubalgebra_of_isRestriction κ h, mapSubalgebra_le_mapSubalgebra_iff]
  refine and_congr_right fun _ => ⟨fun H f hf => ?_, fun H y hy => ?_⟩
  · have h1 := H (κ f) ((mem_mapSubalgebra κ).2 (by simpa using hf))
    rw [toFun_eq_of_isRestriction κ h, isUnitIn_mapSubalgebra_iff] at h1; simpa using h1
  · rw [mem_mapSubalgebra] at hy; rw [toFun_eq_of_isRestriction κ h, isUnitIn_mapSubalgebra_iff]; exact H _ hy

theorem idealNorm_mapSpace (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) (W : ModelSpace vk K) (J : IdealSheaf vk K) :
    idealNorm (mapSpace κ W) (mapIdeal κ J) ζ' = idealNorm W J ζ := by
  unfold idealNorm; congr 1; ext t
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨R', hR', hc, f, hf, rfl⟩
    rw [← mapSubalgebra_mapSubalgebra_symm κ R'] at hc hf
    rw [hasCenter_mapSubalgebra_iff κ h] at hc; rw [mapIdeal_apply_mapSubalgebra, mem_image_iff_symm_apply_mem] at hf
    exact ⟨_, hR', hc, _, hf, toFun_eq_of_isRestriction κ h f⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    refine ⟨mapSubalgebra κ R, (mapSubalgebra_mem_mapSpace_iff κ).2 hR, (hasCenter_mapSubalgebra_iff κ h).2 hc, κ f, by rw [mapIdeal_apply_mapSubalgebra]; exact ⟨f, hf, rfl⟩, ?_⟩
    rw [toFun_eq_of_isRestriction κ h]; simp

end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
