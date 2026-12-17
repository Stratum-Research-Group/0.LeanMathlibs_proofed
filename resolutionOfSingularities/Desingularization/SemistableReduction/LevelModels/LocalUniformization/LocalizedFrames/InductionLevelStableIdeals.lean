import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.InductionLevelData
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_dominates_map_of_isCube {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) {R' : Subalgebra vk.integer B.K} (hR' : R' ∈ B.variety) : ∃ R ∈ A.variety, Dominates R' (R.map (i.restrictScalars vk.integer)) := by
  have h := hR'
  change R' ∈ B.F.X at h
  rw [hc.X_eq] at h
  obtain ⟨R, hR, hd, -⟩ := h
  exact ⟨R, hR, hd⟩

theorem dominates_map_of_isCube (Fm : CubeFamilyProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) {u : B.Point} (hu : u ∈ B.F.tube B.variety) {z : A.Point} (hz : IsRestriction i u z) {s : IdealSheaf vk A.K}
    (hs : A.F.IsAdmissibleIdeal A.variety s) {y : Subalgebra vk.integer A.K} {y' : Subalgebra vk.integer B.K} (hy : IsCenterOnModel A.F s z y)
    (hy' : IsCenterOnModel B.F (pullbackIdeal i A.variety s) u y') : Dominates y' (y.map (i.restrictScalars vk.integer)) := by
  obtain ⟨w, -, hr, -, -, h⟩ := (Fm.cube_properties A B i ι v N hc).2.2.2.2.2.2.1 u hu
  rw [eq_of_isRestriction hz hr] at hy
  exact h s hs y y' hy hy'

theorem idealNorm_eq_of_isCube (Fm : CubeFamilyProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) {u : B.Point} (hu : u ∈ B.F.tube B.variety) {z : A.Point} (hz : IsRestriction i u z) :
    B.idealNorm B.F.π u = A.idealNorm A.F.π z ∧ ∀ J, IsCoherentIdealSheaf A.variety J → B.idealNorm (pullbackIdeal i A.variety J) u = A.idealNorm J z := by
  obtain ⟨w, -, hr, h1, h2, -⟩ := (Fm.cube_properties A B i ι v N hc).2.2.2.2.2.2.1 u hu
  rw [eq_of_isRestriction hz hr]
  exact ⟨h1, h2⟩

theorem ne_zero_of_eq_span_singleton (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {X : ModelSpace vk K} (hX : IsSeparatedVariety X)
    {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf X J) {R : Subalgebra vk.integer K} (hR : R ∈ X) {p : K} (hp : J R = span R {p}) : p ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := L.idls.at_pt (isOpenSubspace_self L hX) hJ hR
  intro h0
  have : f ∈ J R := by rw [hT]; exact Submodule.subset_span hfT
  rw [hp, mem_span_singleton_iff] at this
  obtain ⟨r, -, e⟩ := this
  rw [h0, mul_zero] at e
  exact hf0 e

theorem exists_boundaryIdeal_isGeneratedByMonomialsAt (L : AlgebraicLemmas vk) (B : LocalizedFrame vk) {R₀ S : Subalgebra vk.integer B.K} (hR₀ : R₀ ∈ B.variety) (hS : CommutativeAlgebra.IsLocalSubalgebra S)
    (hSR₀ : Dominates S R₀) : ∃ p, B.F.π R₀ = span R₀ {p} ∧ IsGeneratedByMonomialsAt B.variety B.F.π B.F.π S {p} := by
  obtain ⟨p, hp⟩ := B.pp R₀ hR₀
  have hps := pullback_eq_span_of_dominates L B.F.var hR₀ hp hS hSR₀
  have hpR : p ∈ R₀ := apply_subset_of_isCoherentIdealSheaf L B.F.var B.F.idl R₀ hR₀ (by rw [hp]; exact Submodule.subset_span rfl)
  refine ⟨p, hp, Set.singleton_subset_iff.2 (mem_monomials_of_mem_radical_span hps (hSR₀.1 hpR) (ne_zero_of_eq_span_singleton L B.F.var B.F.idl hR₀ hp)
    ⟨hSR₀.1 hpR, 1, mem_span_singleton_iff.2 ⟨1, one_mem _, by ring⟩⟩), hps⟩

theorem mem_monomials_pullback_of_mem_monomials (L : AlgebraicLemmas vk) (B : LocalizedFrame vk) {R₀ : Subalgebra vk.integer B.K} (hR₀ : R₀ ∈ B.variety) {m : B.K} (h : m ∈ monomials B.F.π R₀) :
    m ∈ monomials (pullback B.variety B.F.π) R₀ := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [show pullback B.variety B.F.π R₀ = B.F.π R₀ from L.idls.pull_self B.F.var B.F.idl hR₀]
  exact h.2.2

theorem principalIdeal_isGeneratedByMonomialsAt (L : AlgebraicLemmas vk) (B : LocalizedFrame vk) {R₀ S : Subalgebra vk.integer B.K} (hR₀ : R₀ ∈ B.variety) (hS : CommutativeAlgebra.IsLocalSubalgebra S)
    (hSR₀ : Dominates S R₀) {m : B.K} (hm : m ∈ monomials B.F.π R₀) : IsGeneratedByMonomialsAt B.variety B.F.π (principalIdeal m) S {m} := by
  obtain ⟨p, hp, -⟩ := exists_boundaryIdeal_isGeneratedByMonomialsAt L B hR₀ hS hSR₀
  exact ⟨Set.singleton_subset_iff.2 (mem_monomials_of_dominates L B.F.var hR₀ hp (isLocalSubalgebra_of_mem L B.F.var hR₀) (dominates_refl _) hS hSR₀
    (mem_monomials_pullback_of_mem_monomials L B hR₀ hm)), pullback_eq_span_of_dominates L B.F.var hR₀ rfl hS hSR₀⟩

theorem isStableIdeal_idealMul (C : LogTaylorCalculus vk) (B : LocalizedFrame vk) {a b : IdealSheaf vk B.K} (ha : B.IsStableIdeal a) (hb : B.IsStableIdeal b) : B.IsStableIdeal (idealMul a b) :=
  ((C.see.st B).2.2 a b ha hb).1
theorem isStableIdeal_idealAdd (C : LogTaylorCalculus vk) (B : LocalizedFrame vk) {a b : IdealSheaf vk B.K} (ha : B.IsStableIdeal a) (hb : B.IsStableIdeal b) : B.IsStableIdeal (idealAdd a b) :=
  ((C.see.st B).2.2 a b ha hb).2.1
theorem isStableIdeal_idealPow (C : LogTaylorCalculus vk) (B : LocalizedFrame vk) {a : IdealSheaf vk B.K} (ha : B.IsStableIdeal a) (n : ℕ) : B.IsStableIdeal (idealPow a n) :=
  ((C.see.st B).2.2 a a ha ha).2.2 n
theorem isStableIdeal_boundaryIdeal (C : LogTaylorCalculus vk) (B : LocalizedFrame vk) : B.IsStableIdeal B.F.π := (C.see.st B).2.1
theorem isStableIdeal_unitIdeal (C : LogTaylorCalculus vk) (B : LocalizedFrame vk) : B.IsStableIdeal B.unitIdeal := (C.see.st B).1

namespace InductionLevelData
variable {A : LocalizedFrame vk} {t W : IdealSheaf vk A.K} (D : InductionLevelData A t W)
theorem isStableIdeal_pulledCenterIdeal (Fm : CubeFamilyProperties vk) (ht : A.IsStableIdeal t) : D.B.IsStableIdeal D.pulledCenterIdeal := by
  exact (Fm.cube_properties A D.B D.i D.ι D.v _ D.cube).2.2.2.1 t ht
theorem isStableIdeal_pulledWallIdeal (Fm : CubeFamilyProperties vk) (hW : A.IsStableIdeal W) : D.B.IsStableIdeal D.pulledWallIdeal := by
  exact (Fm.cube_properties A D.B D.i D.ι D.v _ D.cube).2.2.2.1 W hW
theorem isStableIdeal_levelIdeal (C : LogTaylorCalculus vk) : D.B.IsStableIdeal D.levelIdeal := isStableIdeal_idealAdd C _ (isStableIdeal_idealPow C _ (isStableIdeal_boundaryIdeal C _) _) D.lam_st
theorem isStableIdeal_shiftedIdeal (C : LogTaylorCalculus vk) : D.B.IsStableIdeal D.shiftedIdeal := isStableIdeal_idealAdd C _ D.lam_st (isStableIdeal_boundaryIdeal C _)
theorem isStableIdeal_wallLevelIdeal (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hW : A.IsStableIdeal W) : D.B.IsStableIdeal D.wallLevelIdeal := isStableIdeal_idealMul C _ (D.isStableIdeal_pulledWallIdeal Fm hW) (D.isStableIdeal_levelIdeal C)
theorem isStableIdeal_wallLevelIdealMulRefined (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hW : A.IsStableIdeal W) : D.B.IsStableIdeal D.wallLevelIdealMulRefined := isStableIdeal_idealMul C _ (D.isStableIdeal_wallLevelIdeal Fm C hW) D.st_s'
theorem isStableIdeal_twistedWallIdeal (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hW : A.IsStableIdeal W) : D.B.IsStableIdeal D.twistedWallIdeal :=
  isStableIdeal_idealMul C _ (D.isStableIdeal_pulledWallIdeal Fm hW) (isStableIdeal_idealMul C _ (isStableIdeal_idealPow C _ D.st_s _) (isStableIdeal_idealPow C _ (D.isStableIdeal_shiftedIdeal C) _))
end InductionLevelData

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
