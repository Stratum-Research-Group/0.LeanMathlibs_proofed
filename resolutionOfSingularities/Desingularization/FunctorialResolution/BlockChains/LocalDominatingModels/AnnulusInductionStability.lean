import Desingularization.SemistableReduction.LocalDominatingModels.AnnulusInductionStability
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.AnnulusInductionData
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_dominates_map_of_isCube {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {R' : Subalgebra k B.K} (hR' : R' ∈ B.space) : ∃ R ∈ A.space, Desingularization.LogRegularModels.Dominates R' (R.map i) := by
  have h := hR'
  change R' ∈ B.F.X at h
  rw [hc.X_eq] at h
  obtain ⟨R, hR, hd, -⟩ := h
  exact ⟨R, hR, hd⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.dominates_map_of_isCube (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {u : B.Point} (hu : u ∈ B.F.tube B.space) {z : A.Point} (hz : IsRestriction i u z) {s : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hs : A.F.IsAdmissibleIdeal A.space s) {y : Subalgebra k A.K} {y' : Subalgebra k B.K} (hy : IsCenterOnNormalizedBlowup A.F s z y)
    (hy' : IsCenterOnNormalizedBlowup B.F (pullAlong i A.space s) u y') : Desingularization.LogRegularModels.Dominates y' (y.map i) := by
  obtain ⟨w, -, hr, -, -, h⟩ := (Fm.cubeProperties A B i ι v N hc).2.2.2.2.2.2.1 u hu
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isRestriction_unique hz hr] at hy
  exact h s hs y y' hy hy'

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_eq_of_isCube (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {u : B.Point} (hu : u ∈ B.F.tube B.space) {z : A.Point} (hz : IsRestriction i u z) :
    B.idealNorm B.F.π u = A.idealNorm A.F.π z ∧ ∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → B.idealNorm (pullAlong i A.space J) u = A.idealNorm J z := by
  obtain ⟨w, -, hr, h1, h2, -⟩ := (Fm.cubeProperties A B i ι v N hc).2.2.2.2.2.2.1 u hu
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isRestriction_unique hz hr]
  exact ⟨h1, h2⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.ne_zero_of_eq_spanIn_singleton (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) {p : K} (hp : J R = Desingularization.LogRegularModels.spanIn R {p}) : p ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := L.idls.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isOpenSubspace_self L hX) hJ hR
  intro h0
  have : f ∈ J R := by rw [hT]; exact Submodule.subset_span hfT
  rw [hp, mem_spanIn_singleton_iff] at this
  obtain ⟨r, -, e⟩ := this
  rw [h0, mul_zero] at e
  exact hf0 e

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isMonomialGenerators_boundaryIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {R₀ S : Subalgebra k B.K} (hR₀ : R₀ ∈ B.space) (hS : BirationalAlgebra.IsLocalSubalgebra S)
    (hSR₀ : Desingularization.LogRegularModels.Dominates S R₀) : ∃ p, B.F.π R₀ = Desingularization.LogRegularModels.spanIn R₀ {p} ∧ IsMonomialGenerators B.space B.F.π B.F.π S {p} := by
  obtain ⟨p, hp⟩ := B.pp R₀ hR₀
  have hps := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_eq_spanIn_singleton_of_dominates L B.F.var hR₀ hp hS hSR₀
  have hpR : p ∈ R₀ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.subset_of_isCoherentIdeal L B.F.var B.F.idl R₀ hR₀ (by rw [hp]; exact Submodule.subset_span rfl)
  refine ⟨p, hp, Set.singleton_subset_iff.2 (mem_monomials_of_mem_radical hps (hSR₀.1 hpR) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.ne_zero_of_eq_spanIn_singleton L B.F.var B.F.idl hR₀ hp)
    ⟨hSR₀.1 hpR, 1, mem_spanIn_singleton_iff.2 ⟨1, one_mem _, by ring⟩⟩), hps⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.mem_monomials_pullback_of_mem_monomials (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {R₀ : Subalgebra k B.K} (hR₀ : R₀ ∈ B.space) {m : B.K} (h : m ∈ Desingularization.LogRegularModels.monomials B.F.π R₀) :
    m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback B.space B.F.π) R₀ := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [show Desingularization.LogRegularModels.pullback B.space B.F.π R₀ = B.F.π R₀ from L.idls.pull_self B.F.var B.F.idl hR₀]
  exact h.2.2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_principalIdeal_of_mem_monomials (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {R₀ S : Subalgebra k B.K} (hR₀ : R₀ ∈ B.space) (hS : BirationalAlgebra.IsLocalSubalgebra S)
    (hSR₀ : Desingularization.LogRegularModels.Dominates S R₀) {m : B.K} (hm : m ∈ Desingularization.LogRegularModels.monomials B.F.π R₀) : IsMonomialGenerators B.space B.F.π (principalIdeal m) S {m} := by
  obtain ⟨p, hp, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isMonomialGenerators_boundaryIdeal L B hR₀ hS hSR₀
  exact ⟨Set.singleton_subset_iff.2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.mem_monomials_of_dominates L B.F.var hR₀ hp (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLocalSubalgebra_of_mem L B.F.var hR₀) (dominates_refl _) hS hSR₀
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.mem_monomials_pullback_of_mem_monomials L B hR₀ hm)), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_eq_spanIn_singleton_of_dominates L B.F.var hR₀ rfl hS hSR₀⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {a b : Desingularization.LogRegularModels.IdealSheaf k B.K} (ha : B.IsStable a) (hb : B.IsStable b) : B.IsStable (mulIdeal a b) :=
  ((C.see.st B).2.2 a b ha hb).1
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_addIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {a b : Desingularization.LogRegularModels.IdealSheaf k B.K} (ha : B.IsStable a) (hb : B.IsStable b) : B.IsStable (addIdeal a b) :=
  ((C.see.st B).2.2 a b ha hb).2.1
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {a : Desingularization.LogRegularModels.IdealSheaf k B.K} (ha : B.IsStable a) (n : ℕ) : B.IsStable (powIdeal a n) :=
  ((C.see.st B).2.2 a a ha ha).2.2 n
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_boundaryIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : B.IsStable B.F.π := (C.see.st B).2.1
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_unitIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : B.IsStable B.unitIdeal := (C.see.st B).1

namespace InductionData
variable {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (D : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData A t W)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.isStable_pullbackOfT (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (ht : A.IsStable t) : D.B.IsStable D.pullbackOfT := by
  exact (Fm.cubeProperties A D.B D.i D.ι D.v _ D.cube).2.2.2.1 t ht
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.isStable_pullbackOfW (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hW : A.IsStable W) : D.B.IsStable D.pullbackOfW := by
  exact (Fm.cubeProperties A D.B D.i D.ι D.v _ D.cube).2.2.2.1 W hW
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.isStable_levelIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) : D.B.IsStable D.uniformizerPowAddCommonValue := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_addIdeal C _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_boundaryIdeal C _) _) D.lam_st
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.isStable_commonValueAddUniformizer (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) : D.B.IsStable D.commonValueAddUniformizer := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_addIdeal C _ D.lam_st (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_boundaryIdeal C _)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.isStable_wallLevelIdeal (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hW : A.IsStable W) : D.B.IsStable D.wallLevelIdeal := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ (D.isStable_pullbackOfW Fm hW) (D.isStable_levelIdeal C)
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.isStable_wallLevelCenterIdeal (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hW : A.IsStable W) : D.B.IsStable D.wallLevelCenterIdeal := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ (D.isStable_wallLevelIdeal Fm C hW) D.st_s'
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.isStable_weightedIdeal (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hW : A.IsStable W) : D.B.IsStable D.weightedIdeal :=
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ (D.isStable_pullbackOfW Fm hW) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ D.st_s _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ (D.isStable_commonValueAddUniformizer C) _))
end InductionData

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
