import Desingularization.SemistableReduction.LocalDominatingModels.StableIdealOperations
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.MonomialSpans
namespace Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_pullAlong (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : A.IsStable J) :
    B.IsStable (pullAlong i A.space J) :=
  (Fm.cubeProperties A B i Unit _ _ hc).2.2.2.1 J hJ

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_principalIdeal_of_isOneVariableCube (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) : B.IsStable (principalIdeal μ) :=
  ((Fm.cubeProperties A B i Unit _ _ hc).2.2.2.2.2.1 ()).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.mem_monomials_of_isOneVariableCube (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) : ∀ R' ∈ B.space, μ ∈ Desingularization.LogRegularModels.monomials B.F.π R' :=
  ((Fm.cubeProperties A B i Unit _ _ hc).2.2.2.2.2.1 ()).2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_mulIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {F : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {a b : Desingularization.LogRegularModels.IdealSheaf k F.K} (ha : F.IsStable a) (hb : F.IsStable b) : F.IsStable (mulIdeal a b) :=
  ((C.see.st F).2.2 a b ha hb).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_addIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {F : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {a b : Desingularization.LogRegularModels.IdealSheaf k F.K} (ha : F.IsStable a) (hb : F.IsStable b) : F.IsStable (addIdeal a b) :=
  ((C.see.st F).2.2 a b ha hb).2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_powIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {F : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {a : Desingularization.LogRegularModels.IdealSheaf k F.K} (ha : F.IsStable a) (n : ℕ) : F.IsStable (powIdeal a n) :=
  ((C.see.st F).2.2 a a ha ha).2.2 n

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_principalIdeal_pow_of_isOneVariableCube (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) (M : ℕ) : B.IsStable (principalIdeal (μ ^ M)) := by
  rw [principalIdeal_pow]; exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_powIdeal C (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_principalIdeal_of_isOneVariableCube Fm hc) M

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_wallIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) (M : ℕ) {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} (ha : A.IsStable a)
    (hb : A.IsStable b) : B.IsStable (wallIdeal i A.space μ M a b) :=
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_addIdeal C (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_mulIdeal C (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_principalIdeal_pow_of_isOneVariableCube C Fm hc M) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_pullAlong Fm hc hb)) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_pullAlong Fm hc ha)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.idealNorm_pullAlong (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) {u : B.Point} {w : A.Point} (hu : u ∈ B.F.tube B.space)
    (hr : IsRestriction i u w) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) : B.idealNorm (pullAlong i A.space J) u = A.idealNorm J w := by
  obtain ⟨w', -, hr', -, hn, -⟩ := (Fm.cubeProperties A B i Unit _ _ hc).2.2.2.2.2.2.1 u hu
  obtain rfl := eq_of_isRestriction hr hr'
  exact hn J hJ

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isPrincipalAtCenter_principalIdeal {F : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {s : Desingularization.LogRegularModels.IdealSheaf k F.K} {u : F.Point} {R : Subalgebra k F.K} (h : IsCenterOnNormalizedBlowup F.F s u R) (f : F.K) :
    IsPrincipalAtCenterOnBlowup F.F s (principalIdeal f) u := by
  obtain ⟨R₀, h0, hd⟩ := exists_dominates_of_mem_normalizedBlowup h.1
  exact ⟨R, h, f, pullback_principalIdeal h0 hd f⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.modelBoundsTaylorNorm_principalIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {F : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {s : Desingularization.LogRegularModels.IdealSheaf k F.K} (hs : F.IsStable s) {f : F.K} (hf : F.IsStable (principalIdeal f)) {u : F.Point}
    (hu : u ∈ F.F.tube F.space) (hg : IsLogRegularAtCenterOnBlowup F.F s u) : F.ModelBoundsTaylorNorm s (principalIdeal f) u := by
  obtain ⟨R, hR, -⟩ := id hg
  exact C.cn.pr_see F.pp hs.1 hf.1 hu hg (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isPrincipalAtCenter_principalIdeal hR f)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.modelBoundsTaylorNorm_principalIdeal_pow_of_isOneVariableCube (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) {M : ℕ} (hM : 0 < M) {s : Desingularization.LogRegularModels.IdealSheaf k B.K}
    (hs : B.IsStable s) {u : B.Point} (hu : u ∈ B.F.tube B.space) (hg : IsLogRegularAtCenterOnBlowup B.F s u) : B.ModelBoundsTaylorNorm s (principalIdeal (μ ^ M)) u := by
  rw [principalIdeal_pow]
  exact ((C.see.ops B s _ _ hs.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_principalIdeal_of_isOneVariableCube Fm hc).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_principalIdeal_of_isOneVariableCube Fm hc).1 u hu).2.2.1 M hM).2
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.modelBoundsTaylorNorm_principalIdeal C hs (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_principalIdeal_of_isOneVariableCube Fm hc) hu hg)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.modelBoundsTaylorNorm_wallIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) {M : ℕ} (hM : 0 < M) {a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (ha : A.IsStable a) (hb : A.IsStable b) {s : Desingularization.LogRegularModels.IdealSheaf k B.K} (hs : B.IsStable s) {u : B.Point} (hu : u ∈ B.F.tube B.space)
    (h1 : B.ModelBoundsTaylorNorm s (pullAlong i A.space a) u) (h2 : B.ModelBoundsTaylorNorm s (pullAlong i A.space b) u) :
    B.ModelBoundsTaylorNorm s (wallIdeal i A.space μ M a b) u ∧
      B.ModelBoundsTaylorNorm s (mulIdeal (pullAlong i A.space a) (mulIdeal (pullAlong i A.space b) (wallIdeal i A.space μ M a b))) u := by
  have qa := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_pullAlong Fm hc ha).1
  have qb := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_pullAlong Fm hc hb).1
  have qm := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_principalIdeal_pow_of_isOneVariableCube C Fm hc M).1
  have qw := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_wallIdeal C Fm hc M ha hb).1
  have qmb := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_mulIdeal C (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_principalIdeal_pow_of_isOneVariableCube C Fm hc M) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_pullAlong Fm hc hb)).1
  have hg : IsLogRegularAtCenterOnBlowup B.F s u := (C.see.ops B s _ _ hs.1 qa qa u hu).2.2.2.2.1 h1
  have hm := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.modelBoundsTaylorNorm_principalIdeal_pow_of_isOneVariableCube C Fm hc hM hs hu hg
  have hmb : B.ModelBoundsTaylorNorm s (mulIdeal (principalIdeal (μ ^ M)) (pullAlong i A.space b)) u :=
    (C.see.ops B s _ _ hs.1 qm qb u hu).1.2 ⟨hm, h2⟩
  have hw : B.ModelBoundsTaylorNorm s (wallIdeal i A.space μ M a b) u := (C.see.ops B s _ _ hs.1 qmb qa u hu).2.1 hmb h1
  refine ⟨hw, (C.see.ops B s _ _ hs.1 qa
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_mulIdeal C (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_pullAlong Fm hc hb) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_wallIdeal C Fm hc M ha hb)).1 u hu).1.2
    ⟨h1, (C.see.ops B s _ _ hs.1 qb qw u hu).1.2 ⟨h2, hw⟩⟩⟩

end
end Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
