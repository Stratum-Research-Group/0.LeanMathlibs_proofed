import Desingularization.SemistableReduction.LocalDominatingModels.SpanInIdealArithmetic
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.StableIdealOperations
namespace Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.idealNorm_principalIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R₀ : Subalgebra k K} (h0 : R₀ ∈ W) {w : Desingularization.LogRegularModels.SeminormPoint k K}
    (hc : w.HasCenter R₀) {x : K} (hx : x ∈ R₀) : Desingularization.LogRegularModels.idealNorm W (principalIdeal x) w = w.v x := by
  obtain ⟨⟨g, hg, e⟩, -⟩ := L.valuation_point.norm (J := principalIdeal x) hW h0 hc (Set.finite_singleton x) (Set.singleton_nonempty x)
    (Set.singleton_subset_iff.2 hx) rfl
  rw [Set.mem_singleton_iff.1 hg] at e; exact e
end

section
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isOnWall_of_isPrincipalAt (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) {M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (ha : A.IsStable a) (hb : A.IsStable b) {X : Desingularization.LogRegularModels.IdealSheaf k B.K} (hX : B.IsStable X) {u : B.Point} {w : A.Point} (hu : u ∈ B.F.tube B.space)
    (hr : IsRestriction i u w) (hwall : u.v μ ^ M * A.idealNorm b w = A.idealNorm a w) {R' : Subalgebra k B.K} (hc' : IsCenterOnNormalizedBlowup B.F X u R')
    (pa : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a)) R') (pb : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space b)) R')
    (pw : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (wallIdeal i A.space μ M a b)) R') : IsOnWall i A.space μ M a b R' := by
  obtain ⟨R₀, h0, hd0⟩ := exists_dominates_of_mem_normalizedBlowup hc'.1
  have hl' : BirationalAlgebra.IsLocalSubalgebra R' := L.valuation_point.cen_loc hc'.2
  have qa := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_pullAlong Fm hc ha).1
  have qb := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_pullAlong Fm hc hb).1
  have qm := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_principalIdeal_pow_of_isOneVariableCube C Fm hc M).1
  have qP := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_mulIdeal C (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_principalIdeal_pow_of_isOneVariableCube C Fm hc M) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_pullAlong Fm hc hb)).1
  obtain ⟨f, hfm, ef, -⟩ := C.cn.pr_mono hX.1 qa hc'.1 pa
  obtain ⟨g, hgm, eg, -⟩ := C.cn.pr_mono hX.1 qb hc'.1 pb
  have ops := L.idls.pull_ops (I := principalIdeal (μ ^ M)) (J := pullAlong i A.space b) B.F.var hl' ⟨R₀, h0, hd0⟩
  have eP : Desingularization.LogRegularModels.pullback B.space (mulIdeal (principalIdeal (μ ^ M)) (pullAlong i A.space b)) R' = Desingularization.LogRegularModels.spanIn R' {μ ^ M * g} := by
    rw [ops.1]; exact mulIdeal_eq_spanIn_mul (pullback_principalIdeal h0 hd0 _) eg
  have hut : u ∈ B.F.tube {R'} := ⟨hu.1, hu.2.1, R', Set.mem_singleton _, hc'.2⟩
  obtain ⟨Rc, hRc, hcc⟩ := hu.2.2
  have hμ : μ ∈ Rc := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.mem_monomials_of_isOneVariableCube Fm hc Rc hRc).1
  have nP : B.idealNorm (mulIdeal (principalIdeal (μ ^ M)) (pullAlong i A.space b)) u = B.idealNorm (pullAlong i A.space a) u := by
    show Desingularization.LogRegularModels.idealNorm B.space _ u = Desingularization.LogRegularModels.idealNorm B.space _ u
    rw [(L.valuation_point.norm_ops B.F.var qm.1 qb.1 ⟨Rc, hRc, hcc⟩).1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.idealNorm_principalIdeal L B.F.var hRc hcc (pow_mem hμ M),
      toFun_pow u (hcc.1 hμ)]
    have e1 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.idealNorm_pullAlong Fm hc hu hr hb.1.1
    have e2 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.idealNorm_pullAlong Fm hc hu hr ha.1.1
    simp only [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.idealNorm] at e1 e2
    rw [e1, e2, hwall]
  have pw' : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (addIdeal (mulIdeal (principalIdeal (μ ^ M)) (pullAlong i A.space b)) (pullAlong i A.space a))) R' := pw
  have pw'' : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (addIdeal (pullAlong i A.space a) (mulIdeal (principalIdeal (μ ^ M)) (pullAlong i A.space b)))) R' := by
    rw [addIdeal_comm]; exact pw'
  have l1 := C.cn.level hX.1 qP qa hc'.1 pw' hut
  have l2 := C.cn.level hX.1 qa qP hc'.1 pw'' hut
  have eq : Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a) R' = Desingularization.LogRegularModels.pullback B.space (mulIdeal (principalIdeal (μ ^ M)) (pullAlong i A.space b)) R' :=
    Set.Subset.antisymm (l1.2 nP.ge) (l2.2 nP.le)
  rw [ef, eP] at eq
  have hμ0 : μ ≠ 0 := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.mem_monomials_of_isOneVariableCube Fm hc Rc hRc).2.1
  refine ⟨f, g, ?_, ?_, isUnitIn_div_of_spanIn_eq eq hfm.2.1 (mul_ne_zero (pow_ne_zero _ hμ0) hgm.2.1)⟩
  · rw [← (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.pullback_pullAlong L hc h0 hl' hd0 a).1, ef]
  · rw [← (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.pullback_pullAlong L hc h0 hl' hd0 b).1, eg]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isOnWall_of_dominates (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) {M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} {R₀ R' R'' : Subalgebra k B.K}
    (h0 : R₀ ∈ B.space) (hl' : BirationalAlgebra.IsLocalSubalgebra R') (hl'' : BirationalAlgebra.IsLocalSubalgebra R'') (hd0 : Desingularization.LogRegularModels.Dominates R' R₀) (hd : Desingularization.LogRegularModels.Dominates R'' R')
    (ow : IsOnWall i A.space μ M a b R') : IsOnWall i A.space μ M a b R'' := by
  obtain ⟨f, g, ef, eg, hu⟩ := ow
  have tr : ∀ J : Desingularization.LogRegularModels.IdealSheaf k A.K, pullAlong i A.space J R'' = Desingularization.LogRegularModels.spanIn R'' (pullAlong i A.space J R') := fun J => by
    rw [← (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.pullback_pullAlong L hc h0 hl'' (dominates_trans hd hd0) J).1, ← (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.pullback_pullAlong L hc h0 hl' hd0 J).1]
    exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.pullback_eq_spanIn_of_dominates L B.F.var h0 hl' hl'' hd0 hd _
  refine ⟨f, g, ?_, ?_, hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · rw [tr, ef, spanIn_spanIn_of_le hd.1]
  · rw [tr, eg, spanIn_spanIn_of_le hd.1]
end
end Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
