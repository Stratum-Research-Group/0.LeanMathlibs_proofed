import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.StableIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem idealMul_apply_of_eq_span_singleton {R : Subalgebra vk.integer K} {I J : IdealSheaf vk K} {x y : K} (hI : I R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {x}) (hJ : J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {y}) :
    idealMul I J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {x * y} := by
  have e := span_idealMul (le_refl R) I J
  rw [hI, hJ] at e
  have e2 : idealMul I J R = ((Submodule.span R (idealMul I J R) : Submodule R K) : Set K) := by
    unfold idealMul Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
    rw [Submodule.span_span]
  rw [e2, e]
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  rw [Submodule.span_span, Submodule.span_span, span_mul_span, Set.singleton_mul_singleton]

theorem idealPow_apply_of_eq_span_singleton {R : Subalgebra vk.integer K} {I : IdealSheaf vk K} {g : K} (hI : I R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g}) (n : ℕ) :
    idealPow I n R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g ^ n} := by
  unfold idealPow
  rw [hI]
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  rw [Submodule.span_span, span_pow, Set.singleton_pow]

theorem isUnitIn_div_of_span_eq {R : Subalgebra vk.integer K} {f p : K} (e : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f} = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {p}) (hf : f ≠ 0) (hp : p ≠ 0) :
    IsUnitIn R (p / f) := by
  have h1 : p ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f} := by
    rw [e]
    exact mem_span_singleton_iff.2 ⟨1, one_mem _, (one_mul p).symm⟩
  have h2 : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {p} := by
    rw [← e]
    exact mem_span_singleton_iff.2 ⟨1, one_mem _, (one_mul f).symm⟩
  obtain ⟨r, hr, er⟩ := mem_span_singleton_iff.1 h1
  obtain ⟨s, hs, es⟩ := mem_span_singleton_iff.1 h2
  refine ⟨?_, div_ne_zero hp hf, ?_⟩
  · rw [er, mul_div_assoc, div_self hf, mul_one]
    exact hr
  · rw [inv_div, es, mul_div_assoc, div_self hp, mul_one]
    exact hs

theorem norm_principalIdeal_eq_toFun (L : AlgebraicLemmas vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R₀ : Subalgebra vk.integer K} (h0 : R₀ ∈ W) {w : SeminormPoint vk K}
    (hc : w.HasCenter R₀) {x : K} (hx : x ∈ R₀) : idealNorm W (principalIdeal x) w = w.v x := by
  obtain ⟨⟨g, hg, e⟩, -⟩ := L.valuation_point.norm (J := principalIdeal x) hW h0 hc (Set.finite_singleton x) (Set.singleton_nonempty x)
    (Set.singleton_subset_iff.2 hx) rfl
  rw [Set.mem_singleton_iff.1 hg] at e
  exact e
end

section
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}

theorem onWall_of_isPrincipalAt (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i μ N) {M : ℕ} {a b : IdealSheaf vk A.K}
    (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) {X : IdealSheaf vk B.K} (hX : B.IsStableIdeal X) {u : B.Point} {w : A.Point} (hu : u ∈ B.F.tube B.variety)
    (hr : IsRestriction i u w) (hwall : u.v μ ^ M * A.idealNorm b w = A.idealNorm a w) {R' : Subalgebra vk.integer B.K} (hc' : IsCenterOnModel B.F X u R')
    (pa : IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety a)) R') (pb : IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety b)) R')
    (pw : IsPrincipalAt (pullback B.variety (levelIdeal i A.variety μ M a b)) R') : IsPrincipalWithUnitRatio i A.variety μ M a b R' := by
  obtain ⟨R₀, h0, hd0⟩ := exists_dominates_of_mem_normalizedBlowup hc'.1
  have hl' : CommutativeAlgebra.IsLocalSubalgebra R' := L.valuation_point.cen_loc hc'.2
  have qa := (isStableIdeal_pullbackIdeal Fm hc ha).1
  have qb := (isStableIdeal_pullbackIdeal Fm hc hb).1
  have qm := (isStableIdeal_cubeVariable_pow C Fm hc M).1
  have qP := (isStableIdeal_mul C (isStableIdeal_cubeVariable_pow C Fm hc M) (isStableIdeal_pullbackIdeal Fm hc hb)).1
  obtain ⟨f, hfm, ef, -⟩ := C.cn.pr_mono hX.1 qa hc'.1 pa
  obtain ⟨g, hgm, eg, -⟩ := C.cn.pr_mono hX.1 qb hc'.1 pb
  have ops := L.idls.pull_ops (I := principalIdeal (μ ^ M)) (J := pullbackIdeal i A.variety b) B.F.var hl' ⟨R₀, h0, hd0⟩
  have eP : pullback B.variety (idealMul (principalIdeal (μ ^ M)) (pullbackIdeal i A.variety b)) R' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' {μ ^ M * g} := by
    rw [ops.1]
    exact idealMul_apply_of_eq_span_singleton (pullback_principalIdeal h0 hd0 _) eg
  have hut : u ∈ B.F.tube {R'} := ⟨hu.1, hu.2.1, R', Set.mem_singleton _, hc'.2⟩
  obtain ⟨Rc, hRc, hcc⟩ := hu.2.2
  have hμ : μ ∈ Rc := (cubeVariable_mem_monomials Fm hc Rc hRc).1
  have nP : B.idealNorm (idealMul (principalIdeal (μ ^ M)) (pullbackIdeal i A.variety b)) u = B.idealNorm (pullbackIdeal i A.variety a) u := by
    show idealNorm B.variety _ u = idealNorm B.variety _ u
    rw [(L.valuation_point.norm_ops B.F.var qm.1 qb.1 ⟨Rc, hRc, hcc⟩).1, norm_principalIdeal_eq_toFun L B.F.var hRc hcc (pow_mem hμ M),
      toFun_pow u (hcc.1 hμ)]
    have e1 := idealNorm_pullbackIdeal Fm hc hu hr hb.1.1
    have e2 := idealNorm_pullbackIdeal Fm hc hu hr ha.1.1
    simp only [LocalizedFrame.idealNorm] at e1 e2
    rw [e1, e2, hwall]
  have pw' : IsPrincipalAt (pullback B.variety (idealAdd (idealMul (principalIdeal (μ ^ M)) (pullbackIdeal i A.variety b)) (pullbackIdeal i A.variety a))) R' := pw
  have pw'' : IsPrincipalAt (pullback B.variety (idealAdd (pullbackIdeal i A.variety a) (idealMul (principalIdeal (μ ^ M)) (pullbackIdeal i A.variety b)))) R' := by
    rw [idealAdd_comm]
    exact pw'
  have l1 := C.cn.level hX.1 qP qa hc'.1 pw' hut
  have l2 := C.cn.level hX.1 qa qP hc'.1 pw'' hut
  have eq : pullback B.variety (pullbackIdeal i A.variety a) R' = pullback B.variety (idealMul (principalIdeal (μ ^ M)) (pullbackIdeal i A.variety b)) R' :=
    Set.Subset.antisymm (l1.2 nP.ge) (l2.2 nP.le)
  rw [ef, eP] at eq
  have hμ0 : μ ≠ 0 := (cubeVariable_mem_monomials Fm hc Rc hRc).2.1
  refine ⟨f, g, ?_, ?_, isUnitIn_div_of_span_eq eq hfm.2.1 (mul_ne_zero (pow_ne_zero _ hμ0) hgm.2.1)⟩
  · rw [← (pullback_pullbackIdeal_of_isCube L hc h0 hl' hd0 a).1, ef]
  · rw [← (pullback_pullbackIdeal_of_isCube L hc h0 hl' hd0 b).1, eg]

theorem onWall_of_dominates (L : AlgebraicLemmas vk) (hc : IsCubeInOneVariable A B i μ N) {M : ℕ} {a b : IdealSheaf vk A.K} {R₀ R' R'' : Subalgebra vk.integer B.K}
    (h0 : R₀ ∈ B.variety) (hl' : CommutativeAlgebra.IsLocalSubalgebra R') (hl'' : CommutativeAlgebra.IsLocalSubalgebra R'') (hd0 : Dominates R' R₀) (hd : Dominates R'' R')
    (ow : IsPrincipalWithUnitRatio i A.variety μ M a b R') : IsPrincipalWithUnitRatio i A.variety μ M a b R'' := by
  obtain ⟨f, g, ef, eg, hu⟩ := ow
  have tr : ∀ J : IdealSheaf vk A.K, pullbackIdeal i A.variety J R'' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R'' (pullbackIdeal i A.variety J R') := fun J => by
    rw [← (pullback_pullbackIdeal_of_isCube L hc h0 hl'' (dominates_trans hd hd0) J).1, ← (pullback_pullbackIdeal_of_isCube L hc h0 hl' hd0 J).1]
    exact pullback_eq_span_pullback_of_dominates L B.F.var h0 hl' hl'' hd0 hd _
  refine ⟨f, g, ?_, ?_, hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · rw [tr, ef, span_span_of_le hd.1]
  · rw [tr, eg, span_span_of_le hd.1]
end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsSimultaneousSlices
