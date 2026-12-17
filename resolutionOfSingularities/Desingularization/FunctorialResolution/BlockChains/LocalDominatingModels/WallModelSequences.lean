import Desingularization.SemistableReduction.LocalDominatingModels.WallModelSequences
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.TorificIdeals
namespace Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isNormal_isLocalSubalgebra_of_mem_normalizedBlowup (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {F : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {J : Desingularization.LogRegularModels.IdealSheaf k F.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal F.space J) {R : Subalgebra k F.K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.space J) :
    BirationalAlgebra.IsNormal R ∧ BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A', hA, hs, -⟩ := L.var.pt (L.normalizedBlowupChartDescription.var F.F.var hJ).1 hR
  obtain ⟨h1, h2, -⟩ := L.base.pt ⟨A', hA, hs⟩
  exact ⟨h2, h1⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isPrincipalAt_pullback_iff_torificIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {a b r : Desingularization.LogRegularModels.IdealSheaf k A.K} {Ξ X₁ X₂ X₃ : Desingularization.LogRegularModels.IdealSheaf k B.K} {d : ℕ}
    (m : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.IsWallModelSequence A B i μ M a b Ξ X₁ X₂ X₃ d r) {u : B.Point} {w : A.Point} {R₀ R₁ R' R'' : Subalgebra k B.K}
    (t : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.WallCenterData A B i μ M a b Ξ X₁ X₂ X₃ r u w R₀ R₁ R' R'') {S : Subalgebra k B.K} (hN : BirationalAlgebra.IsNormal S)
    (hL : BirationalAlgebra.IsLocalSubalgebra S) (hd : Desingularization.LogRegularModels.Dominates S R') :
    IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space X₃) S ↔ ∃ n, Desingularization.LogRegularModels.spanIn S (torificIdeal i μ M R') = Desingularization.LogRegularModels.spanIn S {n} := by
  obtain ⟨hicl, -⟩ := m.tor R' t.c2.1 t.ow2
  have pX2 : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space X₂) R' := (L.normalizedBlowupChartDescription.var B.F.var m.s2.1.1).2.2.1 R' t.c2.1
  obtain ⟨g, hgm, eg, -⟩ := C.cn.pr_mono m.s2.1 m.s2.1 t.c2.1 pX2
  obtain ⟨Rb, hb0, hdb⟩ := exists_dominates_of_mem_normalizedBlowup t.c2.1
  have eS : Desingularization.LogRegularModels.pullback B.space X₃ S = Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback B.space X₃ R') :=
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.pullback_eq_spanIn_of_dominates L B.F.var hb0 (L.valuation_point.cen_loc t.c2.2) hL hdb hd X₃
  have hPQ : Desingularization.LogRegularModels.integralClosureIdeal S (Desingularization.LogRegularModels.pullback B.space X₃ R') = Desingularization.LogRegularModels.integralClosureIdeal S ((span S {g ^ d} * span S (torificIdeal i μ M R') : Submodule S B.K) : Set B.K) := by
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.integralClosureIdeal_eq_of_le L hd.1 hicl, ← _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.integralClosureIdeal_spanIn L (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback B.space X₂) d) (torificIdeal i μ M) R')]
    unfold Desingularization.LogRegularModels.spanIn
    rw [span_mulIdeal hd.1, powIdeal_eq_spanIn_pow eg d]
    unfold Desingularization.LogRegularModels.spanIn; rw [span_coe_span_of_le hd.1]
  have e := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.exists_spanIn_eq_singleton_iff_of_pow_mul L hN hL hgm.2.1 d hPQ
  unfold IsPrincipalAt; rw [eS]; exact e

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.boundsMutually_of_isWallModelSequence (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) (hM : 0 < M)
    {a₀ b₀ r₀ a b r : Desingularization.LogRegularModels.IdealSheaf k A.K} {Ξ₀ Y₁ Y₂ Y₃ Ξ X₁ X₂ X₃ : Desingularization.LogRegularModels.IdealSheaf k B.K} {d₀ d : ℕ}
    (m0 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.IsWallModelSequence A B i μ M a₀ b₀ Ξ₀ Y₁ Y₂ Y₃ d₀ r₀) (ml : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.IsWallModelSequence A B i μ M a b Ξ X₁ X₂ X₃ d r)
    (hMaxContactCover : ∀ u ∈ B.F.tube B.space, B.BoundsMutually X₁ Y₁ u → ∃ R, IsCenterOnNormalizedBlowup B.F X₂ u R ∧ IsCenterOnNormalizedBlowup B.F Y₂ u R) {u : B.Point} {w : A.Point}
    (ws0 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWallDominatingIdeals A B i μ M a₀ b₀ Ξ₀ u w) (wsl : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWallDominatingIdeals A B i μ M a b Ξ u w) (he : B.BoundsMutually Ξ Ξ₀ u) :
    A.BoundsMutually r r₀ w := by
  obtain ⟨R₀0, R₁0, R'0, R''0, t0⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.exists_wallCenterData L C Fm hc hM m0 ws0
  obtain ⟨R₀l, R₁l, R'l, R''l, tl⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.exists_wallCenterData L C Fm hc hM ml wsl
  have hu := tl.hu
  have e1 : B.BoundsMutually X₁ Y₁ u :=
    ⟨C.see.trans B _ _ _ ml.s1 ml.sΞ m0.s1 u hu tl.e1.2 (C.see.trans B _ _ _ ml.sΞ m0.sΞ m0.s1 u hu he.1 t0.e1.1),
     C.see.trans B _ _ _ m0.s1 m0.sΞ ml.s1 u hu t0.e1.2 (C.see.trans B _ _ _ m0.sΞ ml.sΞ ml.s1 u hu he.2 tl.e1.1)⟩
  obtain ⟨R, hRl, hR0⟩ := hMaxContactCover u hu e1
  obtain rfl : R = R'l := (C.cn.ex ml.s2.1 hu).unique hRl tl.c2
  obtain rfl : R = R'0 := (C.cn.ex m0.s2.1 hu).unique hR0 t0.c2
  obtain ⟨nl, ll⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isNormal_isLocalSubalgebra_of_mem_normalizedBlowup L ml.s3.1.1 tl.c3.1
  obtain ⟨n0, l0⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isNormal_isLocalSubalgebra_of_mem_normalizedBlowup L m0.s3.1.1 t0.c3.1
  have pl : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space X₃) R''l := (L.normalizedBlowupChartDescription.var B.F.var ml.s3.1.1).2.2.1 _ tl.c3.1
  have p0 : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space Y₃) R''0 := (L.normalizedBlowupChartDescription.var B.F.var m0.s3.1.1).2.2.1 _ t0.c3.1
  have q0l : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space Y₃) R''l :=
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isPrincipalAt_pullback_iff_torificIdeal L C m0 t0 nl ll tl.d32).2 ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isPrincipalAt_pullback_iff_torificIdeal L C ml tl nl ll tl.d32).1 pl)
  have ql0 : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space X₃) R''0 :=
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isPrincipalAt_pullback_iff_torificIdeal L C ml tl n0 l0 t0.d32).2 ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isPrincipalAt_pullback_iff_torificIdeal L C m0 t0 n0 l0 t0.d32).1 p0)
  have d1 := (C.cn.dom m0.s3.1 ml.s3.1 hu t0.c3 tl.c3).2 q0l
  have d2 := (C.cn.dom ml.s3.1 m0.s3.1 hu tl.c3 t0.c3).2 ql0
  obtain rfl : R''l = R''0 := dominates_antisymm d1 d2
  have pr0 : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space r₀) (R''l.comap i) := (L.normalizedBlowupChartDescription.var A.F.var m0.sr.1.1).2.2.1 _ t0.cr.1
  have prl : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space r) (R''l.comap i) := (L.normalizedBlowupChartDescription.var A.F.var ml.sr.1.1).2.2.1 _ tl.cr.1
  exact ⟨C.cn.pr_see A.pp ml.sr.1 m0.sr.1 tl.hw ⟨_, tl.cr, tl.gq⟩ ⟨_, tl.cr, pr0⟩,
    C.cn.pr_see A.pp m0.sr.1 ml.sr.1 tl.hw ⟨_, t0.cr, t0.gq⟩ ⟨_, t0.cr, prl⟩⟩
end Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
