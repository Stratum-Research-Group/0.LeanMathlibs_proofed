import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.TorificIdealMonomials
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ}

theorem isNormal_and_isLocal_of_mem_normalizedBlowup (L : CommutativeAlgebraHypotheses k) {F : LocalizedFrame k} {J : IdealSheaf k F.K} (hJ : IsCoherentIdeal F.space J) {R : Subalgebra k F.K} (hR : R ∈ normalizedBlowup F.space J) :
    BirationalSubalgebras.IsNormal R ∧ BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A', hA, hs, -⟩ := L.var.pt (L.normalizedBlowup.var F.F.var hJ).1 hR
  obtain ⟨h1, h2, -⟩ := L.base.pt ⟨A', hA, hs⟩
  exact ⟨h2, h1⟩

theorem isPrincipalAt_pullback_iff_torificIdeal (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) {a b r : IdealSheaf k A.K} {Ξ X₁ X₂ X₃ : IdealSheaf k B.K} {d : ℕ}
    (m : MemberModels A B i μ M a b Ξ X₁ X₂ X₃ d r) {u : B.Point} {w : A.Point} {R₀ R₁ R' R'' : Subalgebra k B.K}
    (t : WallPointCenters A B i μ M a b Ξ X₁ X₂ X₃ r u w R₀ R₁ R' R'') {S : Subalgebra k B.K} (hN : BirationalSubalgebras.IsNormal S)
    (hL : BirationalSubalgebras.IsLocalSubalgebra S) (hd : Dominates S R') :
    IsPrincipalAt (pullback B.space X₃) S ↔ ∃ n, spanIn S (torificIdeal i μ M R') = spanIn S {n} := by
  obtain ⟨hicl, -⟩ := m.tor R' t.c2.1 t.ow2
  have pX2 : IsPrincipalAt (pullback B.space X₂) R' := (L.normalizedBlowup.var B.F.var m.s2.1.1).2.2.1 R' t.c2.1
  obtain ⟨g, hgm, eg, -⟩ := C.cn.pr_mono m.s2.1 m.s2.1 t.c2.1 pX2
  obtain ⟨Rb, hb0, hdb⟩ := exists_dominates_of_mem_normalizedBlowup t.c2.1
  have eS : pullback B.space X₃ S = spanIn S (pullback B.space X₃ R') :=
    pullback_eq_spanIn_pullback_of_dominates L B.F.var hb0 (L.valuation_point.cen_loc t.c2.2) hL hdb hd X₃
  have hPQ : integralClosureIdeal S (pullback B.space X₃ R') = integralClosureIdeal S ((span S {g ^ d} * span S (torificIdeal i μ M R') : Submodule S B.K) : Set B.K) := by
    rw [integralClosureIdeal_eq_of_le L hd.1 hicl, ← integralClosureIdeal_spanIn L (mulIdeal (powIdeal (pullback B.space X₂) d) (torificIdeal i μ M) R')]
    unfold spanIn
    rw [span_mulIdeal hd.1, powIdeal_eq_spanIn_pow eg d]
    unfold spanIn; rw [span_span_of_le hd.1]
  have e := exists_spanIn_eq_singleton_iff_of_pow_mul L hN hL hgm.2.1 d hPQ
  unfold IsPrincipalAt; rw [eS]; exact e

theorem isEquivalentAt_of_memberModels (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M)
    {a₀ b₀ r₀ a b r : IdealSheaf k A.K} {Ξ₀ Y₁ Y₂ Y₃ Ξ X₁ X₂ X₃ : IdealSheaf k B.K} {d₀ d : ℕ}
    (m0 : MemberModels A B i μ M a₀ b₀ Ξ₀ Y₁ Y₂ Y₃ d₀ r₀) (ml : MemberModels A B i μ M a b Ξ X₁ X₂ X₃ d r)
    (hMaxContactCover : ∀ u ∈ B.F.tube B.space, B.IsEquivalentAt X₁ Y₁ u → ∃ R, IsCenterOnBlowup B.F X₂ u R ∧ IsCenterOnBlowup B.F Y₂ u R) {u : B.Point} {w : A.Point}
    (ws0 : IsWallSeen A B i μ M a₀ b₀ Ξ₀ u w) (wsl : IsWallSeen A B i μ M a b Ξ u w) (he : B.IsEquivalentAt Ξ Ξ₀ u) :
    A.IsEquivalentAt r r₀ w := by
  obtain ⟨R₀0, R₁0, R'0, R''0, t0⟩ := exists_wallPointCenters L C Fm hc hM m0 ws0
  obtain ⟨R₀l, R₁l, R'l, R''l, tl⟩ := exists_wallPointCenters L C Fm hc hM ml wsl
  have hu := tl.hu
  have e1 : B.IsEquivalentAt X₁ Y₁ u :=
    ⟨C.see.trans B _ _ _ ml.s1 ml.sΞ m0.s1 u hu tl.e1.2 (C.see.trans B _ _ _ ml.sΞ m0.sΞ m0.s1 u hu he.1 t0.e1.1),
     C.see.trans B _ _ _ m0.s1 m0.sΞ ml.s1 u hu t0.e1.2 (C.see.trans B _ _ _ m0.sΞ ml.sΞ ml.s1 u hu he.2 tl.e1.1)⟩
  obtain ⟨R, hRl, hR0⟩ := hMaxContactCover u hu e1
  obtain rfl : R = R'l := (C.cn.ex ml.s2.1 hu).unique hRl tl.c2
  obtain rfl : R = R'0 := (C.cn.ex m0.s2.1 hu).unique hR0 t0.c2
  obtain ⟨nl, ll⟩ := isNormal_and_isLocal_of_mem_normalizedBlowup L ml.s3.1.1 tl.c3.1
  obtain ⟨n0, l0⟩ := isNormal_and_isLocal_of_mem_normalizedBlowup L m0.s3.1.1 t0.c3.1
  have pl : IsPrincipalAt (pullback B.space X₃) R''l := (L.normalizedBlowup.var B.F.var ml.s3.1.1).2.2.1 _ tl.c3.1
  have p0 : IsPrincipalAt (pullback B.space Y₃) R''0 := (L.normalizedBlowup.var B.F.var m0.s3.1.1).2.2.1 _ t0.c3.1
  have q0l : IsPrincipalAt (pullback B.space Y₃) R''l :=
    (isPrincipalAt_pullback_iff_torificIdeal L C m0 t0 nl ll tl.d32).2 ((isPrincipalAt_pullback_iff_torificIdeal L C ml tl nl ll tl.d32).1 pl)
  have ql0 : IsPrincipalAt (pullback B.space X₃) R''0 :=
    (isPrincipalAt_pullback_iff_torificIdeal L C ml tl n0 l0 t0.d32).2 ((isPrincipalAt_pullback_iff_torificIdeal L C m0 t0 n0 l0 t0.d32).1 p0)
  have d1 := (C.cn.dom m0.s3.1 ml.s3.1 hu t0.c3 tl.c3).2 q0l
  have d2 := (C.cn.dom ml.s3.1 m0.s3.1 hu tl.c3 t0.c3).2 ql0
  obtain rfl : R''l = R''0 := dominates_antisymm d1 d2
  have pr0 : IsPrincipalAt (pullback A.space r₀) (R''l.comap i) := (L.normalizedBlowup.var A.F.var m0.sr.1.1).2.2.1 _ t0.cr.1
  have prl : IsPrincipalAt (pullback A.space r) (R''l.comap i) := (L.normalizedBlowup.var A.F.var ml.sr.1.1).2.2.1 _ tl.cr.1
  exact ⟨C.cn.pr_see A.pp ml.sr.1 m0.sr.1 tl.hw ⟨_, tl.cr, tl.gq⟩ ⟨_, tl.cr, pr0⟩,
    C.cn.pr_see A.pp m0.sr.1 ml.sr.1 tl.hw ⟨_, t0.cr, t0.gq⟩ ⟨_, t0.cr, prl⟩⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices
