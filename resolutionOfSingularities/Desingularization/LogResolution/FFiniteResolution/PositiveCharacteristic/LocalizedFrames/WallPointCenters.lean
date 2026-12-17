import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.WallPrincipalIdeals
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

abbrev wallProductIdeal (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf k A.K) : IdealSheaf k B.K :=
  mulIdeal (pullbackIdeal i A.space a) (mulIdeal (pullbackIdeal i A.space b) (wallIdeal i A.space μ M a b))

structure MemberModels (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf k A.K) (Ξ X₁ X₂ X₃ : IdealSheaf k B.K)
    (d : ℕ) (r : IdealSheaf k A.K) : Prop where
  sa : A.IsStable a
  sb : A.IsStable b
  sΞ : B.IsStable Ξ
  s1 : B.IsStable X₁
  s2 : B.IsStable X₂
  s3 : B.IsStable X₃
  sr : A.IsStable r
  ref1 : IsLogRefinement B.F Ξ X₁
  step : ∀ u ∈ B.F.tube B.space, B.IsDominatedAt Ξ (wallProductIdeal A B i μ M a b) u → IsPrincipalAtCenter B.F X₁ (wallProductIdeal A B i μ M a b) u
  ref2 : IsLogRefinement B.F X₁ X₂
  up3 : ∀ R'' ∈ normalizedBlowup B.space X₃, ∃ R' ∈ normalizedBlowup B.space X₂, Dominates R'' R'
  tor : ∀ R' ∈ normalizedBlowup B.space X₂, IsOnWall i A.space μ M a b R' →
      integralClosureIdeal R' (pullback B.space X₃ R') = integralClosureIdeal R' (mulIdeal (powIdeal (pullback B.space X₂) d) (torificIdeal i μ M) R') ∧
      (IsLogRegular B.boundaryIdeal R' → ∀ R'' ∈ normalizedBlowup B.space X₃, Dominates R'' R' → IsLogRegular B.boundaryIdeal R'' ∧ IsLogRegular A.boundaryIdeal (R''.comap i))
  quot : ∀ R' ∈ normalizedBlowup B.space X₃, IsOnWall i A.space μ M a b R' → R'.comap i ∈ normalizedBlowup A.space r ∧
      IsPrincipalAt (pullback A.space a) (R'.comap i) ∧ IsPrincipalAt (pullback A.space b) (R'.comap i) ∧
      R' ∈ normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b))

structure WallPointCenters (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf k A.K) (Ξ X₁ X₂ X₃ : IdealSheaf k B.K)
    (r : IdealSheaf k A.K) (u : B.Point) (w : A.Point) (R₀ R₁ R' R'' : Subalgebra k B.K) : Prop where
  hu : u ∈ B.F.tube B.space
  hw : w ∈ A.F.tube A.space
  hr : IsRestriction i u w
  c0 : IsCenterOnBlowup B.F Ξ u R₀
  c1 : IsCenterOnBlowup B.F X₁ u R₁
  c2 : IsCenterOnBlowup B.F X₂ u R'
  c3 : IsCenterOnBlowup B.F X₃ u R''
  g0 : IsLogRegular B.boundaryIdeal R₀
  g1 : IsLogRegular B.boundaryIdeal R₁
  g2 : IsLogRegular B.boundaryIdeal R'
  g3 : IsLogRegular B.boundaryIdeal R''
  gq : IsLogRegular A.boundaryIdeal (R''.comap i)
  lb1 : IsLogBlowupPoint B.boundaryIdeal R₀ R₁
  lb2 : IsLogBlowupPoint B.boundaryIdeal R₁ R'
  d32 : Dominates R'' R'
  ow2 : IsOnWall i A.space μ M a b R'
  e1 : B.IsEquivalentAt Ξ X₁ u
  e2 : B.IsEquivalentAt X₁ X₂ u
  cr : IsCenterOnBlowup A.F r w (R''.comap i)
  pa : IsPrincipalAt (pullback A.space a) (R''.comap i)
  pb : IsPrincipalAt (pullback A.space b) (R''.comap i)
  nw : R'' ∈ normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b))
  pΞ : IsPrincipalAt (pullback B.space Ξ) R''

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b r : IdealSheaf k A.K} {Ξ X₁ X₂ X₃ : IdealSheaf k B.K} {d : ℕ}

theorem exists_wallPointCenters (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M)
    (m : MemberModels A B i μ M a b Ξ X₁ X₂ X₃ d r) {u : B.Point} {w : A.Point} (ws : IsWallSeen A B i μ M a b Ξ u w) :
    ∃ R₀ R₁ R' R'', WallPointCenters A B i μ M a b Ξ X₁ X₂ X₃ r u w R₀ R₁ R' R'' := by
  obtain ⟨⟨hu, hw, hr, hwall⟩, h1, h2⟩ := ws
  have qa := (isStable_pullbackIdeal Fm hc m.sa).1
  have qb := (isStable_pullbackIdeal Fm hc m.sb).1
  have qw := (isStable_wallIdeal C Fm hc M m.sa m.sb).1
  have qbw := (isStable_mulIdeal C (isStable_pullbackIdeal Fm hc m.sb) (isStable_wallIdeal C Fm hc M m.sa m.sb)).1
  obtain ⟨-, hJ⟩ := isDominatedAt_wallIdeal_of_isDominatedAt_pullbackIdeal C Fm hc hM m.sa m.sb m.sΞ hu h1 h2
  obtain ⟨R₁, hc1, hp1⟩ := m.step u hu hJ
  have hg0 : IsLogRegularAtCenter B.F Ξ u := (C.see.ops B Ξ _ _ m.sΞ.1 qa qa u hu).2.2.2.2.1 h1
  obtain ⟨R₀, hc0, hgood0⟩ := hg0
  obtain ⟨hd10, hlb10⟩ := m.ref1 u hu R₀ R₁ hc0 hc1
  obtain ⟨hg1, he1, -⟩ := C.lb.good B.pp m.sΞ.1 m.s1.1 hu hc0 hc1 hgood0 (hlb10 hgood0)
  obtain ⟨R', hc2, hu2⟩ := C.cn.ex m.s2.1 hu
  obtain ⟨hd21, hlb21⟩ := m.ref2 u hu R₁ R' hc1 hc2
  obtain ⟨hg2, he2, -⟩ := C.lb.good B.pp m.s1.1 m.s2.1 hu hc1 hc2 hg1 (hlb21 hg1)
  have pr1 := (C.cn.pr_mul m.s1.1 qa qbw hc1.1).1 hp1
  have pr2 := (C.cn.pr_mul m.s1.1 qb qw hc1.1).1 pr1.2
  have up : ∀ {J' : IdealSheaf k B.K}, IsPrincipalAt (pullback B.space J') R₁ → IsPrincipalAt (pullback B.space J') R' :=
    fun h => C.cn.pr_up m.s1.1 m.s2.1 hc1.1 hc2.1 hd21 h
  have ow2 := isOnWall_of_isPrincipalAt L C Fm hc m.sa m.sb m.s2 hu hr hwall hc2 (up pr1.1) (up pr2.1) (up pr2.2)
  obtain ⟨R'', hc3, -⟩ := C.cn.ex m.s3.1 hu
  obtain ⟨R'₀, h'0, hd'⟩ := m.up3 R'' hc3.1
  obtain rfl : R'₀ = R' := hu2 R'₀ ⟨h'0, hasCenter_of_dominates hc3.2 hd'⟩
  obtain ⟨-, htor⟩ := m.tor R'₀ hc2.1 ow2
  obtain ⟨hg3, hgq⟩ := htor hg2 R'' hc3.1 hd'
  obtain ⟨Rb, hb0, hdb⟩ := exists_dominates_of_mem_normalizedBlowup hc2.1
  have ow3 := isOnWall_of_dominates L hc hb0 (L.valuation_point.cen_loc hc2.2) (L.valuation_point.cen_loc hc3.2) hdb hd' ow2
  obtain ⟨hq1, hq2, hq3, hq4⟩ := m.quot R'' hc3.1 ow3
  have pΞ0 : IsPrincipalAt (pullback B.space Ξ) R₀ := (L.normalizedBlowup.var B.F.var m.sΞ.1.1).2.2.1 R₀ hc0.1
  have pΞ : IsPrincipalAt (pullback B.space Ξ) R'' :=
    C.cn.pr_up m.s2.1 m.s3.1 hc2.1 hc3.1 hd'
      (C.cn.pr_up m.s1.1 m.s2.1 hc1.1 hc2.1 hd21 (C.cn.pr_up m.sΞ.1 m.s1.1 hc0.1 hc1.1 hd10 pΞ0))
  exact ⟨R₀, R₁, R'₀, R'', hu, hw, hr, hc0, hc1, hc2, hc3, hgood0, hg1, hg2, hg3, hgq, hlb10 hgood0, hlb21 hg1,
    hd', ow2, he1, he2, ⟨hq1, hasCenter_comap i hc3.2 hr⟩, hq2, hq3, hq4, pΞ⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices
