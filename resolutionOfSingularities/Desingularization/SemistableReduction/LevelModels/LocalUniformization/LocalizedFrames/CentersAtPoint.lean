import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PrincipalIdealsOnWall
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PointwisePrincipalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

abbrev wallProductIdeal (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf vk A.K) : IdealSheaf vk B.K :=
  idealMul (pullbackIdeal i A.variety a) (idealMul (pullbackIdeal i A.variety b) (levelIdeal i A.variety μ M a b))

structure SliceModels (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf vk A.K) (Ξ X₁ X₂ X₃ : IdealSheaf vk B.K)
    (d : ℕ) (r : IdealSheaf vk A.K) : Prop where
  sa : A.IsStableIdeal a
  sb : A.IsStableIdeal b
  sΞ : B.IsStableIdeal Ξ
  s1 : B.IsStableIdeal X₁
  s2 : B.IsStableIdeal X₂
  s3 : B.IsStableIdeal X₃
  sr : A.IsStableIdeal r
  ref1 : IsLogRefinement B.F Ξ X₁
  step : ∀ u ∈ B.F.tube B.variety, B.BoundsIdealAt Ξ (wallProductIdeal A B i μ M a b) u → IsPrincipalAtCenter B.F X₁ (wallProductIdeal A B i μ M a b) u
  ref2 : IsLogRefinement B.F X₁ X₂
  up3 : ∀ R'' ∈ normalizedBlowup B.variety X₃, ∃ R' ∈ normalizedBlowup B.variety X₂, Dominates R'' R'
  tor : ∀ R' ∈ normalizedBlowup B.variety X₂, IsPrincipalWithUnitRatio i A.variety μ M a b R' →
      integralClosureIdeal R' (pullback B.variety X₃ R') = integralClosureIdeal R' (idealMul (idealPow (pullback B.variety X₂) d) (torificIdeal i μ M) R') ∧
      (HasLogCoordinates B.boundaryIdeal R' → ∀ R'' ∈ normalizedBlowup B.variety X₃, Dominates R'' R' → HasLogCoordinates B.boundaryIdeal R'' ∧ HasLogCoordinates A.boundaryIdeal (R''.comap (i.restrictScalars vk.integer)))
  quot : ∀ R' ∈ normalizedBlowup B.variety X₃, IsPrincipalWithUnitRatio i A.variety μ M a b R' → R'.comap (i.restrictScalars vk.integer) ∈ normalizedBlowup A.variety r ∧
      IsPrincipalAt (pullback A.variety a) (R'.comap (i.restrictScalars vk.integer)) ∧ IsPrincipalAt (pullback A.variety b) (R'.comap (i.restrictScalars vk.integer)) ∧
      R' ∈ normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety r) (levelIdeal i A.variety μ M a b))

structure CentersAtPoint (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf vk A.K) (Ξ X₁ X₂ X₃ : IdealSheaf vk B.K)
    (r : IdealSheaf vk A.K) (u : B.Point) (w : A.Point) (R₀ R₁ R' R'' : Subalgebra vk.integer B.K) : Prop where
  hu : u ∈ B.F.tube B.variety
  hw : w ∈ A.F.tube A.variety
  hr : IsRestriction i u w
  c0 : IsCenterOnModel B.F Ξ u R₀
  c1 : IsCenterOnModel B.F X₁ u R₁
  c2 : IsCenterOnModel B.F X₂ u R'
  c3 : IsCenterOnModel B.F X₃ u R''
  g0 : HasLogCoordinates B.boundaryIdeal R₀
  g1 : HasLogCoordinates B.boundaryIdeal R₁
  g2 : HasLogCoordinates B.boundaryIdeal R'
  g3 : HasLogCoordinates B.boundaryIdeal R''
  gq : HasLogCoordinates A.boundaryIdeal (R''.comap (i.restrictScalars vk.integer))
  lb1 : IsPointOfLogBlowup B.boundaryIdeal R₀ R₁
  lb2 : IsPointOfLogBlowup B.boundaryIdeal R₁ R'
  d32 : Dominates R'' R'
  ow2 : IsPrincipalWithUnitRatio i A.variety μ M a b R'
  e1 : B.EquivalentAt Ξ X₁ u
  e2 : B.EquivalentAt X₁ X₂ u
  cr : IsCenterOnModel A.F r w (R''.comap (i.restrictScalars vk.integer))
  pa : IsPrincipalAt (pullback A.variety a) (R''.comap (i.restrictScalars vk.integer))
  pb : IsPrincipalAt (pullback A.variety b) (R''.comap (i.restrictScalars vk.integer))
  nw : R'' ∈ normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety r) (levelIdeal i A.variety μ M a b))
  pΞ : IsPrincipalAt (pullback B.variety Ξ) R''

section
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b r : IdealSheaf vk A.K} {Ξ X₁ X₂ X₃ : IdealSheaf vk B.K} {d : ℕ}

theorem exists_models_of_wallSeen (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i μ N) (hM : 0 < M)
    (m : SliceModels A B i μ M a b Ξ X₁ X₂ X₃ d r) {u : B.Point} {w : A.Point} (ws : WallDetectedByIdeal A B i μ M a b Ξ u w) :
    ∃ R₀ R₁ R' R'', CentersAtPoint A B i μ M a b Ξ X₁ X₂ X₃ r u w R₀ R₁ R' R'' := by
  obtain ⟨⟨hu, hw, hr, hwall⟩, h1, h2⟩ := ws
  have qa := (isStableIdeal_pullbackIdeal Fm hc m.sa).1
  have qb := (isStableIdeal_pullbackIdeal Fm hc m.sb).1
  have qw := (isStableIdeal_wallIdeal C Fm hc M m.sa m.sb).1
  have qbw := (isStableIdeal_mul C (isStableIdeal_pullbackIdeal Fm hc m.sb) (isStableIdeal_wallIdeal C Fm hc M m.sa m.sb)).1
  obtain ⟨-, hJ⟩ := boundsIdealAt_wallIdeal C Fm hc hM m.sa m.sb m.sΞ hu h1 h2
  obtain ⟨R₁, hc1, hp1⟩ := m.step u hu hJ
  have hg0 : HasLogCoordinatesAtCenter B.F Ξ u := (C.see.ops B Ξ _ _ m.sΞ.1 qa qa u hu).2.2.2.2.1 h1
  obtain ⟨R₀, hc0, hgood0⟩ := hg0
  obtain ⟨hd10, hlb10⟩ := m.ref1 u hu R₀ R₁ hc0 hc1
  obtain ⟨hg1, he1, -⟩ := C.lb.good B.pp m.sΞ.1 m.s1.1 hu hc0 hc1 hgood0 (hlb10 hgood0)
  obtain ⟨R', hc2, hu2⟩ := C.cn.ex m.s2.1 hu
  obtain ⟨hd21, hlb21⟩ := m.ref2 u hu R₁ R' hc1 hc2
  obtain ⟨hg2, he2, -⟩ := C.lb.good B.pp m.s1.1 m.s2.1 hu hc1 hc2 hg1 (hlb21 hg1)
  have pr1 := (C.cn.pr_mul m.s1.1 qa qbw hc1.1).1 hp1
  have pr2 := (C.cn.pr_mul m.s1.1 qb qw hc1.1).1 pr1.2
  have up : ∀ {J' : IdealSheaf vk B.K}, IsPrincipalAt (pullback B.variety J') R₁ → IsPrincipalAt (pullback B.variety J') R' :=
    fun h => C.cn.pr_up m.s1.1 m.s2.1 hc1.1 hc2.1 hd21 h
  have ow2 := onWall_of_isPrincipalAt L C Fm hc m.sa m.sb m.s2 hu hr hwall hc2 (up pr1.1) (up pr2.1) (up pr2.2)
  obtain ⟨R'', hc3, -⟩ := C.cn.ex m.s3.1 hu
  obtain ⟨R'₀, h'0, hd'⟩ := m.up3 R'' hc3.1
  obtain rfl : R'₀ = R' := hu2 R'₀ ⟨h'0, hasCenter_of_dominates hc3.2 hd'⟩
  obtain ⟨-, htor⟩ := m.tor R'₀ hc2.1 ow2
  obtain ⟨hg3, hgq⟩ := htor hg2 R'' hc3.1 hd'
  obtain ⟨Rb, hb0, hdb⟩ := exists_dominates_of_mem_normalizedBlowup hc2.1
  have ow3 := onWall_of_dominates L hc hb0 (L.valuation_point.cen_loc hc2.2) (L.valuation_point.cen_loc hc3.2) hdb hd' ow2
  obtain ⟨hq1, hq2, hq3, hq4⟩ := m.quot R'' hc3.1 ow3
  have pΞ0 : IsPrincipalAt (pullback B.variety Ξ) R₀ := (L.normalizedBlowup_properties.var B.F.var m.sΞ.1.1).2.2.1 R₀ hc0.1
  have pΞ : IsPrincipalAt (pullback B.variety Ξ) R'' :=
    C.cn.pr_up m.s2.1 m.s3.1 hc2.1 hc3.1 hd'
      (C.cn.pr_up m.s1.1 m.s2.1 hc1.1 hc2.1 hd21 (C.cn.pr_up m.sΞ.1 m.s1.1 hc0.1 hc1.1 hd10 pΞ0))
  exact ⟨R₀, R₁, R'₀, R'', hu, hw, hr, hc0, hc1, hc2, hc3, hgood0, hg1, hg2, hg3, hgq, hlb10 hgood0, hlb21 hg1,
    hd', ow2, he1, he2, ⟨hq1, hasCenter_comap i hc3.2 hr⟩, hq2, hq3, hq4, pΞ⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsSimultaneousSlices
