import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.OneVariableCubeDomination
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K}
  {H a b c : IdealSheaf vk A.K} {M e : ℕ} {C : EquivariantVarietyWithBoundary vk B.K B.j} {c₀ c₁ : PresentationChain C C.X}

theorem isStableIdeal_pullbackIdeal (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i T N) {J : IdealSheaf vk A.K} (h : A.IsStableIdeal J) : B.IsStableIdeal (pullbackIdeal i A.variety J) :=
  (Fm.cube_properties A B i Unit (fun _ => T) (fun _ => N) hc).2.2.2.1 J h

theorem isStableIdeal_principalIdeal (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i T N) : B.IsStableIdeal (principalIdeal T) :=
  ((Fm.cube_properties A B i Unit (fun _ => T) (fun _ => N) hc).2.2.2.2.2.1 ()).1

theorem isStableIdeal_wallIdeal (Fm : CubeFamilyProperties vk) (Cc : LogTaylorCalculus vk) (hc : IsCubeInOneVariable A B i T N) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) :
    B.IsStableIdeal (levelIdeal i A.variety T M a b) := by
  unfold levelIdeal
  rw [principalIdeal_pow]
  have hT := isStableIdeal_principalIdeal Fm hc
  have st := (Cc.see.st B).2.2
  exact (st _ _ (st _ _ ((st _ _ hT hT).2.2 M) (isStableIdeal_pullbackIdeal Fm hc hb)).1 (isStableIdeal_pullbackIdeal Fm hc ha)).2.1

theorem isStableIdeal_idealMul_idealMul (Cc : LogTaylorCalculus vk) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (hc : A.IsStableIdeal c) : A.IsStableIdeal (idealMul a (idealMul b c)) :=
  ((Cc.see.st A).2.2 _ _ ha ((Cc.see.st A).2.2 _ _ hb hc).1).1

theorem isCenterOnModel_wallBlowupIdeal_iff (h4 : WallBlowupTubeDescription vk) (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁) {u : B.Point}
    (hu : u ∈ C.tube C.X) (z : Subalgebra vk.integer B.K) :
    (z ∈ C.X ∧ u.HasCenter z ↔ IsCenterOnModel B.F (wallBlowupIdeal A B i T s a b c M) u z) ∧
    (z ∈ C.X ∧ u.HasCenter z ↔ IsCenterOnModel C (fun R => (R : Set B.K)) u z) :=
  (h4 A B i T N s V H a b c M e C c₀ c₁ hR).2.2.2.2.2.2 u hu z

theorem exists_center_principal_pullbackIdeal (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (Cc : LogTaylorCalculus vk) (h4 : WallBlowupTubeDescription vk)
    (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁) {u : B.Point} (hu : u ∈ C.tube C.X) :
    ∃ z, z ∈ C.X ∧ u.HasCenter z ∧ IsCenterOnModel B.F (wallBlowupIdeal A B i T s a b c M) u z ∧
      IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety s)) z ∧ IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety a)) z ∧
      IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety b)) z ∧ IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety (idealMul a (idealMul b c)))) z := by
  obtain ⟨z, hz, hcz⟩ := hu.2.2
  have hcn := (isCenterOnModel_wallBlowupIdeal_iff h4 hR hu z).1.1 ⟨hz, hcz⟩
  have hq : B.F.IsAdmissibleIdeal B.variety (wallBlowupIdeal A B i T s a b c M) := hR.set.loc.st.1
  have hpr : IsPrincipalAt (pullback B.variety (wallBlowupIdeal A B i T s a b c M)) z :=
    (Cc.cn.dom hq hq (tube_subset_frame_tube Fm hR hu) hcn hcn).1 ⟨le_rfl, subset_rfl⟩
  have hs := hR.rad.st
  have hst := (Cc.see.st B).2.2
  have qs := isStableIdeal_pullbackIdeal Fm hR.set.cube hs.1
  have qabc := isStableIdeal_pullbackIdeal Fm hR.set.cube (isStableIdeal_idealMul_idealMul Cc hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2)
  have qw := isStableIdeal_wallIdeal (M := M) Fm Cc hR.set.cube hs.2.2.1 hs.2.2.2.1
  have qY := (hst _ _ qabc qw).1
  obtain ⟨ps, pY⟩ := (Cc.cn.pr_mul hq qs.1 qY.1 hcn.1).1 hpr
  obtain ⟨pabc, -⟩ := (Cc.cn.pr_mul hq qabc.1 qw.1 hcn.1).1 pY
  have hzX := hz
  rw [hR.X_eq] at hzX
  obtain ⟨f, g, hf, hg, -⟩ := hzX.2.2
  have hl := isLocalSubalgebra_of_mem_variety L.base L.var C.var hz
  have hd := exists_dominates_of_mem_normalizedBlowup hcn.1
  refine ⟨z, hz, hcz, hcn, ps, ?_, ?_, pabc⟩
  · unfold IsPrincipalAt
    rw [pullback_pullbackIdeal_eq_of_isCubeInOneVariable L hR.set.cube hl hd]
    exact ⟨f, hf⟩
  · unfold IsPrincipalAt
    rw [pullback_pullbackIdeal_eq_of_isCubeInOneVariable L hR.set.cube hl hd]
    exact ⟨g, hg⟩

theorem dominates_of_isCenterOnModel (L : AlgebraicLemmas vk) {σ : IdealSheaf vk B.K} {u : B.Point} {S z : Subalgebra vk.integer B.K} (h : IsCenterOnModel C σ u S) (hz : z ∈ C.X)
    (hcz : u.HasCenter z) : Dominates S z := by
  obtain ⟨z', hz', d⟩ := exists_dominates_of_mem_normalizedBlowup h.1
  have := L.valuation_point.cen_uniq C.var hz' hz (hasCenter_of_dominates h.2 d) hcz
  subst this
  exact d

theorem see_of_principal_pullback (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (Cc : LogTaylorCalculus vk) (h4 : WallBlowupTubeDescription vk)
    (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁) {σ σ' : IdealSheaf vk B.K} (hσ' : B.IsStableIdeal σ') {u : B.Point}
    (hu : u ∈ C.tube C.X) (hc : ∀ R, IsCenterOnModel C σ u R ↔ IsCenterOnModel B.F σ' u R) (hg : HasLogCoordinatesAtCenter B.F σ' u) {z : Subalgebra vk.integer B.K}
    (hz : z ∈ C.X) (hcz : u.HasCenter z) {J : IdealSheaf vk B.K} (hJ : B.IsStableIdeal J) (hp : IsPrincipalAt (pullback B.variety J) z) :
    B.BoundsIdealAt σ' J u := by
  obtain ⟨S, hS, hgood⟩ := hg
  have hcn := (isCenterOnModel_wallBlowupIdeal_iff h4 hR hu z).1.1 ⟨hz, hcz⟩
  have hq : B.F.IsAdmissibleIdeal B.variety (wallBlowupIdeal A B i T s a b c M) := hR.set.loc.st.1
  have d := dominates_of_isCenterOnModel L ((hc S).2 hS) hz hcz
  have pS := Cc.cn.pr_up hq hσ'.1 hcn.1 hS.1 d hp
  exact Cc.cn.pr_see B.pp hσ'.1 hJ.1 (tube_subset_frame_tube Fm hR hu) ⟨S, hS, hgood⟩ ⟨S, hS, pS⟩

theorem eqv_of_isCenterOnModel_iff (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (Cc : LogTaylorCalculus vk) (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁)
    {σ σ' : IdealSheaf vk B.K} (hσ : c₀.IsStableIdeal C.X σ) (hσ' : B.IsStableIdeal σ') {u : B.Point} (hu : u ∈ C.tube C.X)
    (hc : ∀ R, IsCenterOnModel C σ u R ↔ IsCenterOnModel B.F σ' u R) {σ₂ : IdealSheaf vk B.K} (h₂ : c₀.IsStableIdeal C.X σ₂) (hpe : PointwiseEquivalent C σ σ₂ u)
    {σ₂' : IdealSheaf vk B.K} (h₂' : B.IsStableIdeal σ₂') (hc₂ : ∀ R, IsCenterOnModel C σ₂ u R ↔ IsCenterOnModel B.F σ₂' u R) : B.EquivalentAt σ' σ₂' u := by
  let A' : LocalizedFrame vk := ofFrameOfChain C c₀ hR.pp
  obtain ⟨s₀', s', hs₀', hL₀, hl⟩ := Cc.see.characterDegree A' 1 σ ![σ₂] hσ (fun l => by fin_cases l; exact h₂)
  obtain ⟨-, hL1, hcomm⟩ := hl 0
  obtain ⟨R, hR1, hR0⟩ := hcomm u hu ⟨hpe.2, hpe.1⟩
  obtain ⟨ρ', hρ', hcρ⟩ := exists_isStableIdeal_isCenterOnModel_iff Fm hR hs₀'
  obtain ⟨S, hSn, hSc, cS, -⟩ := hpe.1
  obtain ⟨S₂, hS₂n, hS₂c, cS₂, -⟩ := hpe.2
  have tB := tube_subset_frame_tube Fm hR hu
  have cnS : IsCenterOnModel C σ u S := ⟨hSn, hSc⟩
  have cnS₂ : IsCenterOnModel C σ₂ u S₂ := ⟨hS₂n, hS₂c⟩
  have pe := pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR cnS
  have pe₂ := pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR cnS₂
  have lb1 := (isPointOfLogBlowup_congr pe).1 ((hL₀ u hu S R cnS hR0).2 ⟨cS⟩)
  have lb2 := (isPointOfLogBlowup_congr pe₂).1 ((hL1 u hu S₂ R cnS₂ hR1).2 ⟨cS₂⟩)
  have P1 := (Cc.lb.good B.pp hσ'.1 hρ'.1 tB ((hc S).1 cnS) ((hcρ u hu R).1 hR0)
    ((hasLogCoordinates_congr pe).1 ⟨cS⟩) lb1).2.1
  have P2 := (Cc.lb.good B.pp h₂'.1 hρ'.1 tB ((hc₂ S₂).1 cnS₂) ((hcρ u hu R).1 hR0)
    ((hasLogCoordinates_congr pe₂).1 ⟨cS₂⟩) lb2).2.1
  exact ⟨Cc.see.trans B σ' ρ' σ₂' hσ' hρ' h₂' u tB P1.1 P2.2,
    Cc.see.trans B σ₂' ρ' σ' h₂' hρ' hσ' u tB P2.1 P1.2⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
