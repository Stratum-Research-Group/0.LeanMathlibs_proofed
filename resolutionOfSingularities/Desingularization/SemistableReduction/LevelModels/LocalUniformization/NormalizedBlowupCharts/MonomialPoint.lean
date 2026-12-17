import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.MonomialRootRadius
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfMonomialPoint
universe u

namespace LocalConclusionOfMonomialPoint
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isOpenSubspace_self {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (hW : IsSeparatedVariety W) : IsOpenSubspace W W := by
  refine ⟨le_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  have hR' := hR
  rw [hWs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hs A hA, hRA, fun R' hR' => ?_⟩
  rw [hWs]; exact Set.mem_biUnion hA hR'

theorem isStableIdeal_isStrictlyStable_integralClosureIdeal (hL : CubeTowers.AlgebraicLemmas vk) (hFC : CubeTowers.FamilyLemmas vk) (A : LocalizedFrame vk) {I : IdealSheaf vk A.K} (hI : A.IsStableIdeal I) :
    A.IsStableIdeal (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I) ∧ IsStrictlyStable A.c A.variety (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I) ∧ normalizedBlowup A.variety (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I) = normalizedBlowup A.variety I := by
  have hInv : IsStable A.c A.variety I := ⟨hI.1.1, hI.1.2.1, hI.2⟩
  have hEqv : IsEquivariant A.c A.variety := (hFC.chainProperties.isEquivariant_and_isEquivariant_blowup A.c A.F.var A.F.inv hInv).1
  have hS := (hFC.stability.icl_rad A.c A.F.var A.F.inv hEqv hInv).1
  have hQ := (hL.model.qops (hL.model.self A.F).1 (isOpenSubspace_self A.F.var) hI.1 hI.1).2.2.2
  refine ⟨⟨hQ, fun m hm => ((hFC.stability.sinv A.c A.F.var A.F.inv).1 hS).1.2.2 m hm⟩, hS, ?_⟩
  exact hL.nbl2.icl A.F.var hQ.1 hI.1.1 (fun R _ => hL.icl.span.2.2.2)

theorem isLogRefinement_of_normalizedBlowup_eq {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {s s₁ s₂ : IdealSheaf vk K}
    (he : normalizedBlowup F.X s₁ = normalizedBlowup F.X s₂) (h : IsLogRefinement F s s₂) : IsLogRefinement F s s₁ :=
  fun w hw R S hR hS => h w hw R S hR ⟨he ▸ hS.1, hS.2⟩

theorem isPrincipalAtCenter_of_normalizedBlowup_eq {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {s₁ s₂ J : IdealSheaf vk K}
    {w : GlobalPrincipalization.SeminormPoint vk K} (he : normalizedBlowup F.X s₁ = normalizedBlowup F.X s₂) (h : IsPrincipalAtCenter F s₂ J w) : IsPrincipalAtCenter F s₁ J w := by
  obtain ⟨R, hR, hp⟩ := h
  exact ⟨R, ⟨he ▸ hR.1, hR.2⟩, hp⟩
end LocalConclusionOfMonomialPoint

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem localConclusionOfMonomialPoint (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hFC : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hG : GaussExtensionProperties vk)
    (hGC : GaussPointsOfCubes vk) (hCubeUniqueUpToRelabelling : CubeUniqueUpToRelabelling vk) (hCB : NormConstantOnBallIff vk) (hRF : RhoCharacterization vk) (hDE : BallFamilies.ExistsDiffIdealOfStrictlyStable vk) : LocalConclusionOfMonomialPoint vk := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hin ⟨r₀, hr₀, ζ₀, h₀, hSA₀⟩
  refine ⟨ι, inferInstance, fun _ => 1, r₀, fun a => ⟨one_pos, by simpa using (hin.rng r₀ hr₀ a).1,
    (hin.rng r₀ hr₀ a).2⟩, ?_⟩
  intro AU B iU u jc jU hsq
  obtain ⟨W₀, hW₀, hup⟩ := exists_isStableIdeal_isInvariantUnderUnitBalls hFL hG hGC hCubeUniqueUpToRelabelling hin hr₀ h₀ hSA₀ hsq
  have ht : B.IsStableIdeal (pullbackIdeal jc Ac.variety Ξ) := (hFL.cube_properties Ac B jc ι _ _ hsq.Bc).2.2.2.1 Ξ hin.stΞ
  have hJ : B.IsStableIdeal (pullbackIdeal (jc.comp ic) A₀.variety J₀) := (hFL.cube_properties A₀ B (jc.comp ic) (ι ⊕ ι) _ _ hsq.B0).2.2.2.1 J₀ hin.stJ
  obtain ⟨W₁', hW₁', hW₁'ref, hW₁'pr⟩ := hC.see.step B W₀ _ hW₀ ht
  obtain ⟨hW₁, hS₁, he₁⟩ := isStableIdeal_isStrictlyStable_integralClosureIdeal hL hFC B hW₁'
  have hW01 : IsLogRefinement B.F W₀ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal W₁') := isLogRefinement_of_normalizedBlowup_eq he₁ hW₁'ref
  obtain ⟨ν, hν⟩ := hC.bound B.K B.j B.F _ _ ht.1 hW₁.1
  have hDE' := fun n => hDE B (pullbackIdeal jc Ac.variety Ξ) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal W₁') n ht hW₁ hS₁
  choose D d hDSt hDd using hDE'
  have hlst := isStableIdeal_of_mem_principalizedIdeals hC B d ht hW₁ hJ hDSt ν
  obtain ⟨W, hW, hWref, hWpr⟩ := hC.see.step B (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal W₁') _ hW₁ (isStableIdeal_idealListProd hC B _ hlst)
  refine ⟨W, hW, fun r hr ζ hζ => ?_⟩
  obtain ⟨hζt, hSA0⟩ := hup r hr ζ hζ
  have hSA1 : IsInvariantUnderUnitBalls B (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal W₁') ζ := isInvariantUnderUnitBalls_of_isLogRefinement hC B hW₀.1 hW₁.1 hζt hW01 hSA0
  have hSA : IsInvariantUnderUnitBalls B W ζ := isInvariantUnderUnitBalls_of_isLogRefinement hC B hW₁.1 hW.1 hζt hWref hSA1
  have hpr := hWpr ζ hζt (hSA1.2 _ (isStableIdeal_idealListProd hC B _ hlst).1)
  refine ⟨hSA.1, ?_, fun hrQ => ?_⟩
  · obtain ⟨R, hRc, hRp⟩ := hpr
    exact ⟨R, hRc, isPrincipalAt_of_isPrincipalAt_idealListProd hC B hW.1 hRc.1 _ hlst hRp _ List.mem_cons_self⟩
  · exact ballRadiusIsMonomialRoot_of_isPrincipalAtCenter hL hC hCB hRF B ht hW₁ hW hJ hDSt hν hDd hWref hζt
      (hasLogCoordinatesAtCenter_pullbackIdeal hL hFL hG hin hr₀ hsq hrQ hζt hζ) hSA1.1
      (isPrincipalAtCenter_of_normalizedBlowup_eq he₁ (hW₁'pr ζ hζt (hSA0.2 _ ht.1))) hpr
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
