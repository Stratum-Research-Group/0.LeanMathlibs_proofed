import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.BallRadiusPrincipal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial
universe u

namespace LocalConclusionMonomial
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W := by
  refine ⟨le_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  have hR' := hR
  rw [hWs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hs A hA, hRA, fun R' hR' => ?_⟩
  rw [hWs]
  exact Set.mem_biUnion hA hR'

theorem isStable_integralClosureIdeal_and_normalizedBlowup_eq (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFC : BallAppending.FamilyHypotheses k) (A : LocalizedFrame k) {I : IdealSheaf k A.K} (hI : A.IsStable I) :
    A.IsStable (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I) ∧ IsStrictlyStable A.c A.space (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I) ∧ normalizedBlowup A.space (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I) = normalizedBlowup A.space I := by
  have hInv : IsStable A.c A.space I := ⟨hI.1.1, hI.1.2.1, hI.2⟩
  have hEqv : IsEquivariant A.c A.space := (hFC.chainProperties.isEquivariant_and_blowup_of_isStable A.c A.F.var A.F.inv hInv).1
  have hS := (hFC.stability.icl_rad A.c A.F.var A.F.inv hEqv hInv).1
  have hQ := (hL.model.qops (hL.model.self A.F).1 (isOpenIn_self A.F.var) hI.1 hI.1).2.2.2.1
  refine ⟨⟨hQ, fun m hm => ((hFC.stability.sinv A.c A.F.var A.F.inv).1 hS).1.2.2 m hm⟩, hS, ?_⟩
  exact hL.nbl2.icl A.F.var hQ.1 hI.1.1 (fun R _ => hL.icl.span.2.2.2)

theorem isLogRefinement_congr {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s s₁ s₂ : IdealSheaf k K}
    (he : normalizedBlowup F.X s₁ = normalizedBlowup F.X s₂) (h : IsLogRefinement F s s₂) : IsLogRefinement F s s₁ :=
  fun w hw R S hR hS => h w hw R S hR ⟨he ▸ hS.1, hS.2⟩

theorem isPrincipalAtCenter_congr {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s₁ s₂ J : IdealSheaf k K}
    {w : GlobalPresentations.SeminormPoint k K} (he : normalizedBlowup F.X s₁ = normalizedBlowup F.X s₂) (h : IsPrincipalAtCenter F s₂ J w) : IsPrincipalAtCenter F s₁ J w := by
  obtain ⟨R, hR, hp⟩ := h
  exact ⟨R, ⟨he ▸ hR.1, hR.2⟩, hp⟩
end LocalConclusionMonomial

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem localConclusionMonomial_of_gaussExtensionProperties (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFL : BallAppending.FamilyProperties k) (hFC : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k) (hG : GaussExtensionProperties k)
    (hGC : GaussPointsOfCubes k) (hCubeUniqueUpToRelabelling : CubeUniqueUpToRelabelling k) (hCB : NormConstantOnBallIff k) (hRF : RhoCriteria k) (hDE : BallFamilies.ExistsIdealOfDerivativeNorm k) : LocalConclusionMonomial k := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hin ⟨r₀, hr₀, ζ₀, h₀, hSA₀⟩
  refine ⟨ι, inferInstance, fun _ => 1, r₀, fun a => ⟨one_pos, by simpa using (hin.rng r₀ hr₀ a).1,
    (hin.rng r₀ hr₀ a).2⟩, ?_⟩
  intro AU B iU u jc jU hsq
  obtain ⟨W₀, hW₀, hup⟩ := exists_isInvariantUnderUnitBall_of_isGaussExtension hFL hG hGC hCubeUniqueUpToRelabelling hin hr₀ h₀ hSA₀ hsq
  have ht : B.IsStable (pullbackIdeal jc Ac.space Ξ) := (hFL.cubeProperties Ac B jc ι _ _ hsq.Bc).2.2.2.1 Ξ hin.stΞ
  have hJ : B.IsStable (pullbackIdeal (jc.comp ic) A₀.space J₀) :=
    (hFL.cubeProperties A₀ B (jc.comp ic) (ι ⊕ ι) _ _ hsq.B0).2.2.2.1 J₀ hin.stJ
  obtain ⟨W₁', hW₁', hW₁'ref, hW₁'pr⟩ := hC.see.step B W₀ _ hW₀ ht
  obtain ⟨hW₁, hS₁, he₁⟩ := isStable_integralClosureIdeal_and_normalizedBlowup_eq hL hFC B hW₁'
  have hW01 : IsLogRefinement B.F W₀ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W₁') := isLogRefinement_congr he₁ hW₁'ref
  obtain ⟨ν, hν⟩ := hC.bound B.K B.j B.F _ _ ht.1 hW₁.1
  have hDE' := fun n => hDE B (pullbackIdeal jc Ac.space Ξ) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W₁') n ht hW₁ hS₁
  choose D d hDSt hDd using hDE'
  have hlst := isStable_of_mem_principalizedIdeals hC B d ht hW₁ hJ hDSt ν
  obtain ⟨W, hW, hWref, hWpr⟩ := hC.see.step B (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W₁') _ hW₁ (isStable_prodIdeal hC B _ hlst)
  refine ⟨W, hW, fun r hr ζ hζ => ?_⟩
  obtain ⟨hζt, hSA0⟩ := hup r hr ζ hζ
  have hSA1 : IsInvariantUnderUnitBall B (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W₁') ζ := isInvariantUnderUnitBall_of_isLogRefinement hC B hW₀.1 hW₁.1 hζt hW01 hSA0
  have hSA : IsInvariantUnderUnitBall B W ζ := isInvariantUnderUnitBall_of_isLogRefinement hC B hW₁.1 hW.1 hζt hWref hSA1
  have hpr := hWpr ζ hζt (hSA1.2 _ (isStable_prodIdeal hC B _ hlst).1)
  refine ⟨hSA.1, ?_, fun hrQ => ?_⟩
  · obtain ⟨R, hRc, hRp⟩ := hpr
    exact ⟨R, hRc, isPrincipalAt_of_isPrincipalAt_prodIdeal hC B hW.1 hRc.1 _ hlst hRp _ List.mem_cons_self⟩
  · exact hasBallRadius_of_isPrincipalAtCenter hL hC hCB hRF B ht hW₁ hW hJ hDSt hν hDd hWref hζt
      (isLogRegularAtCenter_pullbackIdeal_of_isGaussExtension hL hFL hG hin hr₀ hsq hrQ hζt hζ) hSA1.1
      (isPrincipalAtCenter_congr he₁ (hW₁'pr ζ hζt (hSA0.2 _ ht.1))) hpr
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
