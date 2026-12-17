import Desingularization.SemistableReduction.CubeCharts.CubeOfInvariantUnderUnitBall
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.TaylorRadiusFormula
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall
universe u

namespace CubeConclusionOfInvariantUnderUnitBall
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_integralClosureIdeal_and_normalizedBlowup_eq (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hFC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {I : Desingularization.LogRegularModels.IdealSheaf k A.K} (hI : A.IsStable I) :
    A.IsStable (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I) ∧ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable A.c A.space (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I) ∧ Desingularization.LogRegularModels.normalizedBlowup A.space (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I) = Desingularization.LogRegularModels.normalizedBlowup A.space I := by
  have hInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c A.space I := ⟨hI.1.1, hI.1.2.1, hI.2⟩
  have hEqv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant A.c A.space := (hFC.chainProperties.eqv_of_inv_blowup A.c A.F.var A.F.inv hInv).1
  have hS := (hFC.stability.icl_rad A.c A.F.var A.F.inv hEqv hInv).1
  have hQ := (hL.model.qops (hL.model.self A.F).1 (isOpenSubspace_self A.F.var) hI.1 hI.1).2.2.2.1
  refine ⟨⟨hQ, fun m hm => ((hFC.stability.sinv A.c A.F.var A.F.inv).1 hS).1.2.2 m hm⟩, hS, ?_⟩
  exact hL.nbl2.icl A.F.var hQ.1 hI.1.1 (fun R _ => hL.icl.span.2.2.2)

end CubeConclusionOfInvariantUnderUnitBall

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.cubeConclusionOfInvariantUnderUnitBall_of_gaussExtension (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hFC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hG : GaussExtensionProperties k)
    (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k) (hCubeRelabelling : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeRelabelling k) (hCB : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall k) (hRF : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria k) (hDE : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsStableIdealNormEq k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall k := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hin ⟨r₀, hr₀, ζ₀, h₀, hSA₀⟩
  refine ⟨ι, inferInstance, fun _ => 1, r₀, fun a => ⟨one_pos, by simpa using (hin.rng r₀ hr₀ a).1,
    (hin.rng r₀ hr₀ a).2⟩, ?_⟩
  intro AU B iU u jc jU hsq
  obtain ⟨W₀, hW₀, hup⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.exists_isStable_isInvariantUnderUnitBall hFL hG hGC hCubeRelabelling hin hr₀ h₀ hSA₀ hsq
  have ht : B.IsStable (pullAlong jc Ac.space Ξ) := (hFL.cubeProperties Ac B jc ι _ _ hsq.Bc).2.2.2.1 Ξ hin.stΞ
  have hJ : B.IsStable (pullAlong (jc.comp ic) A₀.space J₀) :=
    (hFL.cubeProperties A₀ B (jc.comp ic) (ι ⊕ ι) _ _ hsq.B0).2.2.2.1 J₀ hin.stJ
  obtain ⟨W₁', hW₁', hW₁'ref, hW₁'pr⟩ := hC.see.step B W₀ _ hW₀ ht
  obtain ⟨hW₁, hS₁, he₁⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_integralClosureIdeal_and_normalizedBlowup_eq hL hFC B hW₁'
  have hW01 : IsLogRefinement B.F W₀ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal W₁') := isLogRefinement_congr he₁ hW₁'ref
  obtain ⟨ν, hν⟩ := hC.bound B.K B.j B.F _ _ ht.1 hW₁.1
  have hDE' := fun n => hDE B (pullAlong jc Ac.space Ξ) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal W₁') n ht hW₁ hS₁
  choose D d hDSt hDd using hDE'
  have hlst := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_of_mem_principalizedIdealList hC B d ht hW₁ hJ hDSt ν
  obtain ⟨W, hW, hWref, hWpr⟩ := hC.see.step B (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal W₁') _ hW₁ (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_listProdIdeal hC B _ hlst)
  refine ⟨W, hW, fun r hr ζ hζ => ?_⟩
  obtain ⟨hζt, hSA0⟩ := hup r hr ζ hζ
  have hSA1 : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall B (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal W₁') ζ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isInvariantUnderUnitBall_of_isLogRefinement hC B hW₀.1 hW₁.1 hζt hW01 hSA0
  have hSA : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall B W ζ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isInvariantUnderUnitBall_of_isLogRefinement hC B hW₁.1 hW.1 hζt hWref hSA1
  have hpr := hWpr ζ hζt (hSA1.2 _ (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_listProdIdeal hC B _ hlst).1)
  refine ⟨hSA.1, ?_, fun hrQ => ?_⟩
  · obtain ⟨R, hRc, hRp⟩ := hpr
    exact ⟨R, hRc, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isPrincipalAt_of_listProdIdeal hC B hW.1 hRc.1 _ hlst hRp _ List.mem_cons_self⟩
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.hasTaylorRadiusFormula_of_isPrincipalAtCenter hL hC hCB hRF B ht hW₁ hW hJ hDSt hν hDd hWref hζt
      (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isGoodAtCenter_pullAlong_of_isGaussExtension hL hFL hG hin hr₀ hsq hrQ hζt hζ) hSA1.1
      (isPrincipalAtCenter_congr he₁ (hW₁'pr ζ hζt (hSA0.2 _ ht.1))) hpr
end Desingularization.SemistableReduction.CubeTranslations
