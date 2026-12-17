import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeCoordinateDataConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.StableMonomialIdeals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
  {Ξ : IdealSheaf k Ac.K} {Q : Set (ι → ℝ)}

def homIdealAt (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : LocalizedFrame k} (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (γ : X.Γ) :
    IdealSheaf k A₁.K := monomialIdealSum A₀ A₁ i₁ (fun b => v (γ, b)) X.S X.J

noncomputable def factorIdeals (X : CellDecomposition A₀ Ac ic μ η Ξ Q) (J₀ : IdealSheaf k A₀.K) {A₁ : LocalizedFrame k} (i₁ : A₀.K →ₐ[k] A₁.K)
    (v : X.Γ × ι → A₁.K) : List (IdealSheaf k A₁.K) :=
  pullbackIdeal i₁ A₀.space J₀ :: ((X.S.toList.map fun d => pullbackIdeal i₁ A₀.space (X.J d)) ++
    (Finset.univ.toList.map fun γ => homIdealAt X i₁ v γ))

theorem isStable_of_mem_factorIdeals (hFL : FamilyProperties k) (hC : OrderCalculus k) {J₀ : IdealSheaf k A₀.K} (hin : LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q)
    (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : LocalizedFrame k} {i₁ : A₀.K →ₐ[k] A₁.K} {v : X.Γ × ι → A₁.K}
    (hcube : IsCube A₀ A₁ i₁ v (fun _ => 1)) : ∀ I ∈ factorIdeals X J₀ i₁ v, A₁.IsStable I := by
  have hCF := hFL.cubeProperties A₀ A₁ i₁ (X.Γ × ι) v (fun _ => 1) hcube
  intro I hI
  simp only [factorIdeals, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList] at hI
  rcases hI with rfl | ⟨d, -, rfl⟩ | ⟨γ, -, rfl⟩
  · exact hCF.2.2.2.1 _ hin.stJ
  · exact hCF.2.2.2.1 _ (X.J_st d)
  · exact isStable_monomialIdealSum hFL hC hcube (fun b => v (γ, b)) (fun b => ⟨(γ, b), rfl⟩) X.S X.S_ne X.J X.J_st

theorem exists_isCenterOnModel_isPrincipalAt (hL : CommutativeAlgebraHypotheses k) (hFL : FamilyProperties k) (hC : OrderCalculus k) (hGC : GaussPointsOfCubes k) {J₀ : IdealSheaf k A₀.K}
    (hin : LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q) (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : LocalizedFrame k} {i₁ : A₀.K →ₐ[k] A₁.K}
    {v : X.Γ × ι → A₁.K} {η₁ : A₁.Point} (hcube : IsCube A₀ A₁ i₁ v (fun _ => 1))
    (hg : IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁) :
    ∃ (s : IdealSheaf k A₁.K) (R : Subalgebra k A₁.K), A₁.IsStable s ∧ IsCenterOnBlowup A₁.F s η₁ R ∧
      IsPrincipalAt (pullback A₁.space (pullbackIdeal i₁ A₀.space J₀)) R ∧ (∀ d ∈ X.S, IsPrincipalAt (pullback A₁.space (pullbackIdeal i₁ A₀.space (X.J d))) R) ∧
      ∀ γ, IsPrincipalAt (pullback A₁.space (homIdealAt X i₁ v γ)) R := by
  have hst := isStable_of_mem_factorIdeals hFL hC hin X hcube
  have hs := isStable_prodIdeal hC A₁ _ hst
  have ht := (cubeGaussExtension_mem_tube_idealNorm_eq_exp hFL hGC hin X hcube hg).1
  obtain ⟨R, hR, -⟩ := hC.cn.ex (F := A₁.F) hs.1 ht
  have hp : IsPrincipalAt (pullback A₁.space (prodIdeal (factorIdeals X J₀ i₁ v))) R :=
    (hL.normalizedBlowup.var A₁.F.var hs.1.1).2.2.1 R hR.1
  have hall := isPrincipalAt_of_isPrincipalAt_prodIdeal hC A₁ hs.1 hR.1 _ hst hp
  refine ⟨_, R, hs, hR, hall _ (by simp [factorIdeals]), fun d hd => hall _ ?_, fun γ => hall _ ?_⟩
  · simp only [factorIdeals, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList]
    exact Or.inr (Or.inl ⟨d, hd, rfl⟩)
  · simp only [factorIdeals, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList]
    exact Or.inr (Or.inr ⟨γ, Finset.mem_univ _, rfl⟩)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
