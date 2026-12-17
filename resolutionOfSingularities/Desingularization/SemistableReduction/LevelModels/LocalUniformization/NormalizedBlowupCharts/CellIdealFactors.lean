import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.StableMonomialIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {A₀ Ac : LocalizedFrame vk} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
  {Ξ : IdealSheaf vk Ac.K} {Q : Set (ι → ℝ)}

def homogenizedIdeal (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : LocalizedFrame vk} (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (γ : X.Γ) :
    IdealSheaf vk A₁.K := monomialIdealSum A₀ A₁ i₁ (fun b => v (γ, b)) X.S X.J

noncomputable def factorList (X : CellDecomposition A₀ Ac ic μ η Ξ Q) (J₀ : IdealSheaf vk A₀.K) {A₁ : LocalizedFrame vk} (i₁ : A₀.K →ₐ[k] A₁.K)
    (v : X.Γ × ι → A₁.K) : List (IdealSheaf vk A₁.K) :=
  pullbackIdeal i₁ A₀.variety J₀ :: ((X.S.toList.map fun d => pullbackIdeal i₁ A₀.variety (X.J d)) ++
    (Finset.univ.toList.map fun γ => homogenizedIdeal X i₁ v γ))

theorem isStableIdeal_cellIdealFactors (hFL : CubeFamilyProperties vk) (hC : LogTaylorCalculus vk) {J₀ : IdealSheaf vk A₀.K} (hin : GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q)
    (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : LocalizedFrame vk} {i₁ : A₀.K →ₐ[k] A₁.K} {v : X.Γ × ι → A₁.K}
    (hcube : IsCube A₀ A₁ i₁ v (fun _ => 1)) : ∀ I ∈ factorList X J₀ i₁ v, A₁.IsStableIdeal I := by
  have hCF := hFL.cube_properties A₀ A₁ i₁ (X.Γ × ι) v (fun _ => 1) hcube
  intro I hI
  simp only [factorList, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList] at hI
  rcases hI with rfl | ⟨d, -, rfl⟩ | ⟨γ, -, rfl⟩
  · exact hCF.2.2.2.1 _ hin.stJ
  · exact hCF.2.2.2.1 _ (X.J_st d)
  · exact isStableIdeal_monomialIdealSum hFL hC hcube (fun b => v (γ, b)) (fun b => ⟨(γ, b), rfl⟩) X.S X.S_ne X.J X.J_st

theorem exists_center_gaussExtension_isPrincipalAt (hL : AlgebraicLemmas vk) (hFL : CubeFamilyProperties vk) (hC : LogTaylorCalculus vk) (hGC : GaussPointsOfCubes vk) {J₀ : IdealSheaf vk A₀.K}
    (hin : GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q) (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : LocalizedFrame vk} {i₁ : A₀.K →ₐ[k] A₁.K}
    {v : X.Γ × ι → A₁.K} {η₁ : A₁.Point} (hcube : IsCube A₀ A₁ i₁ v (fun _ => 1))
    (hg : IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁) :
    ∃ (s : IdealSheaf vk A₁.K) (R : Subalgebra vk.integer A₁.K), A₁.IsStableIdeal s ∧ IsCenterOnModel A₁.F s η₁ R ∧
      IsPrincipalAt (pullback A₁.variety (pullbackIdeal i₁ A₀.variety J₀)) R ∧ (∀ d ∈ X.S, IsPrincipalAt (pullback A₁.variety (pullbackIdeal i₁ A₀.variety (X.J d))) R) ∧
      ∀ γ, IsPrincipalAt (pullback A₁.variety (homogenizedIdeal X i₁ v γ)) R := by
  have hst := isStableIdeal_cellIdealFactors hFL hC hin X hcube
  have hs := isStableIdeal_idealListProd hC A₁ _ hst
  have ht := (gaussExtension_cube_mem_tube_isGaussPoint_idealNorm hFL hGC hin X hcube hg).1
  obtain ⟨R, hR, -⟩ := hC.cn.ex (F := A₁.F) hs.1 ht
  have hp : IsPrincipalAt (pullback A₁.variety (idealListProd (factorList X J₀ i₁ v))) R :=
    (hL.normalizedBlowup_properties.var A₁.F.var hs.1.1).2.2.1 R hR.1
  have hall := isPrincipalAt_of_isPrincipalAt_idealListProd hC A₁ hs.1 hR.1 _ hst hp
  refine ⟨_, R, hs, hR, hall _ (by simp [factorList]), fun d hd => hall _ ?_, fun γ => hall _ ?_⟩
  · simp only [factorList, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList]
    exact Or.inr (Or.inl ⟨d, hd, rfl⟩)
  · simp only [factorList, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList]
    exact Or.inr (Or.inr ⟨γ, Finset.mem_univ _, rfl⟩)
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
