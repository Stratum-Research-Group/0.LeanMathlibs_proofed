import Desingularization.WeakFactorization.WallCrossing.BoundaryConditions
import Desingularization.WeakFactorization.WeightsWallChartsAndChambers
import Desingularization.WeakFactorization.Gluing.PullbackUnits
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Composition
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.Gluing

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem zigzag_step_symm {Y : _root_.Desingularization.LogRegularModels.Model k K} {π D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {X X' : _root_.Desingularization.LogRegularModels.Model k K} (h : ZigzagStepWithBoundary Y π D₂ X X') :
    ZigzagStepWithBoundary Y π D₂ X' X := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨h₂, h₁, h₄, h₃, h₅.symm⟩

theorem zigzag_symm {Y : _root_.Desingularization.LogRegularModels.Model k K} {π D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {X X' : _root_.Desingularization.LogRegularModels.Model k K} (h : ZigzagWithBoundary Y π D₂ X X') :
    ZigzagWithBoundary Y π D₂ X' X := by
  unfold ZigzagWithBoundary at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head (zigzag_step_symm hst) ih

end

theorem exists_side_resolution_at {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    (hSide : Desingularization.WeakFactorization.WallCrossing.SideCanonicalWithBoundary.{u} k) (hWDC : WeightedModelDominatesChambers.{u}) (hXM : ChamberResolutionIsModel.{u}) (hWD : DominatesWeightedModel.{u})
    (hVW : WeightedVarietyAtLambda.{u})
    (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I) (N' : ℕ)
    (ch : Subalgebra k K → ToricChart k K) (Dt : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) (hN : 0 < N')
    (hNw : Wd.weightBound ≤ N') (hch : ∀ x ∈ Wd.space, (ch x).IsChartAt F Wd x ∧ (ch x).IsNormalized N')
    (hWt : IsWeightedModelData F Wd N' Dt) (s : ℤ) (hs : s = 1 ∨ s = -1) (Xr : _root_.Desingularization.LogRegularModels.Model k K) (Dr : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hX : IsChamberResolution F (if s = 1 then Wd.plus else Wd.minus) Xr Dr)
    (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂) (hP : ∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) (hOff : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem Xr Dr (_root_.Desingularization.LogRegularModels.pullback Y D₂)) :
    ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal (weightedModel F Wd N') J ∧ (∀ R ∈ weightedModel F Wd N', (1 : K) ∈ Dt R → (1 : K) ∈ J R) ∧
      IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup (weightedModel F Wd N') J) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup (weightedModel F Wd N') J) ∧
      ZigzagWithBoundary Y I D₂ Xr (_root_.Desingularization.LogRegularModels.normalizedBlowup (weightedModel F Wd N') J) ∧ (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (weightedModel F Wd N') J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback (weightedModel F Wd N') Dt) R) ∧
      ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (weightedModel F Wd N') J, ∀ R ∈ weightedModel F Wd N', _root_.Desingularization.LogRegularModels.Dominates R' R →
        Desingularization.WeakFactorization.ToroidalFans.ToricChartOver k Dt R R' := by
  classical
  let S : ToricTowers.WallSideData k K L := ⟨F, Y, I, Wd, s, N', ch, Xr, Dr, Dt⟩
  have hSideC : ∀ R ∈ S.chamber.space, ∃ x ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R x := by
    intro R hR
    change R ∈ (if s = 1 then Wd.plus else Wd.minus).space at hR
    have key : ∀ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K,
        R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Wd.space J →
          ∃ x ∈ Wd.space, _root_.Desingularization.LogRegularModels.Dominates R x := by
      intro J hJ
      obtain ⟨x, hx, -, -, -, -, -, -, hd⟩ := hJ
      exact ⟨x, hx, hd⟩
    split_ifs at hR
    · rw [Wd.plus_space] at hR
      exact key _ hR
    · rw [Wd.minus_space] at hR
      exact key _ hR
  have hAdm : S.Admissible := by
    refine ⟨hs, hN, ?_, ?_, hSideC, hX, hWt⟩
    · intro l _ x hx
      exact Wd.weightIdeal_ne_zero l x hx
    · intro x hx
      obtain ⟨h₁, h₂⟩ := hch x hx
      exact ⟨h₁, h₂, fun j hj => hVW F Y I Wd x (ch x) N' h₁ h₂ j hj⟩
  have hWDom : S.WeightedDominates := by
    intro X R R0 hXn hR hR0 hd hp
    exact hWD F Y I Wd N' X R R0 hXn hR hR0 hd hp
  have hAdj : Wd.minus = (if s = 1 then Wd.plus else Wd.minus) ∨ Wd.plus = (if s = 1 then Wd.plus else Wd.minus) := by
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hXm : IsModel Y I Xr := hXM F Y I Wd _ Xr Dr hY hI hAdj hX
  have hDomW : ∀ Rt ∈ S.weightedSpace, ∃ R1 ∈ S.chamber.space, _root_.Desingularization.LogRegularModels.Dominates Rt R1 := by
    intro Rt hRt
    obtain ⟨hp, hm⟩ := hWDC F Y I Wd N' hNw Rt hRt
    change ∃ R1 ∈ (if s = 1 then Wd.plus else Wd.minus).space, _
    split_ifs
    · exact hp
    · exact hm
  have hReg : IsRegularSpace Xr := by
    have hX' := hX
    unfold IsChamberResolution at hX'
    obtain ⟨hXn, -, hSnc, -⟩ := hX'
    intro R hR
    haveI := Desingularization.PerfectBaseField.of_perfectField k
    haveI : IsLocalRing R := SemistableReduction.SchemeModels.RegularParameters.isLocalRing_of_mem hXn hR
    have hPt : SemistableReduction.BirationalAlgebra.IsPoint R := by
      obtain ⟨⟨s0, -, -, hAff, hEq⟩, -⟩ := hXn
      have hR' := hR
      rw [hEq, Set.mem_iUnion₂] at hR'
      obtain ⟨A, hA, hRA⟩ := hR'
      exact ⟨A, hAff A hA, hRA⟩
    exact ((SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters k K Dr R hPt).1
      (hSnc R hR)).1
  exact hSide S D₂ hAdm hWDom hY hI hXm hReg hDomW hD hP hOff

end Desingularization.WeakFactorization.Composition
