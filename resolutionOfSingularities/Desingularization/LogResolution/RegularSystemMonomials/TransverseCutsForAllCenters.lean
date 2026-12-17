import Desingularization.LogResolution.RegularSystemMonomials.PrincipalStages
import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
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
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

private theorem exists_dominated_of_mem_normalizedBlowup {k K : Type u} [Field k] [Field K] [Algebra k K]
    {W : LogRegularModels.Model k K} {J : LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K}
    (hR' : R' ∈ LogRegularModels.normalizedBlowup W J) : ∃ R ∈ W, LogRegularModels.Dominates R' R := by
  obtain ⟨R, hR, _j, _hj, _hj0, _A, _hA, _hspec, hD⟩ := hR'
  exact ⟨R, hR, hD⟩

private theorem isLocalSubalgebra_of_mem_normalizedBlowup {k K : Type u} [Field k] [Field K] [Algebra k K]
    {W : LogRegularModels.Model k K} {J : LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K}
    (hR' : R' ∈ LogRegularModels.normalizedBlowup W J) : IsLocalSubalgebra R' := by
  obtain ⟨_R, _hR, _j, _hj, _hj0, _A, _hA, hspec, _hD⟩ := hR'
  obtain ⟨_p, hp, rfl⟩ := hspec
  exact Localizations.isLocalSubalgebra_localizationAt hp

theorem transverseCutAllCenters_of_oneCenter (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hO : Desingularization.LogResolution.RegularSystemMonomials.TransverseCutOneCenter k n) (hSU : Desingularization.LogResolution.RegularSystemMonomials.StageNormalizedBlowup k) (hC : Desingularization.LogResolution.RegularSystemMonomials.NormalizedBlowupCompClosed k) : Desingularization.LogResolution.RegularSystemMonomials.TransverseCutAllCenters k n := by
  intro K _ _ X π h ξ c htr hP hT hc hS
  have key : ∀ m : ℕ, m ≤ h → ∃ J, LogRegularModels.IsCoherentIdeal X J ∧ OneMemOfOneMem X π J ∧
      ∀ i : Fin h, i.val < m → ∀ R' ∈ LogRegularModels.normalizedBlowup X J, R' ≤ ξ i →
        IsTransverseCut (LogRegularModels.pullback X π) (ξ i) R' (c i) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨π, hP.isCoherentIdeal, fun _ _ h1 => h1, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨J, hJc, hJo, hJt⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨hS1, hS2, -, -, hS5, hS6, hS7⟩ :=
        hSU K X π J hP.isNormalVariety hP.isCoherentIdeal hP.good_of_one_mem hJc hJo
      have hP1 : PrincipalStage (LogRegularModels.normalizedBlowup X J) (LogRegularModels.pullback X π) :=
        hS1 (hS2 hP.isPrincipalAt)
      obtain ⟨im, him⟩ : ∃ im : Fin h, im.val = m := ⟨⟨m, hm⟩, rfl⟩
      obtain ⟨J', hJ'c, hJ'o, hJ'out, hJ't⟩ :=
        hO K (LogRegularModels.normalizedBlowup X J) (LogRegularModels.pullback X π) (ξ im) (c im)
          htr hP1 (hS5 _ _ (hT im)) (hc im)
      obtain ⟨-, -, hS3', -⟩ :=
        hSU K (LogRegularModels.normalizedBlowup X J) (LogRegularModels.pullback X π) J'
          hP1.isNormalVariety hP1.isCoherentIdeal hP1.good_of_one_mem hJ'c hJ'o
      obtain ⟨J'', hJ''c, hJ''o, hEq⟩ :=
        hC K X π J J' hP.isNormalVariety hP.isCoherentIdeal hJc hJo hJ'c hJ'o
      refine ⟨J'', hJ''c, hJ''o, ?_⟩
      intro i hi R' hR' hRξ
      rw [hEq] at hR'
      rcases Nat.lt_or_ge i.val m with hlt | hge
      · obtain ⟨R, hR, hD⟩ := exists_dominated_of_mem_normalizedBlowup hR'
        have hRi : R ≤ ξ i := le_trans hD.1 hRξ
        have hne : ¬ R ≤ ξ im := by
          intro hRm
          have hij := hS6 h ξ hS R hR i im hRi hRm
          have := congrArg Fin.val hij
          omega
        obtain ⟨-, -, huniq⟩ := hS3' R hR (hJ'out R hR hne)
        rw [huniq R' hR' hD]
        exact hJt i hlt R hR hRi
      · have hi' : i = im := Fin.ext (by omega)
        subst hi'
        obtain ⟨R, hR, hD⟩ := exists_dominated_of_mem_normalizedBlowup hR'
        have hpb := hS7 R' (isLocalSubalgebra_of_mem_normalizedBlowup hR') ⟨R, hR, hD⟩
        have ht := hJ't R' hR' hRξ
        unfold IsTransverseCut at ht ⊢
        rw [hpb] at ht
        exact ht
  obtain ⟨J, hJc, hJo, hJt⟩ := key h le_rfl
  exact ⟨J, hJc, hJo, fun i => hJt i i.isLt⟩

end Desingularization.LogResolution.RegularSystemMonomials
