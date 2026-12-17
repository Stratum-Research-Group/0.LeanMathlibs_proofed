import Desingularization.WeakFactorization.QuotientPullback.PrincipalPullbacks
import Desingularization.WeakFactorization.SncPreservation.SncKeptByIdeals
import Desingularization.WeakFactorization.QuotientPullback.SncOverQuotient
import Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.FrameOfCobordismBlowup
import Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.GradedIdealShape
import Desingularization.WeakFactorization.Specialization.DescentFromBlowup
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.LogResolution.SimpleNormalCrossings.BlowupRestrictionIsoSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselizationSupplement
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
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatumSupplement
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogChartsAndTaylorMapsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparationSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientPullback
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.CobordismIdeals Desingularization.WeakFactorization.CobordismExistence Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.WeakFactorization.SncPreservation

universe u

theorem exists_cobordism_with_second_boundary_of (k : Type u) [Field k] (hNM : NormalizedBlowupMulPrincipal k) (hSO : SncPullbackAtEnds k) : CobordismWithBoundaryExists k := by
  intro _ p _ _ K L _ _ _ _ F Y I D₂ h1 h2 h3 h4 h5 h6 h7 h8
  have : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hNV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupIsVariety k
  have hSU := Desingularization.LogResolution.RegularSystemMonomials.stageNormalizedBlowup k
  have hBBS := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.blowupCompositionStable k
  have hI' : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) := (hI.ops h3 h4).1
  have heq := hNM Y I D₂ h1 h3 h4 h6
  have h7' : IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)) := by rw [heq]; exact h7
  have h8' : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂), _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback Y D₂) R := by rw [heq]; exact h8
  obtain ⟨F0, hX, hG, hπ, hQ1, -⟩ := exists_product_frame k p K L F Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) h1 h2 hI'
  obtain ⟨F0d, hXd, hGd, hπd, -, -⟩ := exists_product_frame k p K L F Y D₂ h1 h2 h4
  obtain ⟨hQbb, hiff, hdomOO, hregOO, F1, pp, hX1, hG1, hπ1, hcos1⟩ :=
    CobordismBlowup.cobordismBlowupFrame_of_charP k p K L F Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) h1 h2 hI' h7' F0 hX hG hπ
  have hVy : _root_.Desingularization.LogRegularModels.IsNormalVariety (productWithProjectiveLine F.embedding F.gradingElement Y) := hX ▸ F0.var
  have hInvy : F.grading.IsCoveredByInvariantCharts (productWithProjectiveLine F.embedding F.gradingElement Y) := by rw [← hX, ← hG]; exact F0.inv
  have hpd : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (productWithProjectiveLine F.embedding F.gradingElement Y) (pullbackIdeal F.embedding Y D₂) := by rw [← hXd, ← hπd]; exact F0d.idl
  have hpdi : F.grading.IsInvariantIdeal (productWithProjectiveLine F.embedding F.gradingElement Y) (pullbackIdeal F.embedding Y D₂) := by rw [← hXd, ← hπd, ← hGd]; exact F0d.πinv
  have hBIv : _root_.Desingularization.LogRegularModels.IsNormalVariety (blowupOfProduct F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)) := by
    have := (hNV L 1 F0 F0.X _ F0.var F0.inv hQ1.1 hQ1.2.1).1
    rw [hX] at this
    exact this
  have hgoodBI : ∀ R ∈ blowupOfProduct F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂), (1 : L) ∈ twistedIdeal F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) R →
      _root_.Desingularization.LogRegularModels.IsLogRegular (twistedIdeal F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)) R :=
    fun R hR h => Desingularization.SemistableReduction.SchemeModels.goodOfRegularUnitIdeal_of_sncIffRegularParameters k (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters k) L _ _ hBIv R hR (hregOO R hR h) h
  have hSUB := hSU L (blowupOfProduct F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)) (twistedIdeal F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)) (twistedIdeal F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)) hBIv
    hQbb.1 hgoodBI hQbb.1 (fun _ _ h => h)
  have hdown : ∀ R ∈ F1.X, ∃ R₂ ∈ blowupOfProduct F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂), _root_.Desingularization.LogRegularModels.Dominates R R₂ := by
    intro R hR
    rw [hX1] at hR
    exact exists_dominates_of_mem_normalizedBlowup hR
  have hOv1 : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver F1.X (productWithProjectiveLine F.embedding F.gradingElement Y) := by
    intro R hR
    obtain ⟨R₂, hR₂, hd⟩ := hdown R hR
    obtain ⟨R₃, hR₃, hd'⟩ := exists_dominates_of_mem_normalizedBlowup hR₂
    exact ⟨R₃, hR₃, dominates_trans hd hd'⟩
  have hF1o : _root_.Desingularization.LogRegularModels.IsOpenSubspace F1.X F1.X := isOpenIn_self F1.var
  set t : _root_.Desingularization.LogRegularModels.IdealSheaf k L := _root_.Desingularization.LogRegularModels.pullback (productWithProjectiveLine F.embedding F.gradingElement Y) (pullbackIdeal F.embedding Y D₂) with ht_def
  have hpt := hI.pull_idl hVy hF1o hOv1 hpd
  have ht : _root_.Desingularization.LogRegularModels.IsCoherentIdeal F1.X t := hpt.1
  have hti : F.grading.IsInvariantIdeal F1.X t := hpt.2.2 F.grading hInvy (by rw [← hG1]; exact F1.inv) hpdi
  have hloc1 : ∀ R ∈ F1.X, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := fun R hR => by rw [hX1] at hR; exact isLocalSubalgebra_of_mem_normalizedBlowup hR
  have htpiL : ∀ R : Subalgebra k L, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R → (∃ R₁ ∈ F1.X, _root_.Desingularization.LogRegularModels.Dominates R R₁) → t R = F.pullbackIdeal Y D₂ R := by
    rintro R hl ⟨R₁, hR₁, hd⟩
    obtain ⟨R₃, hR₃, hd'⟩ := hOv1 R₁ hR₁
    exact (pull_eq_pullback_and_span F h1 D₂ hVy hl hR₃ (dominates_trans hd hd')).1
  have htp : ∀ R ∈ F1.X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt t R := by
    intro R hR
    obtain ⟨R₃, hR₃, hd'⟩ := hOv1 R hR
    obtain ⟨g, hg⟩ := principal_pullback_of_principal F h1 h6 hVy (hloc1 R hR) hR₃ hd'
    exact ⟨g, (htpiL R (hloc1 R hR) ⟨R, hR, le_rfl, subset_rfl⟩).trans hg⟩
  have htsub : ∀ R ∈ F1.X, t R ⊆ R := fun R hR => stalk_subset_ring F1.var ht hR
  have hβsub : ∀ R ∈ F1.X, F1.π R ⊆ R := fun R hR => stalk_subset_ring F1.var F1.idl hR
  set π' : _root_.Desingularization.LogRegularModels.IdealSheaf k L := Desingularization.SemistableReduction.BallPresentations.mulIdeal F1.π t with hπ'_def
  have hπ'I : _root_.Desingularization.LogRegularModels.IsCoherentIdeal F1.X π' := (hI.ops F1.idl ht).1
  have hπ'i : F.grading.IsInvariantIdeal F1.X π' := (hI.ops_inv F1.idl (by rw [← hG1]; exact F1.πinv) hti).1
  have hGS : GradedStage F.grading F1.X π' := by
    refine ⟨⟨F1.var, hπ'I, fun R hR => Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties.isPrincipalAt_mulIdeal (pp R hR) (htp R hR), fun R hR h1' => ?_⟩,
      by rw [← hG1]; exact F1.inv, hπ'i⟩
    have hb1 : (1 : L) ∈ F1.π R := (mul_ideal_subset_left_and_right F1.var F1.idl ht hR).1 h1'
    exact good_of_radical_eq (radical_eq_of_one_mem hb1 h1') (F1.reg R hR hb1)
  have hOpt : ∀ R ∈ F1.X, MemLocalRings F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) R →
      R ∈ blowupOfProduct F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) ∧ (1 : L) ∈ F1.π R := by
    intro R hR hOO
    obtain ⟨R₂, hR₂, hd⟩ := hdown R hR
    have hOO2 := hdomOO R₂ hR₂ R (hloc1 R hR) hd hOO
    have hbb2 := (hiff R₂ hR₂).2 hOO2
    obtain ⟨hR2F1, hp2, huniq⟩ := hSUB.2.2.1 R₂ hR₂ hbb2
    have e : R = R₂ := huniq R (by rw [← hX1]; exact hR) hd
    subst e
    refine ⟨hR₂, ?_⟩
    rw [hπ1, hp2]
    exact hbb2
  have hOsnc : ∀ R ∈ F1.X, MemLocalRings F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) R → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π' R := by
    intro R hR hOO
    obtain ⟨hRB, hb1⟩ := hOpt R hR hOO
    have hs := hSO K L F Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) D₂ h1 h2 hI' h4 h5 h7' h8' R hRB hOO
    have e1 : _root_.Desingularization.LogRegularModels.radical R (F.pullbackIdeal Y D₂ R) = _root_.Desingularization.LogRegularModels.radical R (t R) := by
      rw [htpiL R (hloc1 R hR) ⟨R, hR, le_rfl, subset_rfl⟩]
    have e2 : _root_.Desingularization.LogRegularModels.radical R (t R) = _root_.Desingularization.LogRegularModels.radical R (π' R) := (radical_mul_eq_of_one_mem (hβsub R hR) hb1 (htsub R hR)).symm
    exact Desingularization.WeakFactorization.SchemeModels.SncBoundaryDivisors.snc_of_radical_eq (e1.trans e2) hs
  obtain ⟨a, haI, hai, hao, hasnc, hakeep⟩ := snc_kept_by_ideal_of_char_prime k p L 1 F.grading F1.X π' hGS
  have hcos' : ∀ R ∈ F1.X, _root_.Desingularization.LogRegularModels.pullback F0.X F0.π R ⊆ _root_.Desingularization.LogRegularModels.radical R (π' R) := by
    intro R hR x hx
    have hxt : x ∈ t R := by
      rw [hX, hπ] at hx
      refine pull_mono (fun R₂ _ => ?_) R hx
      rw [pullbackIdeal_eq, pullbackIdeal_eq]
      refine SetLike.coe_subset_coe.2 (Submodule.span_mono ?_)
      rintro f ⟨R0, hR0, o, g, hg, rfl⟩
      exact ⟨R0, hR0, o, g, (mul_ideal_subset_left_and_right h1 h3 h4 hR0).2 hg, rfl⟩
    exact mem_radical_mul (hcos1 R hR hx) hxt
  obtain ⟨c0, hc0M, hc0⟩ := exists_torus_stable_chain k F0 F0.X
  obtain ⟨c0', hc0'M, hc0'⟩ := exists_torus_stable_chain k F0 (_root_.Desingularization.LogRegularModels.normalizedBlowup F0.X (gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal)))
  obtain ⟨J2, -, hJ2, hJ2e, -⟩ := hBBS L 1 F0 c0 (gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal)) c0'
    (twistedIdeal F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)) ((hc0 _ _).2 hQ1) (by rw [hc0M, hc0'M]; exact List.Forall₂.nil)
    ((hc0' _ _).2 (by rw [hX]; exact hQbb))
  have hF1X : _root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J2 = F1.X := by rw [hJ2e, hX1, hX]; rfl
  obtain ⟨c0'', hc0''M, hc0''⟩ := exists_torus_stable_chain k F0 (_root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J2)
  have haQ0 : F0.IsAdmissibleIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J2) a := by
    rw [hF1X]
    refine ⟨haI, by rw [hG]; exact hai, fun R hR => ?_⟩
    refine subset_radical_trans (stalk_subset_ring F1.var hπ'I hR) (hcos' R hR) ?_
    exact Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction.isCosupportedIn_of_one_mem hB hV F1.var haI hπ'I hao R hR
  obtain ⟨J, -, hJ, hJe, -⟩ := hBBS L 1 F0 c0 J2 c0'' a hJ2 (by rw [hc0M, hc0''M]; exact List.Forall₂.nil)
    ((hc0'' _ _).2 haQ0)
  have hBe : _root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J = _root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a := by rw [hJe, hF1X]
  have hNVa := hNV L 1 F1 F1.X a F1.var F1.inv haI (by rw [hG1]; exact hai)
  have hvarB : _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a) := hNVa.1
  have hOverB : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (_root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a) F1.X := fun R' h => exists_dominates_of_mem_normalizedBlowup h
  have hBo : _root_.Desingularization.LogRegularModels.IsOpenSubspace (_root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a) (_root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a) := isOpenIn_self hvarB
  have hpD := hI.pull_idl F1.var hBo hOverB F1.idl
  have hpD' := hI.pull_idl F1.var hBo hOverB hπ'I
  have hlocB : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := fun R hR => isLocalSubalgebra_of_mem_normalizedBlowup hR
  have hDβ : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a, ∃ R₁ ∈ F1.X, _root_.Desingularization.LogRegularModels.Dominates R R₁ ∧ ∃ g, F1.π R₁ = _root_.Desingularization.LogRegularModels.spanIn R₁ {g} ∧
      _root_.Desingularization.LogRegularModels.pullback F1.X F1.π R = _root_.Desingularization.LogRegularModels.spanIn R {g} := by
    intro R hR
    obtain ⟨R₁, hR₁, hd⟩ := hOverB R hR
    obtain ⟨g, hg⟩ := pp R₁ hR₁
    refine ⟨R₁, hR₁, hd, g, hg, ?_⟩
    rw [hI.pull_at F1.var hR₁ (hlocB R hR) hd, hg, Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_spanIn_of_le hd.1]
  have hsncβ : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback F1.X F1.π) R := by
    intro R hR
    obtain ⟨R₁, hR₁, hd, g, hg1, hg⟩ := hDβ R hR
    have hgR₁ : g ∈ R₁ := hβsub R₁ hR₁ (by rw [hg1]; exact Submodule.subset_span rfl)
    have hg0 : g ≠ 0 := by
      rintro rfl
      obtain ⟨O, hO, hRO, hOX⟩ := hV.pt F1.var hR₁
      obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hgen⟩ := F1.idl O hO hOX
      have hf : f ∈ F1.π R₁ := by rw [hgen R₁ hRO]; exact Submodule.subset_span hfS
      rw [hg1] at hf
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hf
      exact hf0 (by rw [← hc]; simp)
    have hsub : _root_.Desingularization.LogRegularModels.pullback F1.X π' R ⊆ _root_.Desingularization.LogRegularModels.radical R {g} := by
      intro x hx
      have hx' : x ∈ _root_.Desingularization.LogRegularModels.pullback F1.X F1.π R := pull_mono (fun R₂ hR₂ => (mul_ideal_subset_left_and_right F1.var F1.idl ht hR₂).1) R hx
      rw [hg] at hx'
      refine ⟨span_subset_ring (Set.singleton_subset_iff.2 (hd.1 hgR₁)) hx', 1, ?_⟩
      rw [pow_one]; exact hx'
    have hess : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R := by
      obtain ⟨O, hO, hRO, -⟩ := hV.pt hvarB hR
      exact ⟨O, hO.1, hO.2.1, hRO⟩
    have hs := Desingularization.WeakFactorization.Specialization.principalSnc_of_supported_in_snc k L (_root_.Desingularization.LogRegularModels.pullback F1.X π') g R hess (hasnc R hR) (hd.1 hgR₁) hg0 hsub
    unfold _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings at hs ⊢
    rw [hg]
    exact hs
  have hbad : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a, (1 : L) ∈ _root_.Desingularization.LogRegularModels.pullback F1.X F1.π R ↔ MemLocalRings F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) R := by
    intro R hR
    constructor
    · intro h
      obtain ⟨R₁, hR₁, hd, g, hg1, hg⟩ := hDβ R hR
      rw [hg] at h
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
      have hcR : (c : L) ∈ R := c.2
      have hc' : (c : L) * g = 1 := by simpa [Algebra.smul_def] using hc
      have hgR₁ : g ∈ R₁ := hβsub R₁ hR₁ (by rw [hg1]; exact Submodule.subset_span rfl)
      have hg0 : g ≠ 0 := by rintro rfl; simp at hc'
      have hU : _root_.Desingularization.LogRegularModels.IsUnitIn R₁ g := by
        by_contra hn
        have : g ∈ _root_.Desingularization.LogRegularModels.nonUnits R := hd.2 ⟨hgR₁, hn⟩
        exact this.2 ⟨hd.1 hgR₁, hg0, by rw [inv_eq_of_mul_eq_one_left hc']; exact hcR⟩
      have h1R₁ : (1 : L) ∈ F1.π R₁ := by
        rw [hg1]
        exact Submodule.mem_span_singleton.2 ⟨⟨g⁻¹, hU.2.2⟩, by simp [Algebra.smul_def, hg0]⟩
      obtain ⟨R₂, hR₂, hd2⟩ := hdown R₁ hR₁
      have hR₁' : R₁ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (blowupOfProduct F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)) (twistedIdeal F.embedding F.gradingElement Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)) := by rw [← hX1]; exact hR₁
      rw [hπ1] at h1R₁
      obtain ⟨hR1B, h1b⟩ := hSUB.2.2.2.1 R₁ hR₁' h1R₁
      exact liesInEnds_of_dominates hd ((hiff R₁ hR1B).1 h1b)
    · intro hOO
      obtain ⟨R₁, hR₁, hd1⟩ := hOverB R hR
      obtain ⟨R₂, hR₂, hd2⟩ := hdown R₁ hR₁
      have hd := dominates_trans hd1 hd2
      have hOO2 := hdomOO R₂ hR₂ R (hlocB R hR) hd hOO
      have hbb2 := (hiff R₂ hR₂).2 hOO2
      obtain ⟨hR2F1, hp2, -⟩ := hSUB.2.2.1 R₂ hR₂ hbb2
      rw [← hX1] at hR2F1
      have h1π : (1 : L) ∈ F1.π R₂ := by rw [hπ1, hp2]; exact hbb2
      exact Submodule.subset_span ⟨R₂, hR2F1, hd, h1π⟩
  obtain ⟨a₀, b₀, J0, Jinf, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ :=
    graded_ideal_shape k p K L F Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) F0 h1 h2 hI' hX hG hπ J ((hc0 _ _).1 hJ)
  have hn : _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf) = _root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a := by
    rw [← hBe, hX]; exact normalizedBlowup_congr k s9
  refine ⟨a₀, b₀, J0, Jinf, _root_.Desingularization.LogRegularModels.pullback F1.X F1.π, _root_.Desingularization.LogRegularModels.pullback F1.X π', ⟨⟨h1, h2, hI', h7', s1, s2, s3, s4, s5, s6, s7, s8,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩ <;> rw [hn]
  · exact hvarB
  · rw [← hG1]; exact hNVa.2.1
  · intro R hR
    exact Desingularization.SemistableReduction.SchemeModels.regularOfStrictNormalCrossings_of_sncIffRegularParameters k (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters k) L _ (_root_.Desingularization.LogRegularModels.pullback F1.X π') hvarB R hR (hasnc R hR)
  · exact hpD.1
  · rw [← hG1]; exact hpD.2.2 F1.G F1.inv hNVa.2.1 F1.πinv
  · exact hsncβ
  · exact hbad
  · intro R' hR' hOO
    have hbb := (hiff R' hR').2 hOO
    obtain ⟨hR1, -, -⟩ := hSUB.2.2.1 R' hR' hbb
    rw [← hX1] at hR1
    exact hakeep R' hR1 (hOsnc R' hR1 (by exact hOO))
  · intro R' hR' hOO
    obtain ⟨R₁, hR₁, hd1⟩ := hOverB R' hR'
    obtain ⟨R₂, hR₂, hd2⟩ := hdown R₁ hR₁
    have hOO2 := hdomOO R₂ hR₂ R' (hlocB R' hR') (dominates_trans hd1 hd2) hOO
    have hbb2 := (hiff R₂ hR₂).2 hOO2
    obtain ⟨-, -, huniq⟩ := hSUB.2.2.1 R₂ hR₂ hbb2
    have e : R₁ = R₂ := huniq R₁ (by rw [← hX1]; exact hR₁) hd2
    subst e
    have hR1a : R₁ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F1.X a := hakeep R₁ hR₁ (hOsnc R₁ hR₁ hOO2)
    have e' : R' = R₁ := Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.eq_of_dominates_of_mem_variety hB hvarB hR' hR1a (hlocB R' hR') ⟨le_rfl, subset_rfl⟩ hd1
    rw [e']; exact hR₂
  · intro R' hR'
    obtain ⟨R₁, hR₁, hd1⟩ := hOverB R' hR'
    obtain ⟨R₂, hR₂, hd2⟩ := hdown R₁ hR₁
    exact ⟨R₂, hR₂, dominates_trans hd1 hd2⟩
  · exact hpD'.1
  · exact hpD'.2.2 F.grading (by rw [← hG1]; exact F1.inv) (by rw [← hG1]; exact hNVa.2.1) hπ'i
  · exact hasnc
  · intro R hR
    obtain ⟨R₁, hR₁, hd1⟩ := hOverB R hR
    have hex : ∃ R₁ ∈ F1.X, _root_.Desingularization.LogRegularModels.Dominates R R₁ := ⟨R₁, hR₁, hd1⟩
    have e1 := (hI.pull_ops (I := F1.π) (J := t) F1.var (hlocB R hR) hex).1
    have e2 : _root_.Desingularization.LogRegularModels.pullback F1.X t R = F.pullbackIdeal Y D₂ R := by
      rw [ht_def, hI.pull_pull hVy F1.var hOv1 (hlocB R hR) hex]
      exact htpiL R (hlocB R hR) hex
    constructor
    · intro h
      refine ⟨pull_mono (fun R₂ hR₂ => (mul_ideal_subset_left_and_right F1.var F1.idl ht hR₂).1) R h, ?_⟩
      rw [← e2]
      exact pull_mono (fun R₂ hR₂ => (mul_ideal_subset_left_and_right F1.var F1.idl ht hR₂).2) R h
    · rintro ⟨ha, hb⟩
      show (1 : L) ∈ _root_.Desingularization.LogRegularModels.pullback F1.X (Desingularization.SemistableReduction.BallPresentations.mulIdeal F1.π t) R
      rw [e1]
      rw [← e2] at hb
      exact Submodule.subset_span ⟨1, ha, 1, hb, by ring⟩

end Desingularization.WeakFactorization.QuotientPullback
