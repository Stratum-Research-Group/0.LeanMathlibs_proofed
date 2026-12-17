import Desingularization.WeakFactorization.WallCrossing.ChartSpans.ChartGenerators
import Desingularization.WeakFactorization.WallCrossing.BoundaryTransform
import Desingularization.WeakFactorization.WeightsWallChartsAndChambers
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
namespace Desingularization.WeakFactorization.WallCrossing
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.WallDivisorRadicalEq

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem exists_boundary_unit_of_point (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I' D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I')
    (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂)
    (hH : ∀ R ∈ Wd.base, (1 : L) ∈ Wd.boundary R → (1 : L) ∈ F.pullbackIdeal Y D₂ R) {R0 R₁ : Subalgebra k K}
    (hR₁ : R₁ ∈ Y) (hd01 : _root_.Desingularization.LogRegularModels.Dominates R0 R₁) {R' : Subalgebra k L} (hR'B : R' ∈ Wd.base)
    (hdom : _root_.Desingularization.LogRegularModels.Dominates (F.degreeZero R') R0) (h1D : (1 : L) ∈ Wd.boundary R') :
    ∃ f ∈ D₂ R₁, _root_.Desingularization.LogRegularModels.IsUnitIn R₁ f := by
  classical
  have hSSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hR'loc := LocalizationFacts.isLocal_of_mem_variety hSSP Wd.isVariety_base hR'B
  have h1 : (1 : L) ∈ F.pullbackIdeal Y D₂ R' := hH R' hR'B h1D
  set S : Subalgebra k K := F.degreeZero R' with hSdef
  set G : Set K := {f | ∃ R ∈ Y, _root_.Desingularization.LogRegularModels.Dominates S R ∧ f ∈ D₂ R} with hGdef
  have hGsub : G ⊆ (S : Set K) := by
    rintro f ⟨R, hRY, hSR, hfR⟩
    exact hSR.1 ((LocalizationFacts.ideal_stalk_subset_and_span hSSP hY hD hRY).1 hfR)
  have hEsub : F.embedding '' G ⊆ (R' : Set L) := by
    rintro _ ⟨f, hf, rfl⟩
    exact hGsub hf
  have h1' : (1 : L) ∈ _root_.Desingularization.LogRegularModels.spanIn R' (F.embedding '' G) := by
    have himg := LocalizationFacts.image_span_comap_subset F.embedding (R := R') (T := G)
    have hmono : _root_.Desingularization.LogRegularModels.spanIn R'
        (F.embedding '' _root_.Desingularization.LogRegularModels.spanIn S G) ⊆
        _root_.Desingularization.LogRegularModels.spanIn R'
          (_root_.Desingularization.LogRegularModels.spanIn R' (F.embedding '' G)) :=
      Submodule.span_mono himg
    rw [LocalizationFacts.span_span] at hmono
    exact hmono h1
  obtain ⟨s, ⟨g, hgG, rfl⟩, hu⟩ := LocalizationFacts.exists_isUnit_of_one_mem_span hSSP hR'loc hEsub h1'
  obtain ⟨R, hRY, hSR, hgR⟩ := hgG
  have hgRmem : g ∈ R := (LocalizationFacts.ideal_stalk_subset_and_span hSSP hY hD hRY).1 hgR
  have hgS : _root_.Desingularization.LogRegularModels.IsUnitIn S g := by
    refine ⟨hGsub ⟨R, hRY, hSR, hgR⟩, ?_, ?_⟩
    · rintro rfl
      exact hu.2.1 (map_zero F.embedding)
    · show F.embedding g⁻¹ ∈ R'
      rw [map_inv₀]
      exact hu.2.2
  have hgRu := LocalizationFacts.isUnit_of_dominates hSR hgRmem hgS
  have hSloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S :=
    Desingularization.WeakFactorization.BirationalCobordism.Saturation.isLocal_comap hSSP F.embedding hR'loc
  obtain ⟨O, hOval, hOS⟩ :=
    Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_valuation_dominates hSloc
  have hRR₁ : R = R₁ := hY.2 R hRY R₁ hR₁ O hOval (LocalizationFacts.dominates_trans hOS hSR)
    (LocalizationFacts.dominates_trans hOS (LocalizationFacts.dominates_trans hdom hd01))
  subst hRR₁
  exact ⟨g, hgR, hgRu⟩

theorem weight_nsmul (C : ToricChart k K) (n : ℕ) (x : Fin C.dim → ℤ) : C.weight (n • x) = n * C.weight x := by
  show C.weightHom (n • x) = n * C.weightHom x
  rw [map_nsmul, nsmul_eq_mul]

theorem weight_zsmul (C : ToricChart k K) (c : ℤ) (x : Fin C.dim → ℤ) : C.weight (c • x) = c * C.weight x := by
  show C.weightHom (c • x) = c * C.weightHom x
  rw [map_zsmul, smul_eq_mul]

end

theorem boundary_resolution (k : Type u) [Field k] [PerfectField k] : ChamberBoundaryOffBoundary' k := by
  show ChamberBoundaryOffBoundary k
  intro K L _ _ _ _ F Y I D₂ Wd C Xr Dr hY _hI hD _hprin hside hres hH R hRX h1R
  classical
  have : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  have hSSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hRloc := LocalizationFacts.isLocal_of_mem_variety hSSP hres.1 hRX
  obtain ⟨J, -, hXJ, -⟩ := hres.2.2.2.2.1
  have hRb : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup C.space J := hXJ ▸ hRX
  obtain ⟨R1, hR1, hRR1⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup hRb
  obtain ⟨R0, hR0, hR1R0⟩ := Desingularization.WeakFactorization.ChamberResolution.below (Wd := Wd) hside hR1
  have hRR0 := LocalizationFacts.dominates_trans hRR1 hR1R0
  obtain ⟨N', hN'⟩ := Desingularization.WeakFactorization.wallCharts_exist F Y _ Wd
  obtain ⟨Ch, hCh, -⟩ := hN' R0 hR0
  obtain ⟨J', -, -, hsp⟩ := Wd.isModel
  have hR0b : R0 ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y J' := hsp ▸ hR0
  obtain ⟨R₁, hR₁, hR0R₁⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup hR0b
  obtain ⟨T, -, hT⟩ := hres.2.2.2.2.2.2 Y _ Wd hside R hRX R0 hR0 hRR0 Ch hCh
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = 1 ∧ Wd.plus = C ∨ s = -1 ∧ Wd.minus = C := by
    rcases hside with h | h
    · exact ⟨-1, Or.inr ⟨rfl, h⟩⟩
    · exact ⟨1, Or.inl ⟨rfl, h⟩⟩
  obtain ⟨κ, hκw, hκfree, hκcone, -⟩ := hT s hs
  have hNpos := Wd.weightBound_pos
  have hwadd : ∀ x y : Fin Ch.dim → ℤ, Ch.weight (x + y) = Ch.weight x + Ch.weight y :=
    fun x y => map_add Ch.weightHom x y
  have hwz : ∀ (c : ℤ) (x : Fin Ch.dim → ℤ), Ch.weight (c • x) = c * Ch.weight x := fun c x => weight_zsmul Ch c x
  have hwn : ∀ (n : ℕ) (x : Fin Ch.dim → ℤ), Ch.weight (n • x) = n * Ch.weight x := fun n x => weight_nsmul Ch n x
  have ha : ∀ m ∈ Ch.exponentCone, ∀ c : ℤ, Ch.weight (m + c • κ) = 0 → Ch.monomial (m + c • κ) ∈ R := by
    intro m hm c hc
    rw [hwadd, hwz, hκw] at hc
    apply MonoidSpans.monomial_mem T
    apply MonoidSpans.mem_span_of_nsmul_mem T hNpos
    · have heq : Wd.weightBound • (m + c • κ) = Wd.weightBound • m - Ch.weight m • κ := by
        have hm' : Ch.weight m = -(c * (Wd.weightBound : ℤ)) := by linarith
        ext j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
        simp only [smul_eq_mul, nsmul_eq_mul, hm']
        ring
      rw [heq]
      exact hκcone m hm
    · intro j hj
      have hjr := T.freeCoords_range j hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hκfree j hj, mul_zero, add_zero]
      exact hm j hjr.2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Wd.weightBound = n + 1 := ⟨Wd.weightBound - 1, by omega⟩
  set b := WallDivisorRadical.Chart.boundaryExponent Ch with hbdef
  have hbcone : b ∈ Ch.exponentCone := by
    intro j _
    simp only [hbdef, WallDivisorRadical.Chart.boundaryExponent]
    split_ifs <;> norm_num
  have hbfree : ∀ j ∈ T.freeCoords, b j = 0 := by
    intro j hj
    have hjr := T.freeCoords_range j hj
    simp only [hbdef, WallDivisorRadical.Chart.boundaryExponent]
    rw [if_neg (by omega)]
  have hy : b + (n • b + (-Ch.weight b) • κ) = Wd.weightBound • b - Ch.weight b • κ := by
    rw [hn]
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hb : ∃ m ∈ Ch.exponentCone, ∃ c : ℤ,
      Ch.weight (WallDivisorRadical.Chart.boundaryExponent Ch + (m + c • κ)) = 0 ∧
      _root_.Desingularization.LogRegularModels.IsUnitIn R
        (Ch.monomial (WallDivisorRadical.Chart.boundaryExponent Ch + (m + c • κ))) := by
    refine ⟨n • b, ?_, -Ch.weight b, ?_, ?_⟩
    · intro j hj
      simp only [Pi.smul_apply]
      simp only [nsmul_eq_mul]
      exact mul_nonneg (by positivity) (hbcone j hj)
    · rw [← hbdef, hy, sub_eq_add_neg, hwadd, ← neg_smul, hwz, hwn, hκw]
      ring
    · rw [← hbdef, hy]
      apply MonoidSpans.isUnit_monomialOf_one_mem T h1R
      apply MonoidSpans.mem_zero_face_of_eq_zero T (hκcone b hbcone)
      intro j hj
      simp only [Pi.sub_apply, Pi.smul_apply]
      simp only [smul_eq_mul, nsmul_eq_mul, hbfree j hj, hκfree j hj, mul_zero, sub_zero]
  obtain ⟨R', hR'B, -, hdom, h1D⟩ := ChartSpans.exists_point_over F Wd Ch hCh hR0 hRloc hRR0 κ ha hb
  obtain ⟨f, hf, hfu⟩ := exists_boundary_unit_of_point F Y _ D₂ Wd hY hD hH hR₁ hR0R₁ hR'B hdom h1D
  exact LocalizationFacts.one_mem_pull_of_isUnit hR₁ (LocalizationFacts.dominates_trans hRR0 hR0R₁) hf hfu

end Desingularization.WeakFactorization.WallCrossing
