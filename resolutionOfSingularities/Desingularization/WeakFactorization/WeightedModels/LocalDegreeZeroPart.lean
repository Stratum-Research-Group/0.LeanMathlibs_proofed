import Desingularization.WeakFactorization.WeightedModels.IdealProducts
import Desingularization.WeakFactorization.ToroidalFans.AwayFromComponents
import Desingularization.SemistableReduction.SeriesFamilies.LaurentEvaluationComap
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
namespace Desingularization.WeakFactorization.WeightedModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {A B C : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates A B) (h2 : _root_.Desingularization.LogRegularModels.Dominates B C) : _root_.Desingularization.LogRegularModels.Dominates A C := by
  unfold _root_.Desingularization.LogRegularModels.Dominates at h1 h2 ⊢
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isOpenIn_self [Desingularization.PerfectBaseField k] {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) : _root_.Desingularization.LogRegularModels.IsOpenSubspace W W := by
  exact LogResolution.RegularSystemMonomials.BlowupComposition.isOpenSubspace_self
    (ChartProperties.normalVarietyProperties k) hW

theorem one_mem_of_one_mem_spanIn [Desingularization.PerfectBaseField k] {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R'' : Subalgebra k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y)
    (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) (hR'' : R'' ∈ Y) (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hd : _root_.Desingularization.LogRegularModels.Dominates R R'') (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R (I R'')) :
    (1 : K) ∈ I R'' := by
  classical
  have hYv := hY
  obtain ⟨⟨s, -, -, hs, hYeq⟩, -⟩ := hYv
  have hR''Y : R'' ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := by
    rw [← hYeq]; exact hR''
  obtain ⟨A, hAs, hR''A⟩ := Set.mem_iUnion₂.mp hR''Y
  have hAY : _root_.Desingularization.LogRegularModels.spec A ⊆ Y := by
    rw [hYeq]; exact Set.subset_biUnion_of_mem hAs
  obtain ⟨S, -, hSA, -, hIS⟩ := hI A (hs A hAs) hAY
  have hAR : A ≤ R'' := by
    obtain ⟨p, -, rfl⟩ := hR''A
    intro x hx
    exact Algebra.subset_adjoin (Set.mem_union_left _ hx)
  rw [hIS R'' hR''A] at h1 ⊢
  by_contra hne
  have hSnon : S ⊆ _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro x hx
    have hxR'' : x ∈ R'' := hAR (hSA hx)
    refine hd.2 ⟨hxR'', fun hu => hne ?_⟩
    have hinv : x⁻¹ * x = 1 := inv_mul_cancel₀ hu.2.1
    rw [← hinv]
    exact Submodule.smul_mem _ (⟨x⁻¹, hu.2.2⟩ : R'') (Submodule.subset_span hx)
  rw [spanIn_spanIn_of_le hd.1 S] at h1
  have h1' : (1 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    rw [← SubalgebraSpectrumProperties.nonU_add (ChartProperties.subalgebraSpectrumProperties k) hloc]
    exact Submodule.span_mono hSnon h1
  exact h1'.2 ⟨one_mem R, one_ne_zero, by rw [inv_one]; exact one_mem R⟩

theorem le_center_of_dominates [Desingularization.PerfectBaseField k] {A R'' S R3 : Subalgebra k K} (hR'' : R'' ∈ _root_.Desingularization.LogRegularModels.spec A) (hle : R'' ≤ S)
    (hR3 : R3 ∈ _root_.Desingularization.LogRegularModels.spec A) (hd : _root_.Desingularization.LogRegularModels.Dominates S R3) : R'' ≤ R3 := by
  obtain ⟨p, -, rfl⟩ := hR''
  obtain ⟨q, -, rfl⟩ := hR3
  apply Algebra.adjoin_le
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Algebra.subset_adjoin (Set.mem_union_left _ hx)
  · have hb0 : (b : K) ≠ 0 := by
      intro h0
      apply hb
      rw [show b = 0 from Subtype.ext h0]
      exact p.zero_mem
    have hbS : (b : K) ∈ S := hle (Algebra.subset_adjoin (Set.mem_union_left _ b.2))
    have hbinvS : (b : K)⁻¹ ∈ S := hle (Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, hb, rfl⟩))
    have hbR3 : (b : K) ∈ _root_.Desingularization.LogRegularModels.localizationAt A q :=
      Algebra.subset_adjoin (Set.mem_union_left _ b.2)
    by_cases hu : _root_.Desingularization.LogRegularModels.IsUnitIn
        (_root_.Desingularization.LogRegularModels.localizationAt A q) b
    · exact hu.2.2
    · exact absurd ⟨hbS, hb0, hbinvS⟩ (hd.2 ⟨hbR3, hu⟩).2

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem isModel_weightedModel [Desingularization.PerfectBaseField k] (hO : WeightProductOffLocus.{u}) {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (Wd : Wall F Y I) (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) (N' : ℕ)
    (hIdl : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Wd.space (idealProduct (weightIdeal F Wd.charts) (weightRange N'))) : IsModel Y I (weightedModel F Wd N') := by
  have : PerfectField k := PerfectBaseField.perfect
  have P := ChartProperties.subalgebraSpectrumProperties k
  have NV := ChartProperties.normalVarietyProperties k
  have CI := ChartProperties.idealSheafAxioms k
  have IC := ChartProperties.integralClosureAxioms k
  have NBC := ChartProperties.normalizedBlowupChartDescription k
  have NBP := ChartProperties.normalizedBlowupProperties k
  obtain ⟨J0, hJ0, hone0, hsp⟩ := Wd.isModel
  have hOff := hO F Y I Wd N'
  have hVvar : _root_.Desingularization.LogRegularModels.IsNormalVariety
      (_root_.Desingularization.LogRegularModels.normalizedBlowup Y J0) := by
    rw [← hsp]; exact Wd.isVariety_space
  have hIdl' : _root_.Desingularization.LogRegularModels.IsCoherentIdeal
      (_root_.Desingularization.LogRegularModels.normalizedBlowup Y J0)
      (idealProduct (weightIdeal F Wd.charts) (weightRange N')) := by
    rw [← hsp]; exact hIdl
  obtain ⟨d₀, hd₀⟩ := NormalizedBlowupComp.eventually_pull_closeUp_mulIdeal_powIdeal_eq P NBC CI hY hJ0 hIdl'
  have heq := NormalizedBlowupComp.normalizedBlowup_closeUp_mulIdeal_eq_iterated P NV CI IC NBC NBP
    (ChartProperties.closureExtensionProperties k)
    hY hJ0 hIdl' hd₀ (d := d₀ + 1) le_rfl
  have hpull : _root_.Desingularization.LogRegularModels.IsCoherentIdeal
      (_root_.Desingularization.LogRegularModels.normalizedBlowup Y J0)
      (_root_.Desingularization.LogRegularModels.pullback Y J0) :=
    ToricResolution.ImageLattices.isIdealSheaf_pullback CI hY hVvar
      MonomialFans.ModelComposition.normalizedBlowup_over hJ0
  have hpow := (CoherentIdealProperties.ops CI hpull hpull).2.2.1 (d₀ + 1)
  have hmul := (CoherentIdealProperties.ops CI hpow hIdl').1
  refine ⟨_, ClosureExtensionProperties.isIdealSheaf_closure P NV hVvar hmul Y, ?_, ?_⟩
  · intro R hR h1
    have hRV : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y J0 :=
      ToricResolution.PrincipalMonomialIdeals.mem_normalizedBlowup_of_one_mem NBC hY hJ0 hR (hone0 R hR h1)
    rw [ClosureExtensionProperties.closure_apply_of_mem P NV hVvar hmul hRV]
    have hJ0R : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y J0 R := by
      rw [CoherentIdealProperties.pull_self CI hY hJ0 hR]; exact hone0 R hR h1
    have hIR : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R := by
      rw [CoherentIdealProperties.pull_self CI hY hI hR]; exact h1
    have hRWd : R ∈ Wd.space := by rw [hsp]; exact hRV
    have hJ'R : (1 : K) ∈ idealProduct (weightIdeal F Wd.charts) (weightRange N') R := hOff R hRWd hIR
    have hpowR : (1 : K) ∈ SemistableReduction.BallPresentations.powIdeal
        (_root_.Desingularization.LogRegularModels.pullback Y J0) (d₀ + 1) R := by
      have hspan : (1 : K) ∈ Submodule.span R (_root_.Desingularization.LogRegularModels.pullback Y J0 R) :=
        Submodule.subset_span hJ0R
      have hp := Submodule.pow_mem_pow _ hspan (d₀ + 1)
      rw [one_pow] at hp
      exact hp
    exact Submodule.subset_span ⟨1, hpowR, 1, hJ'R, (mul_one 1).symm⟩
  · show _root_.Desingularization.LogRegularModels.normalizedBlowup Wd.space
      (idealProduct (weightIdeal F Wd.charts) (weightRange N')) = _
    rw [hsp]
    exact heq.symm

theorem isLocal_degreeZeroPart [Desingularization.PerfectBaseField k] (F : GradedExtension k K L) {R' : Subalgebra k L} (h : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (F.degreeZero R') := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra at h ⊢
  intro x hx
  have hx' : F.embedding x ∈ R' := hx
  rcases h _ hx' with hu | hu
  · left
    refine ⟨hx, fun h0 => hu.2.1 (by rw [h0, map_zero]), ?_⟩
    show F.embedding x⁻¹ ∈ R'
    rw [map_inv₀]
    exact hu.2.2
  · right
    have hmem : (1 - x) ∈ F.degreeZero R' := Subalgebra.sub_mem _ (Subalgebra.one_mem _) hx
    refine ⟨hmem, fun h0 => hu.2.1 ?_, ?_⟩
    · have hh := congrArg F.embedding h0
      rw [map_sub, map_one, map_zero] at hh
      exact hh
    · show F.embedding (1 - x)⁻¹ ∈ R'
      rw [map_inv₀, map_sub, map_one]
      exact hu.2.2

theorem one_mem_pull_wall_of_one_mem_pull [Desingularization.PerfectBaseField k] (hO : WeightProductOffLocus.{u}) {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (Wd : Wall F Y I) (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) (N' : ℕ) {R : Subalgebra k K}
    (hR : R ∈ weightedModel F Wd N') (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Wd.space (weightedWallDivisorIdeal F Wd.charts Wd.boundary N') R := by
  have : PerfectField k := PerfectBaseField.perfect
  have P := ChartProperties.subalgebraSpectrumProperties k
  have CI := ChartProperties.idealSheafAxioms k
  obtain ⟨J0, -, -, hsp⟩ := Wd.isModel
  have hOff := hO F Y I Wd N'
  have hR' : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Wd.space
      (idealProduct (weightIdeal F Wd.charts) (weightRange N')) := hR
  obtain ⟨hRloc, R0, hR0, hRR0⟩ := isLocal_and_dominates_of_mem_normalized_blowup hR'
  have hR0' : R0 ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y J0 := by
    rw [← hsp]; exact hR0
  obtain ⟨-, R1, hR1, hR0R1⟩ := isLocal_and_dominates_of_mem_normalized_blowup hR0'
  have hRR1 := dominates_trans hRR0 hR0R1
  have h1I : (1 : K) ∈ I R1 := by
    rw [CoherentIdealProperties.pull_at CI hY hR1 hRloc hRR1] at h1
    exact one_mem_of_one_mem_spanIn hY hI hR1 hRloc hRR1 h1
  have hpR0 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R0 :=
    Submodule.subset_span ⟨R1, hR1, hR0R1, h1I⟩
  have hJ'R0 := hOff R0 hR0 hpR0
  have hYv := hY
  obtain ⟨⟨s, -, -, -, hYeq⟩, -⟩ := hYv
  have hR1Y : R1 ∈ ⋃ B ∈ s, _root_.Desingularization.LogRegularModels.spec B := by
    rw [← hYeq]; exact hR1
  obtain ⟨B, hBs, hR1B⟩ := Set.mem_iUnion₂.mp hR1Y
  have hBY : _root_.Desingularization.LogRegularModels.spec B ⊆ Y := by
    rw [hYeq]; exact Set.subset_biUnion_of_mem hBs
  have hBR1 : B ≤ R1 := by
    obtain ⟨p, -, rfl⟩ := hR1B
    intro x hx
    exact Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have hwall : (1 : K) ∈ wallDivisorIdeal F Wd.charts Wd.boundary R0 := by
    refine ⟨Subalgebra.one_mem _, fun A hA _ R' hR'A hle => ?_⟩
    rw [map_one]
    have hR'base : R' ∈ Wd.base := by
      obtain ⟨-, -, hB, -⟩ := Wd.cover
      rw [hB]
      exact Set.mem_iUnion₂.mpr ⟨A, hA, hR'A⟩
    have hR'loc := ((SubalgebraSpectrumProperties.spec_iff P).mp hR'A).1
    have hzloc := isLocal_degreeZeroPart F hR'loc
    have hR1z : R1 ≤ F.degreeZero R' := hR0R1.1.trans hle
    obtain ⟨R2, ⟨hR2B, hzR2⟩, -⟩ := SubalgebraSpectrumProperties.centre P hzloc (hBR1.trans hR1z)
    have hR1R2 : R1 ≤ R2 := le_center_of_dominates hR1B hR1z hR2B hzR2
    have h1I2 : (1 : K) ∈ I R2 :=
      LogResolution.RegularSystemMonomials.BlowupComposition.one_mem_of_le_of_one_mem CI hY hI hR1
        (hBY hR2B) hR1R2 h1I
    have hpz : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I (F.degreeZero R') :=
      Submodule.subset_span ⟨R2, hBY hR2B, hzR2, h1I2⟩
    have hpb : (1 : L) ∈ F.pullbackIdeal Y I R' := Submodule.subset_span ⟨1, hpz, map_one _⟩
    have hD := (Wd.boundary_and_unit_of_pull R' hR'base hpb).1
    exact ⟨Subalgebra.one_mem _, 1, by rw [pow_one]; exact Submodule.subset_span hD⟩
  refine Submodule.subset_span ⟨R0, hR0, hRR0, ?_⟩
  exact Submodule.subset_span ⟨1, hwall, 1, hJ'R0, (mul_one 1).symm⟩

end

end Desingularization.WeakFactorization.WeightedModels
