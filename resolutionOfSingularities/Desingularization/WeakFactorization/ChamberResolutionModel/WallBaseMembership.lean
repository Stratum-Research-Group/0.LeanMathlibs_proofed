import Desingularization.WeakFactorization.ToricPointHypotheses
import Desingularization.WeakFactorization.WeightedModels.LocalDegreeZeroPart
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
namespace Desingularization.WeakFactorization.ChamberResolutionModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization

universe u

section
variable {k M : Type u} [Field k] [Field M] [Algebra k M]

theorem spanIn_induction {R : Subalgebra k M} {S : Set M} {P : M → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ r ∈ R, ∀ x, P x → P (r * x))
    (hS : ∀ x ∈ S, P x) {x : M} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : P x := by
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => exact h0
  | add y z _ _ hy hz => exact hadd y z hy hz
  | smul a y _ hy => exact hmul a a.2 y hy

theorem nonUnits_closed [Desingularization.PerfectBaseField k] {R : Subalgebra k M} (h : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) :
    (0 : M) ∈ _root_.Desingularization.LogRegularModels.nonUnits R ∧ (∀ x y, x ∈ _root_.Desingularization.LogRegularModels.nonUnits R → y ∈ _root_.Desingularization.LogRegularModels.nonUnits R → x + y ∈ _root_.Desingularization.LogRegularModels.nonUnits R) ∧
      ∀ r ∈ R, ∀ x ∈ _root_.Desingularization.LogRegularModels.nonUnits R, r * x ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  refine ⟨⟨R.zero_mem, fun hu => hu.2.1 rfl⟩, ?_, ?_⟩
  · rintro x y ⟨hxR, hxn⟩ ⟨hyR, hyn⟩
    refine ⟨R.add_mem hxR hyR, ?_⟩
    rintro ⟨-, hne, hinv⟩
    have hu0 : (x + y)⁻¹ ≠ 0 := inv_ne_zero hne
    have hsum : x * (x + y)⁻¹ + y * (x + y)⁻¹ = 1 := by rw [← add_mul, mul_inv_cancel₀ hne]
    rcases h (x * (x + y)⁻¹) (R.mul_mem hxR hinv) with ⟨-, hne1, hinv1⟩ | ⟨-, hne2, hinv2⟩
    · apply hxn
      refine ⟨hxR, left_ne_zero_of_mul hne1, ?_⟩
      have e : (x + y)⁻¹ * (x * (x + y)⁻¹)⁻¹ = x⁻¹ := by
        rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hu0, mul_one]
      rw [← e]
      exact R.mul_mem hinv hinv1
    · have e1 : 1 - x * (x + y)⁻¹ = y * (x + y)⁻¹ := by rw [← hsum]; ring
      rw [e1] at hne2 hinv2
      apply hyn
      refine ⟨hyR, left_ne_zero_of_mul hne2, ?_⟩
      have e : (x + y)⁻¹ * (y * (x + y)⁻¹)⁻¹ = y⁻¹ := by
        rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hu0, mul_one]
      rw [← e]
      exact R.mul_mem hinv hinv2
  · rintro r hr x ⟨hxR, hxn⟩
    refine ⟨R.mul_mem hr hxR, ?_⟩
    rintro ⟨-, hne, hinv⟩
    apply hxn
    refine ⟨hxR, right_ne_zero_of_mul hne, ?_⟩
    have e : r * (r * x)⁻¹ = x⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul hne), one_mul]
    rw [← e]
    exact R.mul_mem hr hinv

theorem prod_zpow_eq_zpow_sum (a : M) (ha : a ≠ 0) (s : Finset ℤ) : ∏ l ∈ s, a ^ l = a ^ (∑ l ∈ s, l) := by
  refine Finset.induction_on s (by simp) ?_
  intro l s hl ih
  rw [Finset.prod_insert hl, Finset.sum_insert hl, ih, zpow_add₀ ha]

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mem_wall_base_of_chamber {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (Wd : Wall F Y I) {C : Chamber F}
    (hC : Wd.minus = C ∨ Wd.plus = C) {A R' : Subalgebra k L} (hA : A ∈ C.charts) (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec A) :
    R' ∈ Wd.base ∧ C.boundary R' = Wd.boundary R' := by
  obtain ⟨-, -, hB, -⟩ := C.cover
  have hmem : R' ∈ C.base := by
    rw [hB]
    exact Set.mem_biUnion hA hR'
  rcases hC with h | h
  · subst h
    rw [Wd.minus_base_eq] at hmem
    exact ⟨hmem.1, by rw [Wd.minus_boundary_eq]⟩
  · subst h
    rw [Wd.plus_base_eq] at hmem
    exact ⟨hmem.1, by rw [Wd.plus_boundary_eq]⟩

theorem one_mem_boundary_over_unit [Desingularization.PerfectBaseField k] {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (Wd : Wall F Y I)
    {C : Chamber F} (hC : Wd.minus = C ∨ Wd.plus = C) (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I)
    {J1 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hW : C.space = _root_.Desingularization.LogRegularModels.normalizedBlowup Y J1) {R : Subalgebra k K} (hR : R ∈ C.space) (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R) :
    ∀ A ∈ C.charts, R ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) → ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec A, R ≤ F.degreeZero R' → (1 : L) ∈ C.boundary R' := by
  intro A hA hRA R' hR' hle
  have hSSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hNVP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hCIP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  obtain ⟨hbase, hbdry⟩ := mem_wall_base_of_chamber Wd hC hA hR'
  rw [hbdry]
  refine (Wd.boundary_and_unit_of_pull R' hbase ?_).1
  have hRloc : IsLocalSubalgebra R :=
    NormalizedBlowupComp.isLocalSubalgebra_of_mem_variety hSSP hNVP C.isVariety_space hR
  have hYopen := WeightedModels.isOpenIn_self hY
  
  obtain ⟨R0, hR0Y, hdom, h1R0⟩ : ∃ R0 ∈ Y, _root_.Desingularization.LogRegularModels.Dominates R R0 ∧ (1 : K) ∈ I R0 := by
    by_contra hcon
    push_neg at hcon
    have hnu := nonUnits_closed hRloc
    have hsub : (1 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      refine spanIn_induction (P := fun x => x ∈ _root_.Desingularization.LogRegularModels.nonUnits R)
        hnu.1 hnu.2.1 hnu.2.2 ?_ h1
      rintro f ⟨R1, hR1, hd1, hf⟩
      apply hd1.2
      have hat := hCIP.at_pt hYopen hI hR1
      refine ⟨hat.1 hf, ?_⟩
      rintro ⟨-, hne, hinv⟩
      apply hcon R1 hR1 hd1
      have h1' : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R1 (I R1) := by
        rw [← inv_mul_cancel₀ hne]
        exact Submodule.smul_mem _ (⟨f⁻¹, hinv⟩ : R1) (Submodule.subset_span hf)
      rwa [hat.2.1] at h1'
    exact NormalizedBlowupProperties.one_not_mem_nonUnits hsub
  
  obtain ⟨s, -, -, -, hYs⟩ := hY.1
  have hR0Y' := hR0Y
  rw [hYs] at hR0Y'
  obtain ⟨B, hBs, hR0B⟩ := Set.mem_iUnion₂.mp hR0Y'
  have hBY : _root_.Desingularization.LogRegularModels.spec B ⊆ Y := by
    rw [hYs]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hBs
  have hBR0 : B ≤ R0 := by
    obtain ⟨p, -, hp⟩ := id hR0B
    rw [hp]
    exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt B p
  have hZloc := WeightedModels.isLocal_degreeZeroPart F
    (NormalizedBlowupComp.isLocalSubalgebra_of_mem_spec hSSP hR')
  obtain ⟨R3, ⟨hR3B, hd3⟩, -⟩ :=
    Localizations.existsUnique_mem_spec_dominates hZloc (hBR0.trans (hdom.1.trans hle))
  have hR0R3 : R0 ≤ R3 := WeightedModels.le_center_of_dominates hR0B (hdom.1.trans hle) hR3B hd3
  have hR3Y := hBY hR3B
  have h1R3 : (1 : K) ∈ I R3 := by
    rw [hCIP.gen hY hI hR0Y hR3Y hR0R3]
    exact Submodule.subset_span h1R0
  have hZ : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I (F.degreeZero R') :=
    Submodule.subset_span ⟨R3, hR3Y, hd3, h1R3⟩
  exact Submodule.subset_span ⟨1, hZ, map_one F.embedding⟩

end

theorem isModel_of_isChamberResolution : ChamberResolutionIsModel.{u} := by
  intro k K L _ _ _ _ _ _ F Y I Wd C X Dr hY hI hC hX
  have : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  have hSSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hNVP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hCIP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have hICP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  have hNBCD := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  have hNBP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupProperties k
  
  obtain ⟨J0, hJ0, h1J0, hsp⟩ : IsModel Y I C.space := by
    rcases hC with h | h
    · rw [← h]; exact Wd.isModel_minus
    · rw [← h]; exact Wd.isModel_plus
  obtain ⟨-, -, -, -, ⟨J, hJ, hXJ, hJ1⟩, -⟩ := hX
  have hVn : _root_.Desingularization.LogRegularModels.IsNormalVariety
      (_root_.Desingularization.LogRegularModels.normalizedBlowup Y J0) := hsp ▸ C.isVariety_space
  have hJ' : _root_.Desingularization.LogRegularModels.IsCoherentIdeal
      (_root_.Desingularization.LogRegularModels.normalizedBlowup Y J0) J := hsp ▸ hJ
  
  obtain ⟨d₀, hd₀⟩ :=
    NormalizedBlowupComp.eventually_pull_closeUp_mulIdeal_powIdeal_eq hSSP hNBCD hCIP hY hJ0 hJ'
  have hpb : _root_.Desingularization.LogRegularModels.IsCoherentIdeal
      (_root_.Desingularization.LogRegularModels.normalizedBlowup Y J0)
      (_root_.Desingularization.LogRegularModels.pullback Y J0) :=
    ToricResolution.ImageLattices.isIdealSheaf_pullback hCIP hY hVn
      MonomialFans.ModelComposition.normalizedBlowup_over hJ0
  have hM : _root_.Desingularization.LogRegularModels.IsCoherentIdeal
      (_root_.Desingularization.LogRegularModels.normalizedBlowup Y J0)
      (mulIdeal (powIdeal (_root_.Desingularization.LogRegularModels.pullback Y J0) (d₀ + 1)) J) :=
    (hCIP.ops ((hCIP.ops hpb hpb).2.2.1 (d₀ + 1)) hJ').1
  refine ⟨_root_.Desingularization.LogRegularModels.extendByClosure
      (_root_.Desingularization.LogRegularModels.normalizedBlowup Y J0)
      (mulIdeal (powIdeal (_root_.Desingularization.LogRegularModels.pullback Y J0) (d₀ + 1)) J),
    ClosureExtensionProperties.isIdealSheaf_closure hSSP hNVP hVn hM Y, ?_, ?_⟩
  · intro R hR hIR
    have h0 : (1 : K) ∈ J0 R := h1J0 R hR hIR
    have hRV : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y J0 :=
      ToricResolution.PrincipalMonomialIdeals.mem_normalizedBlowup_of_one_mem hNBCD hY hJ0 hR h0
    rw [ClosureExtensionProperties.closure_apply_of_mem hSSP hNVP hVn hM hRV]
    have hRC : R ∈ C.space := hsp ▸ hRV
    have hpI : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R :=
      Submodule.subset_span ⟨R, hR, ⟨le_refl R, subset_rfl⟩, hIR⟩
    have hJR : (1 : K) ∈ J R := hJ1 R hRC (one_mem_boundary_over_unit Wd hC hY hI hsp hRC hpI)
    have hpJ : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y J0 R :=
      Submodule.subset_span ⟨R, hR, ⟨le_refl R, subset_rfl⟩, h0⟩
    have hpow : (1 : K) ∈ powIdeal (_root_.Desingularization.LogRegularModels.pullback Y J0) (d₀ + 1) R := by
      have := Submodule.pow_mem_pow
        (Submodule.span (↥R) (_root_.Desingularization.LogRegularModels.pullback Y J0 R))
        (Submodule.subset_span hpJ) (d₀ + 1)
      rw [one_pow] at this
      exact this
    exact Submodule.subset_span ⟨1, hpow, 1, hJR, (mul_one 1).symm⟩
  · rw [hXJ, hsp]
    exact (NormalizedBlowupComp.normalizedBlowup_closeUp_mulIdeal_eq_iterated hSSP hNVP hCIP hICP hNBCD
      hNBP
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.closureExtensionProperties k) hY hJ0 hJ' hd₀ (d := d₀ + 1) le_rfl).symm

end Desingularization.WeakFactorization.ChamberResolutionModel
