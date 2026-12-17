import Foliation.CodimOne.CurvesInputs.RegularLocalChartLocalization
import Foliation.Curves.Local.Uniformization.ChartLocalizationNormOne
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
import Foliation.CodimOne.CurvesInputs.ChartVariablesPolynomialAlgebra
import Foliation.CodimOne.CurvesInputs.LiftedRationalFunctionField
import Foliation.CodimOne.CurvesInputs.LiftedChartCoordinates
import Foliation.CodimOne.CurvesInputs.LiftedCenterConjugates
import Foliation.CodimOne.CurvesInputs.LiftedMonomialsInSetting
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.ParametersAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.ChartRingIsHenselization
import Foliation.CodimOne.CurvesInputs.AMIsHenselization
import Foliation.CodimOne.CurvesInputs.PolynomialsOverValuationRingNormal
import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_chartRing_top_of_mem_kap {c : TowerChart S.frame S.extendedTower} {x : Ω} (hx : x ∈ c.residueField) : x ∈ c.stageRing S.extendedTower.numBlocks :=
  CodimOne.CurvesInputs.chart_R_mono c (Nat.zero_le _) (Local.Derivations.subset_henselizationIn' _ (Or.inl hx))

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {x : Ω}
    (hx : x ∈ c.residueField) : x ∈ algClosureInCompletion S.residueField :=
  CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7 hc (CodimOne.CurvesInputs.mem_chartRing_top_of_mem_kap hx)

theorem _root_.Foliation.CodimOne.CurvesInputs.up_zero_of_isStdRg (hS : S.IsStandardRings) : S.residueEvalInv 0 = 0 := by simpa using CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS (0 : k)

theorem _root_.Foliation.CodimOne.CurvesInputs.up_inv_of_isStdRg (hS : S.IsStandardRings) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a⁻¹ = (S.residueEvalInv a)⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero, CodimOne.CurvesInputs.up_zero_of_isStdRg hS, inv_zero]
  have hub : S.residueEval (S.residueEvalInv a) ≠ 0 := by rw [CodimOne.CurvesInputs.ev_up_of_isStdRg hS ha]; exact h0
  refine CodimOne.CurvesInputs.up_eq_of_mem_liftFieldAlgClosure_of_ev_eq_of_isStdRg hS ((algClosureInCompletion S.residueField).inv_mem ha) ((FTaField_of_isStdRg hS).inv_mem (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS ha)) ?_
  rw [ev_inv_of_mem_Osh_of_isStdRg hS (CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS ha).1 hub, CodimOne.CurvesInputs.ev_up_of_isStdRg hS ha]

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.liftedChartResidueField (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    IntermediateField k E where
  carrier := S.residueEvalInv '' (c.residueField : Set Ω)
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, c.residueField.mul_mem ha hb, CodimOne.CurvesInputs.up_mul_of_isStdRg hS (CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS h7 hc ha) (CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS h7 hc hb)⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, c.residueField.add_mem ha hb, CodimOne.CurvesInputs.up_add_of_isStdRg hS (CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS h7 hc ha) (CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS h7 hc hb)⟩
  algebraMap_mem' r := ⟨algebraMap k Ω r, c.residueField.algebraMap_mem r, CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS r⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, c.residueField.inv_mem ha, CodimOne.CurvesInputs.up_inv_of_isStdRg hS (CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS h7 hc ha)⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_liftedChartResidueField_iff_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {x : E} :
    x ∈ CodimOne.CurvesInputs.liftedChartResidueField hS h7 hc ↔ ∃ a ∈ c.residueField, S.residueEvalInv a = x := Iff.rfl

theorem _root_.Foliation.CodimOne.CurvesInputs.liftedRationalFunctionField_le_liftedChartResidueField_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    CodimOne.CurvesInputs.liftedRationalFunctionField S ≤ CodimOne.CurvesInputs.liftedChartResidueField hS h7 hc :=
  IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨j, rfl⟩
    exact ⟨S.frame.residueCoord j, Local.Uniformization.paramField_le_kap hc (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩), rfl⟩)

theorem _root_.Foliation.CodimOne.CurvesInputs.paramField_le_Ka_of_isStdRg (hS : S.IsStandardRings) : Local.Uniformization.paramField S.frame ≤ algClosureInCompletion S.residueField :=
  IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact CodimOne.CurvesInputs.t_mem_Ka_of_isStdRg hS j)

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.upRingHomOfRationalFunctionField (hS : S.IsStandardRings) : Local.Uniformization.paramField S.frame →+* CodimOne.CurvesInputs.liftedRationalFunctionField S where
  toFun z := ⟨S.residueEvalInv z, CodimOne.CurvesInputs.up_mem_liftedRationalFunctionField_of_isStdRg hS z.2⟩
  map_one' := Subtype.ext (by show S.residueEvalInv 1 = 1; simpa using CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS (1 : k))
  map_mul' a b := Subtype.ext (CodimOne.CurvesInputs.up_mul_of_isStdRg hS (CodimOne.CurvesInputs.paramField_le_Ka_of_isStdRg hS a.2) (CodimOne.CurvesInputs.paramField_le_Ka_of_isStdRg hS b.2))
  map_zero' := Subtype.ext (CodimOne.CurvesInputs.up_zero_of_isStdRg hS)
  map_add' a b := Subtype.ext (CodimOne.CurvesInputs.up_add_of_isStdRg hS (CodimOne.CurvesInputs.paramField_le_Ka_of_isStdRg hS a.2) (CodimOne.CurvesInputs.paramField_le_Ka_of_isStdRg hS b.2))

theorem _root_.Foliation.CodimOne.CurvesInputs.isIntegral_up_of_isIntegral_paramField_of_isStdRg (hS : S.IsStandardRings) {x : Ω} (hxK : x ∈ algClosureInCompletion S.residueField) (hx : IsIntegral (Local.Uniformization.paramField S.frame) x) :
    IsIntegral (CodimOne.CurvesInputs.liftedRationalFunctionField S) (S.residueEvalInv x) := by
  letI : Algebra (Local.Uniformization.paramField S.frame) (algClosureInCompletion S.residueField) := (IntermediateField.inclusion (CodimOne.CurvesInputs.paramField_le_Ka_of_isStdRg hS)).toRingHom.toAlgebra
  haveI : IsScalarTower (Local.Uniformization.paramField S.frame) (algClosureInCompletion S.residueField) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : IsIntegral (Local.Uniformization.paramField S.frame) (⟨x, hxK⟩ : algClosureInCompletion S.residueField) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Local.Uniformization.paramField S.frame) (algClosureInCompletion S.residueField) Ω)
      (algebraMap (algClosureInCompletion S.residueField) Ω).injective).1 hx
  let ψ : algClosureInCompletion S.residueField →+* E := ((FTaField_of_isStdRg hS).val.toRingHom).comp (CodimOne.CurvesInputs.upAlgHom hS).toRingHom
  have h2 := IsIntegral.map_of_comp_eq (CodimOne.CurvesInputs.upRingHomOfRationalFunctionField hS) ψ (RingHom.ext fun z => rfl) h1
  exact h2

theorem _root_.Foliation.CodimOne.CurvesInputs.isIntegral_liftedRationalFunctionField_of_mem_liftedChartResidueField_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {x : E}
    (hx : x ∈ CodimOne.CurvesInputs.liftedChartResidueField hS h7 hc) : IsIntegral (CodimOne.CurvesInputs.liftedRationalFunctionField S) x := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact CodimOne.CurvesInputs.isIntegral_up_of_isIntegral_paramField_of_isStdRg hS (CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS h7 hc ha) (Local.Uniformization.isIntegral_paramField_of_mem_kap hc ha)

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.chartResidueOmegaGenerators (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) : Set E :=
  (CodimOne.CurvesInputs.liftedChartResidueField hS h7 hc : Set E) ∪ Set.range (CodimOne.CurvesInputs.chartVariables S c M)

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_Oc_of_mem_liftedChartResidueField_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {x : E}
    (hx : x ∈ CodimOne.CurvesInputs.liftedChartResidueField hS h7 hc) : x ∈ S.valuationRingPreimage := by
  obtain ⟨a, ha, rfl⟩ := hx
  have hK := CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS h7 hc ha
  refine (mem_Oc_iff_of_isStdRg hS).2 ⟨(CodimOne.CurvesInputs.up_mem_FTaField_of_isStdRg hS hK).1, ?_⟩
  rw [CodimOne.CurvesInputs.ev_up_of_isStdRg hS hK]
  exact ((CodimOne.CurvesInputs.chart_topRing_subset_normLeOneIn_isDominatedHenselianSubring_isIntegrallyClosed hS h7 c hc).1 (CodimOne.CurvesInputs.mem_chartRing_top_of_mem_kap ha)).2

theorem _root_.Foliation.CodimOne.CurvesInputs.chartResidueOmegaGenerators_subset_Oc_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : CodimOne.CurvesInputs.chartResidueOmegaGenerators hS h7 hc M ⊆ S.valuationRingPreimage := by
  rintro x (hx | ⟨v, rfl⟩)
  · exact CodimOne.CurvesInputs.mem_Oc_of_mem_liftedChartResidueField_of_isStdRg hS h7 hc hx
  · exact (mem_Oc_iff_of_isStdRg hS).2 ⟨(CodimOne.CurvesInputs.chartVariables_mem_Osh_and_norm_ev_lt_one_of_isStdRg hS h7 hc hM v).1, (CodimOne.CurvesInputs.chartVariables_mem_Osh_and_norm_ev_lt_one_of_isStdRg hS h7 hc hM v).2.le⟩

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.chartResidueOmegaLocalization (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : Subalgebra k E :=
  localizationAtPw_of_isStdRg hS (Algebra.adjoin k (CodimOne.CurvesInputs.chartResidueOmegaGenerators hS h7 hc M)) (adjoin_le_Oc_of_subset_of_isStdRg hS (CodimOne.CurvesInputs.chartResidueOmegaGenerators_subset_Oc_of_isStdRg hS h7 hc hM))

theorem _root_.Foliation.CodimOne.CurvesInputs.chartVariablesAlgebra_le_adjoin_chartResidueOmegaGenerators_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) : CodimOne.CurvesInputs.chartVariablesAlgebra S c M ≤ Algebra.adjoin k (CodimOne.CurvesInputs.chartResidueOmegaGenerators hS h7 hc M) := by
  rintro x ⟨p, rfl⟩
  change CodimOne.CurvesInputs.chartVariablesAeval S c M p ∈ _
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : CodimOne.CurvesInputs.chartVariablesAeval S c M (MvPolynomial.C a) = (a : E) := by simp [CodimOne.CurvesInputs.chartVariablesAeval]
    rw [this]
    exact Algebra.subset_adjoin (Or.inl (CodimOne.CurvesInputs.liftedRationalFunctionField_le_liftedChartResidueField_of_isStdRg hS h7 hc a.2))
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p v hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp ?_
    rw [CodimOne.CurvesInputs.chartVariablesAeval, MvPolynomial.aeval_X]
    exact Algebra.subset_adjoin (Or.inr ⟨v, rfl⟩)

theorem _root_.Foliation.CodimOne.CurvesInputs.chartPolynomialLocalization_le_chartResidueOmegaLocalization_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : S.chartPolynomialLocalization c M ≤ CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM := by
  rw [CodimOne.CurvesInputs.chartPolynomialLocalization_eq_ClW_chartVariablesAlgebra_of_isStdRg hS h7 hc hM]
  rintro z ⟨a, ha, b, hb, hbP, rfl⟩
  exact ⟨a, CodimOne.CurvesInputs.chartVariablesAlgebra_le_adjoin_chartResidueOmegaGenerators_of_isStdRg hS h7 hc M ha, b, CodimOne.CurvesInputs.chartVariablesAlgebra_le_adjoin_chartResidueOmegaGenerators_of_isStdRg hS h7 hc M hb, hbP, rfl⟩

end Foliation.Curves.LocalToGlobal
