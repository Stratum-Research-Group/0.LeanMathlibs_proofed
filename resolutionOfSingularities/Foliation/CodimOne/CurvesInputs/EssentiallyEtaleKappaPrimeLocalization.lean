import Foliation.CodimOne.CurvesInputs.KappaPrimeChartLocalization
import Foliation.Algebra.UnramifiedOverNormalEtale
import Foliation.Algebra.EssentiallyEtaleNormal
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
import Foliation.CodimOne.CurvesInputs.RegularLocalChartLocalization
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

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting IsLocalRing Algebra
open scoped TensorProduct

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_chartPolynomialLocalization_of_mem_liftedRationalFunctionField_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) {a : E} (ha : a ∈ CodimOne.CurvesInputs.liftedRationalFunctionField S) : a ∈ S.chartPolynomialLocalization c M := by
  rw [CodimOne.CurvesInputs.chartPolynomialLocalization_eq_ClW_chartVariablesAlgebra_of_isStdRg hS h7 hc hM]; exact le_localizationAtPw_of_isStdRg hS _ (CodimOne.CurvesInputs.mem_chartVariablesAlgebra_of_mem_liftedRationalFunctionField c M ha)

theorem _root_.Foliation.CodimOne.CurvesInputs.chartVariables_mem_chartPolynomialLocalization_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (v : CodimOne.CurvesInputs.ChartVariableIndex S) : CodimOne.CurvesInputs.chartVariables S c M v ∈ S.chartPolynomialLocalization c M := by
  rw [CodimOne.CurvesInputs.chartPolynomialLocalization_eq_ClW_chartVariablesAlgebra_of_isStdRg hS h7 hc hM]; exact le_localizationAtPw_of_isStdRg hS _ (CodimOne.CurvesInputs.chartVariables_mem_chartVariablesAlgebra c M v)

theorem _root_.Foliation.CodimOne.CurvesInputs.domLocB_chartPolynomialLocalization_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : IsLocalInNormBall S (S.chartPolynomialLocalization c M) := by
  rw [CodimOne.CurvesInputs.chartPolynomialLocalization_eq_ClW_chartVariablesAlgebra_of_isStdRg hS h7 hc hM]; exact isLocalInNormBall_localizationAtPw_of_isStdRg hS _

theorem _root_.Foliation.CodimOne.CurvesInputs.domLocB_chartResidueOmegaLocalization_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : IsLocalInNormBall S (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) := isLocalInNormBall_localizationAtPw_of_isStdRg hS _

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_chartResidueOmegaLocalization_of_mem_liftedChartResidueField_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) {x : E} (hx : x ∈ CodimOne.CurvesInputs.liftedChartResidueField hS h7 hc) : x ∈ CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM :=
  le_localizationAtPw_of_isStdRg hS _ (Algebra.subset_adjoin (Or.inl hx))

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_adjoin_up_of_mem_liftedChartResidueField_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {x : E}
    (hx : x ∈ CodimOne.CurvesInputs.liftedChartResidueField hS h7 hc) :
    x ∈ IntermediateField.adjoin (CodimOne.CurvesInputs.liftedRationalFunctionField S) (S.residueEvalInv '' (hc.isBaseChart.residueField_fg.choose : Set Ω)) := by
  obtain ⟨a, ha, rfl⟩ := hx
  have hk := hc.isBaseChart.residueField_fg.choose_spec
  have hKa : ∀ y ∈ IntermediateField.adjoin k (Set.range S.frame.residueCoord ∪ (hc.isBaseChart.residueField_fg.choose : Set Ω)),
      y ∈ algClosureInCompletion S.residueField := fun y hy => CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS h7 hc (by rw [hk]; exact hy)
  have ha' : a ∈ IntermediateField.adjoin k (Set.range S.frame.residueCoord ∪ (hc.isBaseChart.residueField_fg.choose : Set Ω)) := by
    rw [← hk]; exact ha
  clear ha
  induction ha' using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩ | hx
    · exact IntermediateField.algebraMap_mem _ (⟨CodimOne.CurvesInputs.transcendentalCoordLifts S j, CodimOne.CurvesInputs.transcendentalCoordLifts_mem_liftedRationalFunctionField j⟩ : CodimOne.CurvesInputs.liftedRationalFunctionField S)
    · exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
  | algebraMap r =>
    rw [CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS r]
    have := (IntermediateField.adjoin (CodimOne.CurvesInputs.liftedRationalFunctionField S) (S.residueEvalInv '' (hc.isBaseChart.residueField_fg.choose : Set Ω))).algebraMap_mem
      (algebraMap k (CodimOne.CurvesInputs.liftedRationalFunctionField S) r)
    rwa [← IsScalarTower.algebraMap_apply] at this
  | add x y hx hy ihx ihy =>
    rw [CodimOne.CurvesInputs.up_add_of_isStdRg hS (hKa x hx) (hKa y hy)]; exact add_mem ihx ihy
  | inv x hx ihx =>
    rw [CodimOne.CurvesInputs.up_inv_of_isStdRg hS (hKa x hx)]; exact inv_mem ihx
  | mul x y hx hy ihx ihy =>
    rw [CodimOne.CurvesInputs.up_mul_of_isStdRg hS (hKa x hx) (hKa y hy)]; exact mul_mem ihx ihy

theorem _root_.Foliation.CodimOne.CurvesInputs.finiteDimensional_liftedChartResidueField_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    FiniteDimensional (CodimOne.CurvesInputs.liftedRationalFunctionField S) (IntermediateField.extendScalars (CodimOne.CurvesInputs.liftedRationalFunctionField_le_liftedChartResidueField_of_isStdRg hS h7 hc)) := by
  have hk := hc.isBaseChart.residueField_fg.choose_spec
  haveI hfin : Finite (S.residueEvalInv '' (hc.isBaseChart.residueField_fg.choose : Set Ω)) :=
    ((Finset.finite_toSet _).image _).to_subtype
  have hint : ∀ x ∈ S.residueEvalInv '' (hc.isBaseChart.residueField_fg.choose : Set Ω), IsIntegral (CodimOne.CurvesInputs.liftedRationalFunctionField S) x := by
    rintro _ ⟨s, hs, rfl⟩
    refine CodimOne.CurvesInputs.isIntegral_liftedRationalFunctionField_of_mem_liftedChartResidueField_of_isStdRg hS h7 hc ⟨s, ?_, rfl⟩
    rw [hk]; exact IntermediateField.subset_adjoin _ _ (Or.inr hs)
  haveI := IntermediateField.finiteDimensional_adjoin hint
  have hle : IntermediateField.extendScalars (CodimOne.CurvesInputs.liftedRationalFunctionField_le_liftedChartResidueField_of_isStdRg hS h7 hc) ≤
      IntermediateField.adjoin (CodimOne.CurvesInputs.liftedRationalFunctionField S) (S.residueEvalInv '' (hc.isBaseChart.residueField_fg.choose : Set Ω)) := fun x hx =>
    CodimOne.CurvesInputs.mem_adjoin_up_of_mem_liftedChartResidueField_of_isStdRg hS h7 hc ((IntermediateField.mem_extendScalars _).1 hx)
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem _root_.Foliation.CodimOne.CurvesInputs.essentiallyEtale_chartResidueOmegaLocalization_of_isStdRg (hS : S.IsStandardRings) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    @EssentiallyEtale (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) _ _
      (Subalgebra.inclusion (CodimOne.CurvesInputs.chartPolynomialLocalization_le_chartResidueOmegaLocalization_of_isStdRg hS h7 hc hM)).toRingHom.toAlgebra := by
  classical
  haveI : CharZero k := hS.charZero
  obtain ⟨hdom, hic, hreg, -, -⟩ := CodimOne.CurvesInputs.chartPolynomialLocalization_isRegularLocalDomain_of_isStdRg hS hL1 h7 hReg hc hM
  haveI := hdom; haveI := hic; haveI := hreg
  let KF := IntermediateField.extendScalars (CodimOne.CurvesInputs.liftedRationalFunctionField_le_liftedChartResidueField_of_isStdRg hS h7 hc)
  let fP : CodimOne.CurvesInputs.liftedRationalFunctionField S →+* S.chartPolynomialLocalization c M :=
    { toFun := fun a => ⟨a, CodimOne.CurvesInputs.mem_chartPolynomialLocalization_of_mem_liftedRationalFunctionField_of_isStdRg hS h7 hc hM a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI iFP : Algebra (CodimOne.CurvesInputs.liftedRationalFunctionField S) (S.chartPolynomialLocalization c M) := fP.toAlgebra
  letI iPC : Algebra (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) :=
    (Subalgebra.inclusion (CodimOne.CurvesInputs.chartPolynomialLocalization_le_chartResidueOmegaLocalization_of_isStdRg hS h7 hc hM)).toRingHom.toAlgebra
  letI iFC : Algebra (CodimOne.CurvesInputs.liftedRationalFunctionField S) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) :=
    ((algebraMap (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM)).comp (algebraMap (CodimOne.CurvesInputs.liftedRationalFunctionField S) (S.chartPolynomialLocalization c M))).toAlgebra
  have tFPC : IsScalarTower (CodimOne.CurvesInputs.liftedRationalFunctionField S) (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero (CodimOne.CurvesInputs.liftedRationalFunctionField S) := charZero_of_injective_algebraMap (algebraMap k (CodimOne.CurvesInputs.liftedRationalFunctionField S)).injective
  haveI : FiniteDimensional (CodimOne.CurvesInputs.liftedRationalFunctionField S) KF := CodimOne.CurvesInputs.finiteDimensional_liftedChartResidueField_of_isStdRg hS h7 hc
  haveI : Algebra.IsSeparable (CodimOne.CurvesInputs.liftedRationalFunctionField S) KF := Algebra.IsSeparable.of_integral _ _
  haveI : Algebra.FormallyUnramified (CodimOne.CurvesInputs.liftedRationalFunctionField S) KF := Algebra.FormallyUnramified.of_isSeparable _ _
  let g : KF →ₐ[CodimOne.CurvesInputs.liftedRationalFunctionField S] CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM :=
    { toFun := fun x => ⟨x, CodimOne.CurvesInputs.mem_chartResidueOmegaLocalization_of_mem_liftedChartResidueField_of_isStdRg hS h7 hc hM ((IntermediateField.mem_extendScalars _).1 x.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let φ : S.chartPolynomialLocalization c M ⊗[CodimOne.CurvesInputs.liftedRationalFunctionField S] KF →ₐ[S.chartPolynomialLocalization c M] CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM :=
    Algebra.TensorProduct.lift (Algebra.ofId (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM)) g (fun _ _ => Commute.all _ _)
  have hB0 := adjoin_le_Oc_of_subset_of_isStdRg hS (CodimOne.CurvesInputs.chartResidueOmegaGenerators_subset_Oc_of_isStdRg hS h7 hc hM)
  have hrange : ∀ (a : E) (ha : a ∈ Algebra.adjoin k (CodimOne.CurvesInputs.chartResidueOmegaGenerators hS h7 hc M)),
      (⟨a, le_localizationAtPw_of_isStdRg hS hB0 ha⟩ : CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) ∈ φ.range := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨v, rfl⟩
      · refine (AlgHom.mem_range φ).2 ⟨1 ⊗ₜ ⟨x, (IntermediateField.mem_extendScalars _).2 hx⟩, ?_⟩
        rw [Algebra.TensorProduct.lift_tmul, _root_.map_one, one_mul]
        rfl
      · refine (AlgHom.mem_range φ).2 ⟨⟨CodimOne.CurvesInputs.chartVariables S c M v, CodimOne.CurvesInputs.chartVariables_mem_chartPolynomialLocalization_of_isStdRg hS h7 hc hM v⟩ ⊗ₜ 1, ?_⟩
        rw [Algebra.TensorProduct.lift_tmul, _root_.map_one, mul_one]
        rfl
    | algebraMap r =>
      have := φ.range.algebraMap_mem (algebraMap k (S.chartPolynomialLocalization c M) r)
      exact this
    | add x y hx hy ihx ihy => exact φ.range.add_mem ihx ihy
    | mul x y hx hy ihx ihy => exact φ.range.mul_mem ihx ihy
  let B := φ.range
  have hCO : ∀ z : CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM, (z : E) ∈ S.valuationRingPreimage := fun z => localizationAtPw_le_Oc_of_isStdRg hS hB0 z.2
  let Msub : Submonoid B :=
    { carrier := {b | ((b : CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) : E) ∉ S.positiveValuationSet}
      one_mem' := by
        show ((1 : E)) ∉ S.positiveValuationSet
        intro h
        have h' : ‖S.residueEval 1‖ < 1 := h
        rw [ev_one_of_isStdRg hS, norm_one] at h'
        exact lt_irrefl _ h'
      mul_mem' := fun {a b} ha hb => mul_not_mem_Pw_of_isStdRg hS (hCO a) (hCO b) ha hb }
  have hloc : IsLocalization Msub (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) := by
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · exact (isUnit_iff_norm_ev_eq_one_of_isStdRg hS (CodimOne.CurvesInputs.domLocB_chartResidueOmegaLocalization_of_isStdRg hS h7 hc hM) _).2 (norm_ev_eq_one_of_not_mem_Pw_of_isStdRg hS (hCO _) y.2)
    · obtain ⟨a, ha, s, hs, hsP, hz⟩ := z.2
      refine ⟨(⟨_, hrange a ha⟩, ⟨⟨_, hrange s hs⟩, hsP⟩), Subtype.ext ?_⟩
      show (z : E) * s = a
      rw [hz, div_mul_cancel₀ _ (ne_zero_of_not_mem_Pw_of_isStdRg hS hsP)]
    · have : x = y := Subtype.ext hxy
      rw [this]
  haveI := hloc
  have : Algebra.FormallyUnramified B (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) := Algebra.FormallyUnramified.of_isLocalization Msub
  have : Algebra.EssFiniteType B (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) := Algebra.EssFiniteType.of_isLocalization _ Msub
  have : Algebra.FormallyUnramified (S.chartPolynomialLocalization c M) B :=
    Algebra.FormallyUnramified.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have : Algebra.EssFiniteType (S.chartPolynomialLocalization c M) B :=
    Algebra.EssFiniteType.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hU : Algebra.FormallyUnramified (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) :=
    Algebra.FormallyUnramified.comp (S.chartPolynomialLocalization c M) B (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM)
  have hE : Algebra.EssFiniteType (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) :=
    Algebra.EssFiniteType.comp (S.chartPolynomialLocalization c M) B (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM)
  haveI : IsLocalRing (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) := isLocalRing_of_isLocalInNormBall_of_isStdRg hS (CodimOne.CurvesInputs.domLocB_chartResidueOmegaLocalization_of_isStdRg hS h7 hc hM)
  have hinj : Function.Injective (algebraMap (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM)) := Subalgebra.inclusion_injective _
  have hlh : IsLocalHom (algebraMap (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM)) :=
    ⟨fun p hp => (isUnit_iff_norm_ev_eq_one_of_isStdRg hS (CodimOne.CurvesInputs.domLocB_chartPolynomialLocalization_of_isStdRg hS h7 hc hM) p).2
      ((isUnit_iff_norm_ev_eq_one_of_isStdRg hS (CodimOne.CurvesInputs.domLocB_chartResidueOmegaLocalization_of_isStdRg hS h7 hc hM) _).1 hp)⟩
  exact unramifiedOverNormalIsEssentiallyEtale (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) hinj hlh hE hU

theorem _root_.Foliation.CodimOne.CurvesInputs.isIntegrallyClosed_chartResidueOmegaLocalization_of_isStdRg (hS : S.IsStandardRings) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : IsIntegrallyClosed (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) := by
  obtain ⟨hdom, hic, hreg, -, -⟩ := CodimOne.CurvesInputs.chartPolynomialLocalization_isRegularLocalDomain_of_isStdRg hS hL1 h7 hReg hc hM
  haveI := hdom; haveI := hic; haveI := hreg
  letI iPC : Algebra (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) :=
    (Subalgebra.inclusion (CodimOne.CurvesInputs.chartPolynomialLocalization_le_chartResidueOmegaLocalization_of_isStdRg hS h7 hc hM)).toRingHom.toAlgebra
  exact essentiallyEtaleOverNormalIsNormal (S.chartPolynomialLocalization c M) (CodimOne.CurvesInputs.chartResidueOmegaLocalization hS h7 hc hM) (CodimOne.CurvesInputs.essentiallyEtale_chartResidueOmegaLocalization_of_isStdRg hS hL1 h7 hReg hc hM)

end Foliation.Curves.LocalToGlobal
