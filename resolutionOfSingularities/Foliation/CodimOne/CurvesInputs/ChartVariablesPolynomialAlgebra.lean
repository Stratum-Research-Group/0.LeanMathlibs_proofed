import Foliation.CodimOne.CurvesInputs.LiftedRationalFunctionField
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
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

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

abbrev _root_.Foliation.CodimOne.CurvesInputs.ChartVariableIndex (S : StrictHenselianSetting k Ω E) := Fin S.frame.valueRank ⊕ S.extendedTower.Index ⊕ Fin S.dim

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.chartVariables (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : CodimOne.CurvesInputs.ChartVariableIndex S → E
  | .inl i => S.chartMonomialCoord c i
  | .inr (.inl p) => S.residueEvalInv (c.normalizedCoord p)
  | .inr (.inr i) => S.scaledParam M i

def _root_.Foliation.CodimOne.CurvesInputs.chartVariableReindex (S : StrictHenselianSetting k Ω E) : CodimOne.CurvesInputs.ChartVariableIndex S ⊕ Fin S.frame.residueTrdeg → Fin S.dim ⊕ (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index)
  | .inl (.inl i) => .inr (.inl i)
  | .inl (.inr (.inl p)) => .inr (.inr (.inr p))
  | .inl (.inr (.inr i)) => .inl i
  | .inr j => .inr (.inr (.inl j))

theorem _root_.Foliation.CodimOne.CurvesInputs.chartVariableReindex_injective (S : StrictHenselianSetting k Ω E) : Function.Injective (CodimOne.CurvesInputs.chartVariableReindex S) := by
  rintro ((i | p | i) | j) ((i' | p' | i') | j') h <;> simp_all [CodimOne.CurvesInputs.chartVariableReindex]

theorem _root_.Foliation.CodimOne.CurvesInputs.algebraicIndependent_chartVariables_transcendentalCoordLifts_of_isStdRg (hS : S.IsStandardRings) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    AlgebraicIndependent k (Sum.elim (CodimOne.CurvesInputs.chartVariables S c M) (CodimOne.CurvesInputs.transcendentalCoordLifts S)) := by
  have h := (CodimOne.CurvesInputs.algebraicIndependent_omega_up_chartCoordinates_of_isStdRg hS hL1 h7 hReg hc hM).comp (CodimOne.CurvesInputs.chartVariableReindex S) (CodimOne.CurvesInputs.chartVariableReindex_injective S)
  have e : (Sum.elim (S.scaledParam M) (fun e => S.residueEvalInv (c.coord e))) ∘ CodimOne.CurvesInputs.chartVariableReindex S = Sum.elim (CodimOne.CurvesInputs.chartVariables S c M) (CodimOne.CurvesInputs.transcendentalCoordLifts S) := by
    funext v
    rcases v with ((i | p | i) | j) <;> rfl
  rwa [e] at h

open scoped IntermediateField.algebraAdjoinAdjoin in

theorem _root_.Foliation.CodimOne.CurvesInputs.algebraicIndependent_chartVariables_over_liftedRationalFunctionField_of_isStdRg (hS : S.IsStandardRings) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    AlgebraicIndependent (CodimOne.CurvesInputs.liftedRationalFunctionField S) (CodimOne.CurvesInputs.chartVariables S c M) := by
  have h := (AlgebraicIndependent.sumElim_iff.1 (CodimOne.CurvesInputs.algebraicIndependent_chartVariables_transcendentalCoordLifts_of_isStdRg hS hL1 h7 hReg hc hM)).2
  exact IntermediateField.algebraicIndependent_adjoin_iff.2 h

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.chartVariablesAeval (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) :
    MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S) →ₐ[CodimOne.CurvesInputs.liftedRationalFunctionField S] E := MvPolynomial.aeval (CodimOne.CurvesInputs.chartVariables S c M)

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.chartVariablesAlgebra (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Subalgebra k E :=
  (CodimOne.CurvesInputs.chartVariablesAeval S c M).range.restrictScalars k

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_chartVariablesAlgebra {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ} {x : E} :
    x ∈ CodimOne.CurvesInputs.chartVariablesAlgebra S c M ↔ ∃ p, CodimOne.CurvesInputs.chartVariablesAeval S c M p = x := Iff.rfl

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.chartPolynomialBase (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Subalgebra k E :=
  Algebra.adjoin k (S.residueEvalInv '' (IntermediateField.adjoin k (Set.range S.frame.residueCoord) : Set Ω) ∪ S.chartCoords c M)

theorem _root_.Foliation.CodimOne.CurvesInputs.chartPolynomialLocalization_eq_localizationAt_chartPolynomialBase (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : S.chartPolynomialLocalization c M = localizationAt (CodimOne.CurvesInputs.chartPolynomialBase S c M) S.positiveValuationSet := rfl

theorem _root_.Foliation.CodimOne.CurvesInputs.transcendentalCoordLifts_mem_liftedRationalFunctionField (j : Fin S.frame.residueTrdeg) : CodimOne.CurvesInputs.transcendentalCoordLifts S j ∈ CodimOne.CurvesInputs.liftedRationalFunctionField S := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.chartVariables_mem_chartVariablesAlgebra (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (v : CodimOne.CurvesInputs.ChartVariableIndex S) : CodimOne.CurvesInputs.chartVariables S c M v ∈ CodimOne.CurvesInputs.chartVariablesAlgebra S c M :=
  ⟨MvPolynomial.X v, MvPolynomial.aeval_X _ _⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_chartVariablesAlgebra_of_mem_liftedRationalFunctionField (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) {a : E} (ha : a ∈ CodimOne.CurvesInputs.liftedRationalFunctionField S) : a ∈ CodimOne.CurvesInputs.chartVariablesAlgebra S c M :=
  ⟨MvPolynomial.C ⟨a, ha⟩, by simp [CodimOne.CurvesInputs.chartVariablesAeval]⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.chartVariablesAlgebra_eq_chartPolynomialBase_of_isStdRg (hS : S.IsStandardRings) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : CodimOne.CurvesInputs.chartVariablesAlgebra S c M = CodimOne.CurvesInputs.chartPolynomialBase S c M := by
  apply le_antisymm
  · rintro x ⟨p, rfl⟩
    change CodimOne.CurvesInputs.chartVariablesAeval S c M p ∈ CodimOne.CurvesInputs.chartPolynomialBase S c M
    induction p using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨z, hz, hza⟩ := CodimOne.CurvesInputs.exists_up_eq_of_mem_liftedRationalFunctionField_of_isStdRg hS a.2
      have : CodimOne.CurvesInputs.chartVariablesAeval S c M (MvPolynomial.C a) = (a : E) := by simp [CodimOne.CurvesInputs.chartVariablesAeval]
      rw [this, ← hza]
      exact Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩)
    | add p q hp hq => rw [map_add]; exact (CodimOne.CurvesInputs.chartPolynomialBase S c M).add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]
      refine (CodimOne.CurvesInputs.chartPolynomialBase S c M).mul_mem hp ?_
      rw [CodimOne.CurvesInputs.chartVariablesAeval, MvPolynomial.aeval_X]
      refine Algebra.subset_adjoin (Or.inr ?_)
      rcases v with i | p | i
      · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
      · exact Or.inl (Or.inr ⟨p, rfl⟩)
      · exact Or.inr ⟨i, rfl⟩
  · refine Algebra.adjoin_le ?_
    rintro x (⟨z, hz, rfl⟩ | (((⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨p, rfl⟩) | ⟨i, rfl⟩))
    · exact CodimOne.CurvesInputs.mem_chartVariablesAlgebra_of_mem_liftedRationalFunctionField c M (CodimOne.CurvesInputs.up_mem_liftedRationalFunctionField_of_isStdRg hS hz)
    · exact CodimOne.CurvesInputs.mem_chartVariablesAlgebra_of_mem_liftedRationalFunctionField c M (CodimOne.CurvesInputs.transcendentalCoordLifts_mem_liftedRationalFunctionField j)
    · exact CodimOne.CurvesInputs.chartVariables_mem_chartVariablesAlgebra c M (.inl i)
    · exact CodimOne.CurvesInputs.chartVariables_mem_chartVariablesAlgebra c M (.inr (.inl p))
    · exact CodimOne.CurvesInputs.chartVariables_mem_chartVariablesAlgebra c M (.inr (.inr i))

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_Oc_of_mem_liftedRationalFunctionField_of_isStdRg (hS : S.IsStandardRings) {a : E} (ha : a ∈ CodimOne.CurvesInputs.liftedRationalFunctionField S) : a ∈ S.valuationRingPreimage := by
  refine (mem_Oc_iff_of_isStdRg hS).2 ⟨(CodimOne.CurvesInputs.liftedRationalFunctionField_le_FTaField_of_isStdRg hS ha).1, ?_⟩
  by_cases h0 : a = 0
  · rw [h0, ev_zero_of_isStdRg hS, norm_zero]; exact zero_le_one
  · rw [CodimOne.CurvesInputs.norm_ev_eq_one_of_mem_liftedRationalFunctionField_of_isStdRg hS ha h0]

theorem _root_.Foliation.CodimOne.CurvesInputs.chartMonomialCoord_mem_liftFieldAlgClosure_and_ev_chartMonomialCoord_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (i : Fin S.frame.valueRank) :
    S.chartMonomialCoord c i ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.chartMonomialCoord c i) = c.monomial i :=
  up_mem_liftFieldAlgClosure_and_ev_up_of_isStdRg hS (CodimOne.CurvesInputs.chart_coord_mem_Ka_of_chartRingsRegularHenselisation_of_isStdRg hS h7 hc (.inl i))

theorem _root_.Foliation.CodimOne.CurvesInputs.up_u_mem_liftFieldAlgClosure_and_ev_up_u_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    S.residueEvalInv (c.normalizedCoord p) ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv (c.normalizedCoord p)) = c.normalizedCoord p :=
  up_mem_liftFieldAlgClosure_and_ev_up_of_isStdRg hS (CodimOne.CurvesInputs.chart_coord_mem_Ka_of_chartRingsRegularHenselisation_of_isStdRg hS h7 hc (.inr (.inr p)))

theorem _root_.Foliation.CodimOne.CurvesInputs.chartVariables_mem_Osh_and_norm_ev_lt_one_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (v : CodimOne.CurvesInputs.ChartVariableIndex S) : CodimOne.CurvesInputs.chartVariables S c M v ∈ S.strictHenselization ∧ ‖S.residueEval (CodimOne.CurvesInputs.chartVariables S c M v)‖ < 1 := by
  rcases v with i | p | i
  · obtain ⟨h1, h2⟩ := CodimOne.CurvesInputs.chartMonomialCoord_mem_liftFieldAlgClosure_and_ev_chartMonomialCoord_of_isStdRg hS h7 hc i
    exact ⟨h1.1, by show ‖S.residueEval (S.chartMonomialCoord c i)‖ < 1; rw [h2]; exact c.norm_xp_lt (isMonomialFrame_of_isStdRg hS) hc.isBaseChart i⟩
  · obtain ⟨h1, h2⟩ := CodimOne.CurvesInputs.up_u_mem_liftFieldAlgClosure_and_ev_up_u_of_isStdRg hS h7 hc p
    exact ⟨h1.1, by show ‖S.residueEval (S.residueEvalInv (c.normalizedCoord p))‖ < 1; rw [h2]; exact c.norm_u_lt_one (isMonomialFrame_of_isStdRg hS) hc p⟩
  · exact ⟨omega_mem_Osh_of_isStdRg hS hM i, by
      show ‖S.residueEval (S.scaledParam M i)‖ < 1; rw [ev_omega_eq_zero_of_isStdRg hS hM, norm_zero]; exact zero_lt_one⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : CodimOne.CurvesInputs.chartVariablesAlgebra S c M ≤ S.valuationRingPreimage := by
  rintro x ⟨p, rfl⟩
  change CodimOne.CurvesInputs.chartVariablesAeval S c M p ∈ S.valuationRingPreimage
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : CodimOne.CurvesInputs.chartVariablesAeval S c M (MvPolynomial.C a) = (a : E) := by simp [CodimOne.CurvesInputs.chartVariablesAeval]
    rw [this]; exact CodimOne.CurvesInputs.mem_Oc_of_mem_liftedRationalFunctionField_of_isStdRg hS a.2
  | add p q hp hq => rw [map_add]; exact S.valuationRingPreimage.add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul]
    refine S.valuationRingPreimage.mul_mem hp ?_
    rw [CodimOne.CurvesInputs.chartVariablesAeval, MvPolynomial.aeval_X]
    exact (mem_Oc_iff_of_isStdRg hS).2 ⟨(CodimOne.CurvesInputs.chartVariables_mem_Osh_and_norm_ev_lt_one_of_isStdRg hS h7 hc hM v).1, (CodimOne.CurvesInputs.chartVariables_mem_Osh_and_norm_ev_lt_one_of_isStdRg hS h7 hc hM v).2.le⟩

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.chartVariablesAevalToAlgebra (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) :
    MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S) →+* CodimOne.CurvesInputs.chartVariablesAlgebra S c M where
  toFun p := ⟨CodimOne.CurvesInputs.chartVariablesAeval S c M p, p, rfl⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' p q := Subtype.ext (map_mul _ p q)
  map_zero' := Subtype.ext (map_zero _)
  map_add' p q := Subtype.ext (map_add _ p q)

@[simp] theorem _root_.Foliation.CodimOne.CurvesInputs.coe_chartVariablesAevalToAlgebra (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (p : MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S)) :
    ((CodimOne.CurvesInputs.chartVariablesAevalToAlgebra S c M p : CodimOne.CurvesInputs.chartVariablesAlgebra S c M) : E) = CodimOne.CurvesInputs.chartVariablesAeval S c M p := rfl

theorem _root_.Foliation.CodimOne.CurvesInputs.norm_ev_chartVariablesAeval_lt_one_of_constantCoeff_eq_zero_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) {p : MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S)}
    (hp : MvPolynomial.constantCoeff p = 0) : ‖S.residueEval (CodimOne.CurvesInputs.chartVariablesAeval S c M p)‖ < 1 := by
  have hker : p ∈ Ideal.span (Set.range (MvPolynomial.X : CodimOne.CurvesInputs.ChartVariableIndex S → MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S))) := by
    rw [← ker_constantCoeff_eq_span_X]; exact hp
  have hmap : CodimOne.CurvesInputs.chartVariablesAevalToAlgebra S c M p ∈ Ideal.span ((CodimOne.CurvesInputs.chartVariablesAevalToAlgebra S c M) '' Set.range MvPolynomial.X) := by
    rw [← Ideal.map_span]; exact Ideal.mem_map_of_mem _ hker
  have := norm_ev_lt_one_of_mem_span_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM) (G := (CodimOne.CurvesInputs.chartVariablesAevalToAlgebra S c M) '' Set.range MvPolynomial.X)
    (by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      show ‖S.residueEval (CodimOne.CurvesInputs.chartVariablesAeval S c M (MvPolynomial.X v))‖ < 1
      rw [CodimOne.CurvesInputs.chartVariablesAeval, MvPolynomial.aeval_X]; exact (CodimOne.CurvesInputs.chartVariables_mem_Osh_and_norm_ev_lt_one_of_isStdRg hS h7 hc hM v).2) hmap
  exact this

theorem _root_.Foliation.CodimOne.CurvesInputs.chartVariablesAeval_mem_Pw_iff_constantCoeff_eq_zero_of_isStdRg (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p : MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S)) :
    CodimOne.CurvesInputs.chartVariablesAeval S c M p ∈ S.positiveValuationSet ↔ MvPolynomial.constantCoeff p = 0 := by
  set a : CodimOne.CurvesInputs.liftedRationalFunctionField S := MvPolynomial.constantCoeff p
  have hq : MvPolynomial.constantCoeff (p - MvPolynomial.C a) = 0 := by simp [a]
  have h1 := CodimOne.CurvesInputs.norm_ev_chartVariablesAeval_lt_one_of_constantCoeff_eq_zero_of_isStdRg hS h7 hc hM hq
  have hO : ∀ q, CodimOne.CurvesInputs.chartVariablesAeval S c M q ∈ S.strictHenselization := fun q => oc_le_strictHensel_of_isStdRg hS (CodimOne.CurvesInputs.chartVariablesAlgebra_le_Oc_of_isStdRg hS h7 hc hM ⟨q, rfl⟩)
  have hsplit : S.residueEval (CodimOne.CurvesInputs.chartVariablesAeval S c M p) = S.residueEval (CodimOne.CurvesInputs.chartVariablesAeval S c M (p - MvPolynomial.C a)) + S.residueEval (a : E) := by
    have e1 : CodimOne.CurvesInputs.chartVariablesAeval S c M p = CodimOne.CurvesInputs.chartVariablesAeval S c M (p - MvPolynomial.C a) + (a : E) := by
      rw [map_sub]; simp [CodimOne.CurvesInputs.chartVariablesAeval]
    rw [e1, hS.residueEval_add _ (hO _) _ (oc_le_strictHensel_of_isStdRg hS (CodimOne.CurvesInputs.mem_Oc_of_mem_liftedRationalFunctionField_of_isStdRg hS a.2))]
  constructor
  · intro hP
    by_contra ha0
    have ha0' : (a : E) ≠ 0 := fun h => ha0 (Subtype.ext h)
    have hn1 := CodimOne.CurvesInputs.norm_ev_eq_one_of_mem_liftedRationalFunctionField_of_isStdRg hS a.2 ha0'
    have hP' : ‖S.residueEval (CodimOne.CurvesInputs.chartVariablesAeval S c M p)‖ < 1 := hP
    have : ‖S.residueEval (a : E)‖ ≤ max ‖S.residueEval (CodimOne.CurvesInputs.chartVariablesAeval S c M p)‖ ‖S.residueEval (CodimOne.CurvesInputs.chartVariablesAeval S c M (p - MvPolynomial.C a))‖ := by
      have e2 : S.residueEval (a : E) = S.residueEval (CodimOne.CurvesInputs.chartVariablesAeval S c M p) + -S.residueEval (CodimOne.CurvesInputs.chartVariablesAeval S c M (p - MvPolynomial.C a)) := by
        rw [hsplit]; ring
      rw [e2]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg]
    rw [hn1] at this
    exact absurd this (not_le.2 (max_lt hP' h1))
  · intro ha0
    have ha : (a : E) = 0 := by rw [show a = 0 from ha0]; rfl
    show ‖S.residueEval (CodimOne.CurvesInputs.chartVariablesAeval S c M p)‖ < 1
    rw [hsplit, ha, ev_zero_of_isStdRg hS, add_zero]
    exact h1

end Foliation.Curves.LocalToGlobal
