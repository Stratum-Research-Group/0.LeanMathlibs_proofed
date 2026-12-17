import Foliation.Curves.LocalToGlobal.DimensionFormulaLocalization

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting IsLocalRing Cardinal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem tLift_mem_K (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (j : Fin S.frame.residueTrdeg) : tLift S j ∈ S.functionField := by
  have : tLift S j = S.residueCoordLift (.inr (.inl j)) := Foliation.Curves.LocalToGlobal.residueEvalInv_residueCoord hS h1 (.inr (.inl j))
  rw [this]; exact Foliation.Curves.LocalToGlobal.mem_functionField_of_mem_liftField hS h1 (Foliation.Curves.LocalToGlobal.residueCoordLift_mem_liftField _)

theorem mem_K_of_mem_tLiftField (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {a : E} (ha : a ∈ tLiftField S) : a ∈ S.functionField := by
  have : tLiftField S ≤ S.functionField.restrictScalars k := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨j, rfl⟩; exact tLift_mem_K hS h1 j)
  exact this ha

theorem up_chartU_mem_Ktil (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    S.residueEvalInv (c.normalizedCoord p) ∈ S.kummerExtension c := by
  have hy : S.extendedTower.elemAt p ∈ algClosureInCompletion S.residueField :=
    Foliation.Curves.LocalToGlobal.mem_algClosureInCompletion_of_mem_residueField (Foliation.Curves.LocalToGlobal.residueCoord_mem_residueField hS h1 (.inr (.inr p)))
  have ha := Foliation.Curves.LocalToGlobal.towerChart_center_mem_algClosureInCompletion hS h1 hc p
  have hρ : c.radius p ∈ divisibleValueGroup S.residueField := lat_subset_divisibleValueGroup hc _ (hc.radius_mem_lattice p)
  have hx : S.frame.valuePow (c.radius p) ∈ algClosureInCompletion S.residueField := (isMonomialFrame_Fr hS).valuePow_mem _ hρ
  have hx0 : S.frame.valuePow (c.radius p) ≠ 0 := (isMonomialFrame_Fr hS).valuePow_ne_zero _ hρ
  have e : S.residueEvalInv (c.normalizedCoord p) = (S.residueEvalInv (S.extendedTower.elemAt p) - S.residueEvalInv (c.center p)) / S.liftedMonomial (c.radius p) := by
    rw [TowerChart.normalizedCoord, up_div_of_isStandard hS ((algClosureInCompletion S.residueField).sub_mem hy ha) hx hx0, LiftAlgebra.up_sub h1 hS hy ha]
    rfl
  rw [e]
  refine div_mem (sub_mem ?_ (liftedCentre_mem_kummerExtension hS h1 hc p))
    (x_mem_kummerExtension_of_mem_Lat hS h1 hc (hc.radius_mem_lattice p))
  have : S.residueEvalInv (S.extendedTower.elemAt p) = S.residueCoordLift (.inr (.inr p)) := Foliation.Curves.LocalToGlobal.residueEvalInv_residueCoord hS h1 (.inr (.inr p))
  rw [this]
  exact mem_kummerExtension_of_mem_baseField c (Foliation.Curves.LocalToGlobal.mem_functionField_of_mem_liftField hS h1 (Foliation.Curves.LocalToGlobal.residueCoordLift_mem_liftField _))

theorem chartVars_mem_Ktil (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ c.lattice) (v : ChartVarIndex S) : chartVars S c M v ∈ S.kummerExtension c := by
  rcases v with i | p | i
  · exact chartMonomialCoord_mem_kummerExtension c i
  · exact up_chartU_mem_Ktil hS h1 hc p
  · exact omega_mem_kummerExtension hS h1 hc hM i

theorem mem_Ktil_of_mem_chartVarsAevalRange (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ c.lattice) {x : E} (hx : x ∈ chartVarsAevalRange S c M) : x ∈ S.kummerExtension c := by
  obtain ⟨p, rfl⟩ := hx
  change chartVarsAeval S c M p ∈ S.kummerExtension c
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : chartVarsAeval S c M (MvPolynomial.C a) = (a : E) := by simp [chartVarsAeval]
    rw [this]; exact mem_kummerExtension_of_mem_baseField c (mem_K_of_mem_tLiftField hS h1 a.2)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rw [chartVarsAeval, MvPolynomial.aeval_X]
    exact chartVars_mem_Ktil hS h1 hc hM v

theorem mem_Ktil_of_mem_chartPolynomialLocalization (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) {x : E} (hx : x ∈ S.chartPolynomialLocalization c M) :
    x ∈ S.kummerExtension c := by
  rw [chartPolynomialLocalization_eq_localizationAtPw hS h7 hc (fun i => (hM i).1)] at hx
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hx
  exact div_mem (mem_Ktil_of_mem_chartVarsAevalRange hS h1 hc (fun i => (hM i).2) ha) (mem_Ktil_of_mem_chartVarsAevalRange hS h1 hc (fun i => (hM i).2) hb)

theorem isTranscendenceBasis_chartVars_tLift (hS : S.IsStandard) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : IsTranscendenceBasis k (Sum.elim (chartVars S c M) (tLift S)) := by
  have hind := algebraicIndependent_chartVars_tLift hS hL1 h7 hReg hc hM
  refine hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
  have hle := trdeg_E_le_e_add_card hS h1
  have hcard : Fintype.card (ChartVarIndex S ⊕ Fin S.frame.residueTrdeg) = S.dim + Fintype.card S.CoordIndex := by
    simp only [Fintype.card_sum, Fintype.card_fin, ChartVarIndex, CoordIndex]
    ring
  calc Cardinal.lift.{0} (Algebra.trdeg k E) ≤ Cardinal.lift.{0} ((S.dim + Fintype.card S.CoordIndex : ℕ) : Cardinal.{u}) :=
        Cardinal.lift_le.2 hle
    _ = Cardinal.lift.{u} #(ChartVarIndex S ⊕ Fin S.frame.residueTrdeg) := by
        rw [Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast, hcard]

theorem adjoin_chartPolynomialLocalization_subset_Ktil_and_isAlgebraic (hS : S.IsStandard) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) :
    ((IntermediateField.adjoin k (S.chartPolynomialLocalization c M : Set E) : Set E) ⊆ S.kummerExtension c ∧
      ∀ z ∈ S.kummerExtension c, IsAlgebraic (IntermediateField.adjoin k (S.chartPolynomialLocalization c M : Set E)) z) := by
  refine ⟨fun x hx => ?_, fun z _ => ?_⟩
  · have hle : IntermediateField.adjoin k (S.chartPolynomialLocalization c M : Set E) ≤ (S.kummerExtension c).restrictScalars k :=
      IntermediateField.adjoin_le_iff.2 (fun y hy => mem_Ktil_of_mem_chartPolynomialLocalization hS h1 h7 hc hM hy)
    exact hle hx
  · have hB := isTranscendenceBasis_chartVars_tLift hS hL1 h1 h7 hReg hc (fun i => (hM i).1)
    haveI := hB.isAlgebraic
    have h0 : IsAlgebraic (Algebra.adjoin k (Set.range (Sum.elim (chartVars S c M) (tLift S)))) z :=
      Algebra.IsAlgebraic.isAlgebraic z
    have hsub : Algebra.adjoin k (Set.range (Sum.elim (chartVars S c M) (tLift S))) ≤
        (IntermediateField.adjoin k (S.chartPolynomialLocalization c M : Set E)).toSubalgebra := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨v | j, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ (chartVars_mem_chartPolynomialLocalization hS h7 hc (fun i => (hM i).1) v)
      · exact IntermediateField.subset_adjoin _ _ (mem_chartPolynomialLocalization_of_mem_tLiftField hS h7 hc (fun i => (hM i).1) (tLift_mem_tLiftField j))
    exact h0.tower_top_of_subalgebra_le hsub

end Foliation.Curves.LocalToGlobal
