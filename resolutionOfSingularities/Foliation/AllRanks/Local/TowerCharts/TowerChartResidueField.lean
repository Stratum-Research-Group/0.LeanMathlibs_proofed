import Foliation.AllRanks.Local.TowerCharts.TowerChartCondQ
import Foliation.AllRanks.Local.TowerCharts.TowerChartRationalPieces
import Foliation.Curves.LocalToGlobal.RegularSystemOfParametersIndependent

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers GradedData RuleLists TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E} {c : TowerChart S.frame S.extendedTower}

noncomputable def preimageUpField (S : StrictHenselianSetting k Ω E) (hS : S.IsStandardRings) (W : IntermediateField k E) : IntermediateField k Ω where
  carrier := {a | a ∈ algClosureInCompletion S.residueField ∧ S.residueEvalInv a ∈ W}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨(algClosureInCompletion S.residueField).mul_mem ha hb, by rw [CodimOne.CurvesInputs.up_mul_of_isStdRg hS ha hb]; exact W.mul_mem ha' hb'⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨(algClosureInCompletion S.residueField).add_mem ha hb, by rw [CodimOne.CurvesInputs.up_add_of_isStdRg hS ha hb]; exact W.add_mem ha' hb'⟩
  algebraMap_mem' r := ⟨(algClosureInCompletion S.residueField).algebraMap_mem r, by rw [CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS r]; exact W.algebraMap_mem r⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨(algClosureInCompletion S.residueField).inv_mem ha, by rw [CodimOne.CurvesInputs.up_inv_of_isStdRg hS ha]; exact W.inv_mem ha'⟩

theorem lt_eq_tE_rg (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) : S.transcendentalCoordLift = CodimOne.CurvesInputs.transcendentalCoordLifts S :=
  funext fun j => (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_residueCoord_of_isStandardRings hS hP.b2L1 (.inr (.inl j))).symm

theorem adjoin_image_up_kap_eq (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) :
    IntermediateField.adjoin k (S.residueEvalInv '' (c.residueField : Set Ω)) = CodimOne.CurvesInputs.liftedChartResidueField hS h7 hc :=
  IntermediateField.adjoin_self k (CodimOne.CurvesInputs.liftedChartResidueField hS h7 hc)

theorem exists_le_kapE_finiteDimensional (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) :
    ∃ h : CodimOne.CurvesInputs.liftedRationalFunctionField S ≤ CodimOne.CurvesInputs.liftedChartResidueField hS hP.c1L7 hc, FiniteDimensional (CodimOne.CurvesInputs.liftedRationalFunctionField S) (IntermediateField.extendScalars h) := by
  obtain ⟨S0, hS0⟩ := hc.isBaseChart.residueField_fg
  refine ⟨CodimOne.CurvesInputs.liftedRationalFunctionField_le_liftedChartResidueField_of_isStdRg hS hP.c1L7 hc, ?_⟩
  let Y : IntermediateField (CodimOne.CurvesInputs.liftedRationalFunctionField S) E := IntermediateField.adjoin (CodimOne.CurvesInputs.liftedRationalFunctionField S) (S.residueEvalInv '' (S0 : Set Ω))
  haveI : Finite (S.residueEvalInv '' (S0 : Set Ω)) := ((S0.finite_toSet).image _).to_subtype
  have hs0 : ∀ s ∈ (S0 : Set Ω), s ∈ c.residueField := fun s hs => by
    rw [hS0]; exact IntermediateField.subset_adjoin _ _ (Or.inr hs)
  have : FiniteDimensional (CodimOne.CurvesInputs.liftedRationalFunctionField S) Y := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨s, hs, rfl⟩
    exact CodimOne.CurvesInputs.isIntegral_liftedRationalFunctionField_of_mem_liftedChartResidueField_of_isStdRg hS hP.c1L7 hc ⟨s, hs0 s hs, rfl⟩)
  have hle : IntermediateField.extendScalars (CodimOne.CurvesInputs.liftedRationalFunctionField_le_liftedChartResidueField_of_isStdRg hS hP.c1L7 hc) ≤ Y := by
    rw [IntermediateField.extendScalars_le_iff]
    have hkap : c.residueField ≤ preimageUpField S hS (Y.restrictScalars k) := by
      rw [hS0, IntermediateField.adjoin_le_iff]
      rintro _ (⟨j, rfl⟩ | hs)
      · refine ⟨CodimOne.CurvesInputs.t_mem_Ka_of_isStdRg hS j, ?_⟩
        have hY : algebraMap (CodimOne.CurvesInputs.liftedRationalFunctionField S) E ⟨CodimOne.CurvesInputs.transcendentalCoordLifts S j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ ∈ Y :=
          Y.algebraMap_mem _
        exact (IntermediateField.mem_restrictScalars k).2 hY
      · have hY : S.residueEvalInv _ ∈ Y := IntermediateField.subset_adjoin (CodimOne.CurvesInputs.liftedRationalFunctionField S) _ (Set.mem_image_of_mem S.residueEvalInv hs)
        exact ⟨CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS hP.c1L7 hc (hs0 _ hs), (IntermediateField.mem_restrictScalars k).2 hY⟩
    intro x hx
    obtain ⟨a, ha, rfl⟩ := (CodimOne.CurvesInputs.mem_liftedChartResidueField_iff_of_isStdRg hS hP.c1L7 hc).1 hx
    exact (hkap ha).2
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

theorem finiteDimensional_adjoin_up_kap_over_lt (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) :
    ∃ h : IntermediateField.adjoin k (Set.range S.transcendentalCoordLift) ≤ IntermediateField.adjoin k (S.residueEvalInv '' (c.residueField : Set Ω)),
      FiniteDimensional (IntermediateField.adjoin k (Set.range S.transcendentalCoordLift)) (IntermediateField.extendScalars h) := by
  rw [lt_eq_tE_rg hS hP, adjoin_image_up_kap_eq hS hP.c1L7 hc]
  exact exists_le_kapE_finiteDimensional hS hP hc

theorem trdeg_K_eq_trdeg_E (hS : S.IsStandardRings) : Algebra.trdeg k S.functionField = Algebra.trdeg k E := by
  haveI : Algebra.IsAlgebraic S.functionField E := hS.isAlgebraic
  have h2 : Algebra.trdeg S.functionField E = 0 := (trdeg_eq_zero_iff).2 inferInstance
  have h3 := trdeg_add_eq k S.functionField (A := E)
  rw [h2, add_zero] at h3
  exact h3

theorem trdeg_E_eq_e_add_card_idx (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    Algebra.trdeg k E = ((S.dim + Fintype.card S.CoordIndex : ℕ) : Cardinal) := by
  haveI : CharZero k := hS.charZero
  have hI := CodimOne.CurvesInputs.algebraicIndependent_omega_up_chartCoordinates_of_isStdRg hS hP.c1L1 hP.c1L7 regularSystemOfParametersAlgebraicIndependent hc hM
  have hT := CodimOne.CurvesInputs.trdeg_E_le_e_add_card_Idx_of_coefficientFieldLifts_of_isStdRg hS hP.b2L1
  have hcard : Fintype.card (Fin S.dim ⊕ (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index)) = S.dim + Fintype.card S.CoordIndex := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hB : IsTranscendenceBasis k (Sum.elim (S.scaledParam M) (fun e => S.residueEvalInv (c.coord e))) := by
    refine hI.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
    rw [Cardinal.mk_fintype, hcard, Cardinal.lift_natCast]
    exact (Cardinal.lift_le.2 hT).trans_eq (Cardinal.lift_natCast _)
  have h := hB.lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_fintype, hcard, Cardinal.lift_natCast] at h
  apply Cardinal.lift_injective.{0, u}
  rw [← h, Cardinal.lift_natCast]

end Foliation.AllRanks.Local.TowerCharts
