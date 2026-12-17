import Foliation.AllRanks.Local.LieAlgebroid.ImageNotContinuousCases
import Foliation.AllRanks.Local.LieAlgebroid.NotTangentCaseOverSetting
import Foliation.AllRanks.Local.LieAlgebroid.RuleListScaledPart
import Foliation.AllRanks.Local.Assembly.LocalUniformizationFromDichotomy
import Foliation.AllRanks.Local.TerminalCase.SettingOfData
import Foliation.AllRanks.Local.TerminalCase.TerminalCaseConclusion
import Foliation.Curves.LocalToGlobal.TowerForDerivation
import Foliation.Curves.LocalToGlobal.ModelAtCentreAssembly
import Foliation.Curves.LocalToGlobal.NonzeroDerivationExists
import Foliation.AllRanks.Local.TowerCharts.TowerLocIndEtale
import Foliation.AllRanks.Local.TowerCharts.TowerChartDnLeadCoeff
import Foliation.AllRanks.Local.TowerCharts.TowerChartRational
import Foliation.Curves.LocalToGlobal.HenselChartRing
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.AllRanks.Local.GradedData.GradedFrameDerivations

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

set_option linter.style.haveILetI false

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Curves.LocalToGlobal StrictHenselianSetting RuleLists TowerCharts Foliation.Statement RationalCharts
open GradedData

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section Alg

variable {K : IntermediateField k Ω} (F : MonomialFrame K) (T : BlockTower Ω)

def fieldBelowLevel (j : ℕ) : IntermediateField k Ω :=
  IntermediateField.adjoin k (Set.range F.valueCoord ∪ Set.range F.residueCoord ∪ {v | ∃ q : T.Index, q.1.val < j ∧ T.elemAt q = v})

theorem fieldBelowLevel_mono {j j' : ℕ} (h : j ≤ j') : fieldBelowLevel F T j ≤ fieldBelowLevel F T j' := by
  refine IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin k _ ?_
  rcases hx with hx | ⟨q, hq, rfl⟩
  · exact Or.inl hx
  · exact Or.inr ⟨q, by omega, rfl⟩

theorem towerField_le_algClosure_fieldBelowLevel : ∀ j, T.stageField F j ≤ relAlgClosure (fieldBelowLevel F T j)
  | 0 => by
    show relAlgClosure (frameField F) ≤ _
    refine relAlgClosure_mono (IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx))
  | j + 1 => by
    have ih := towerField_le_algClosure_fieldBelowLevel j
    rw [BlockTower.stageField]
    split_ifs with h
    · refine relAlgClosure_le_relAlgClosure_of_le_relAlgClosure (IntermediateField.adjoin_le_iff.2 ?_)
      rintro x (hx | ⟨t, rfl⟩)
      · exact relAlgClosure_mono (fieldBelowLevel_mono F T (Nat.le_succ j)) (ih hx)
      · exact Curves.Local.Derivations.le_relAlgClosure _ (IntermediateField.subset_adjoin k _ (Or.inr ⟨⟨⟨j, h⟩, t⟩, Nat.lt_succ_self j, rfl⟩))
    · exact ih.trans (relAlgClosure_mono (fieldBelowLevel_mono F T (Nat.le_succ j)))

end Alg

variable {E : Type u} [Field E] [Algebra k E] {S : StrictHenselianSetting k Ω E}

theorem chart_centre_isAlgebraic (hS : S.IsStandardRings) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    IsAlgebraic (S.lowerTowerField p.1.val) (c.center p) := by
  have hall := allStatements_of_std S.residueField S.frame hS.frame_standard
  have hB : TowerFieldsBasicFacts S.residueField S.frame := hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ha := (hB.2.2.2.2 S.extendedTower hS.extendedTower_spec.2.2.2.2.2.1 c hc p).1
  have h2 := towerField_le_algClosure_fieldBelowLevel S.frame S.extendedTower p.1.val ha
  rw [mem_relAlgClosure_iff] at h2
  exact h2.isAlgebraic

theorem residueEval_zero_of_toIsStandardRings (hS : S.IsStandardRings) : S.residueEval (0 : E) = 0 := by
  have h := hS.residueEval_algebraMap 0; rwa [map_zero, map_zero] at h

theorem residueEval_one_of_toIsStandardRings (hS : S.IsStandardRings) : S.residueEval (1 : E) = 1 := by
  have h := hS.residueEval_algebraMap 1; rwa [map_one, map_one] at h

theorem isInMaximalIdeal_osharp_iff_residueEval_eq_zero (hS : S.IsStandardRings) {h : E} : Slicing.IsInMaximalIdeal S.kummerNormalization h ↔ h ∈ S.kummerNormalization ∧ S.residueEval h = 0 := by
  constructor
  · intro hh; exact ⟨hh.1, TerminalCase.ev_eq_zero_of_isInMaximalIdeal hS hh⟩
  · rintro ⟨hm, h0⟩
    refine ⟨hm, fun hu => ?_⟩
    obtain ⟨-, hne, hinv⟩ := hu
    have e := hS.residueEval_mul _ (hS.kummerNormalization_le hm) _ (hS.kummerNormalization_le hinv)
    rw [mul_inv_cancel₀ hne, h0, zero_mul, residueEval_one_of_toIsStandardRings hS] at e
    exact one_ne_zero e

theorem residueEval_sum_of_toIsStandardRings (hS : S.IsStandardRings) {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.strictHenselization) :
    S.residueEval (∑ i ∈ s, f i) = ∑ i ∈ s, S.residueEval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residueEval_zero_of_toIsStandardRings hS]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hS.residueEval_add _ (hf a (Finset.mem_insert_self a s)) _
        (Subalgebra.sum_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem param_isInMaximalIdeal_osharp (hS : S.IsStandardRings) (i : Fin S.dim) : Slicing.IsInMaximalIdeal S.kummerNormalization (S.regularParams i) := by
  obtain ⟨hreg, hspan, -⟩ := hS.kummerNormalization_regular
  have hmem : (⟨S.regularParams i, hS.regularParams_mem i⟩ : S.kummerNormalization) ∈ IsLocalRing.maximalIdeal S.kummerNormalization := by
    rw [← hspan]; exact Ideal.subset_span ⟨i, rfl⟩
  refine ⟨hS.regularParams_mem i, fun hu => ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TerminalCase.isUnit_iff_isUnitIn] at hmem
  exact hmem hu

theorem maps_isInMaximalIdeal_of_derivParam_tail_eq_zero (hS : S.IsStandardRings) (X : Derivation k E E) (hX : IsLogDerivation S X)
    (hE : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0) (z : E) (hz : Slicing.IsInMaximalIdeal S.kummerNormalization z) :
    Slicing.IsInMaximalIdeal S.kummerNormalization (X z) := by
  obtain ⟨c, hc, rfl⟩ := TerminalCase.exists_sum_params_of_isInMaximalIdeal hS hz
  have hXn : ∀ l, X (S.regularParams l) ∈ S.kummerNormalization ∧ S.residueEval (X (S.regularParams l)) = 0 := by
    intro l
    refine ⟨hX.1 _ (hS.regularParams_mem l), ?_⟩
    by_cases hl : (l : ℕ) < S.numRoots
    · obtain ⟨g, hg, e⟩ := hX.2 l hl
      rw [e, hS.residueEval_mul _ (hS.kummerNormalization_le (hS.regularParams_mem l)) _ (hS.kummerNormalization_le hg),
        ((isInMaximalIdeal_osharp_iff_residueEval_eq_zero hS).1 (param_isInMaximalIdeal_osharp hS l)).2, zero_mul]
    · exact hE l (not_lt.1 hl)
  have hterm : ∀ l, X (c l * S.regularParams l) = c l * X (S.regularParams l) + S.regularParams l * X (c l) := by
    intro l; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rw [isInMaximalIdeal_osharp_iff_residueEval_eq_zero hS, map_sum]
  simp only [hterm]
  have hmem : ∀ l, c l * X (S.regularParams l) + S.regularParams l * X (c l) ∈ S.kummerNormalization := fun l =>
    S.kummerNormalization.add_mem (S.kummerNormalization.mul_mem (hc l) (hXn l).1) (S.kummerNormalization.mul_mem (hS.regularParams_mem l) (hX.1 _ (hc l)))
  refine ⟨Subalgebra.sum_mem _ fun l _ => hmem l, ?_⟩
  rw [residueEval_sum_of_toIsStandardRings hS _ _ fun l _ => hS.kummerNormalization_le (hmem l)]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [hS.residueEval_add _ (hS.kummerNormalization_le (S.kummerNormalization.mul_mem (hc l) (hXn l).1)) _
      (hS.kummerNormalization_le (S.kummerNormalization.mul_mem (hS.regularParams_mem l) (hX.1 _ (hc l)))),
    hS.residueEval_mul _ (hS.kummerNormalization_le (hc l)) _ (hS.kummerNormalization_le (hXn l).1),
    hS.residueEval_mul _ (hS.kummerNormalization_le (hS.regularParams_mem l)) _ (hS.kummerNormalization_le (hX.1 _ (hc l))), (hXn l).2,
    ((isInMaximalIdeal_osharp_iff_residueEval_eq_zero hS).1 (param_isInMaximalIdeal_osharp hS l)).2]
  ring

noncomputable def frameNegValuationSum (S : StrictHenselianSetting k Ω E) (a : Ω) : ℝ := ∑ p : S.CoordIndex, max 0 (-addValReal (derivationToFun (S.coordDerivation p) a))

theorem isCentreBoundAdmissible_frameNegValuationSum (hS : S.IsStandardRings) : S.IsCentreBoundAdmissible (frameNegValuationSum S) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -⟩ := allStatements_of_std S.residueField S.frame hS.frame_standard
  have hv : ∀ h : Ω, addValReal h ∈ divisibleValueGroup S.residueField := fun h => by
    by_cases h0 : h = 0
    · subst h0; simp [addValReal]
    · exact hD1.1 h h0
  have hmax : ∀ h : Ω, max 0 (-addValReal h) ∈ divisibleValueGroup S.residueField := fun h => by
    rcases le_total 0 (-addValReal h) with h1 | h1
    · rw [max_eq_right h1]; exact neg_mem (hv h)
    · rw [max_eq_left h1]; exact zero_mem _
  intro a
  refine ⟨sum_mem fun p _ => hmax _, Finset.sum_nonneg fun p _ => le_max_left _ _, fun p' _ => ?_⟩
  calc -addValReal (derivationToFun (S.coordDerivation p') a) ≤ max 0 (-addValReal (derivationToFun (S.coordDerivation p') a)) := le_max_right _ _
    _ ≤ frameNegValuationSum S a := Finset.single_le_sum (f := fun p => max 0 (-addValReal (derivationToFun (S.coordDerivation p) a)))
        (fun p _ => le_max_left _ _) (Finset.mem_univ p')

theorem setting_xpow_sum_eq_prod (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, f i ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (∑ i ∈ s, f i) = ∏ i ∈ s, S.liftedMonomial (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [X_zero_of_coefficientFieldLifts_of_isStdRg h1 hS]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      X_add_of_coefficientFieldLifts_of_isStdRg h1 hS (hf a) (sum_mem fun i _ => hf i), ih]

theorem isSlicingWitness_of_unit_on_tail_coord {n ρ : ℕ} {D : UniformizationData k Ω E} (hV : D.IsValid n ρ) (hSG : IsGradedStandard S) (hC : SameTowerData S D)
    (L : TowerChartList S) (hL : L.IsValid) (Cq : Ω → ℝ) (hCq : S.IsCentreBoundAdmissible Cq) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ)
    (hMΓ : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hR : MeetsTowerChartRules S L Cq c M)
    (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (mp : ℕ) (qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ) (nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ)
    (rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ) (je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ)
    (e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E)
    (P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p))))
    (heps : ∀ z, eps z = S.residueEval (z : E)) (hrat : (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).IsOfRationalType)
    (X : Derivation k E E) (al : Fin D.numBoundary → ℤ) (hXh : Slicing.IsHomogeneousDerivation D al X) (hXt : Slicing.IsFoliationLogDerivation D X)
    (γ : ℝ) (hγ : γ ∈ c.lattice) (hlam : MemMonomialMulLogDerivations (S.chartScaledHenselization c M) (S.chartBoundary c M) (S.liftedMonomial γ) X)
    (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)) (hu : IsUnitInSubalgebra (S.chartScaledHenselization c M) (S.liftedMonomial (-γ) * X (S.scaledParam M l))) :
    ∃ (C : RationalChart D) (cg : Fin C.r → ℤ) (p0 : Fin C.c), IsSlicingWitness D C X al cg p0 := by
  classical
  have hS := hSG.toIsStandardRings
  have h1 : CoefficientFieldLifts S := RuleLists.coefficientFieldLifts_of_toIsStandardRings hS
  obtain ⟨-, h7, -⟩ := monomialExpansionFacts_chartRingsRegularHenselisation_chartDerivationLatticeBasis_of_toIsStandardRings hS
  have hc : c.IsTowerChart := hR.1
  have hγΓ : γ ∈ divisibleValueGroup S.residueField := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart hγ
  have homR : ∀ i : Fin S.dim, S.scaledParam M i ∈ S.chartScaledHenselization c M := fun i => omega_mem_henselRing c M i
  let C := towerChartOfRationalType S D c M eps mp qx nexp rh je e P
  have hgam : ∀ i : Fin C.r, c.exponent i ∈ divisibleValueGroup S.residueField := fun i =>
    BaseChart.lat_le_divisibleValueGroup hc.isBaseChart (AddSubgroup.subset_closure ⟨i, rfl⟩)
  obtain ⟨cg, hcg⟩ : ∃ cg : Fin C.r → ℤ, γ = ∑ i, cg i • c.exponent i :=
    (AddSubgroup.mem_closure_range_iff_of_fintype).1 hγ
  have hxp : ∀ j : Fin C.r, ((C.monomialParam j : C.R) : E) = S.liftedMonomial (c.exponent j) := fun j => by
    show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c j) : S.chartScaledHenselization c M) : E) = _
    unfold toSubalgebraOrZero; rw [dif_pos (CodimOne.CurvesInputs.chartMonomialCoord_mem_R h1 hS h7 hc M j)]; rfl
  have hmon : C.laurentMonomial (-cg) = S.liftedMonomial (-γ) := by
    show ∏ j, ((C.monomialParam j : C.R) : E) ^ (-cg) j = _
    rw [hcg, ← Finset.sum_neg_distrib, setting_xpow_sum_eq_prod h1 hS _ _ (fun i => neg_mem (zsmul_mem (hgam i) _))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hxp j, Pi.neg_apply, ← neg_smul, X_zsmul_of_coefficientFieldLifts_of_isStdRg h1 hS (hgam j)]
  have hXX : S.liftedMonomial (-γ) * S.liftedMonomial γ = 1 := by
    rw [X_neg_of_coefficientFieldLifts_of_isStdRg h1 hS hγΓ, inv_mul_cancel₀ (X_ne_zero_of_coefficientFieldLifts_of_isStdRg h1 hS hγΓ)]
  have hlt : (l : ℕ) - S.numRoots < S.dim - S.numRoots := by omega
  let p0 : Fin C.c := Fintype.equivFin (TowerCoordIdx S) (Sum.inr ⟨(l : ℕ) - S.numRoots, hlt⟩)
  have hp0 : towerCoordIdxOfFin S p0 = Sum.inr ⟨(l : ℕ) - S.numRoots, hlt⟩ := by simp [towerCoordIdxOfFin, p0]
  have hu0 : ((C.u p0 : C.R) : E) = S.scaledParam M l := by
    show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (towerCoordU S c M (towerCoordIdxOfFin S p0)) : S.chartScaledHenselization c M) : E) = _
    have hom : towerCoordU S c M (towerCoordIdxOfFin S p0) = S.scaledParam M l := by
      rw [hp0]
      show scaledBoundaryNat S M (S.numRoots + ((l : ℕ) - S.numRoots)) = _
      unfold scaledBoundaryNat
      rw [dif_pos (by omega)]
      congr 1; ext; simp only; omega
    rw [hom]; unfold toSubalgebraOrZero; rw [dif_pos (homR l)]
  have ha0 : C.center p0 = 0 := by
    show towerCoordCentre S c (towerCoordIdxOfFin S p0) = 0
    rw [hp0]; rfl
  refine ⟨C, cg, p0, hrat, ?_, hXh, hXt, ?_, ?_, fun h => absurd ha0 h⟩
  ·
    obtain ⟨-, hle, hLI⟩ := towerChartLocalizationIndEtale S hSG L hL Cq hCq c M hMΓ hR
    have hO : D.boundaryNormalization = S.kummerNormalization := SetLike.ext (TerminalCase.mem_boundaryNormalization_iff_of_compat hV.1.toIsValidWithoutGoodOrDensity hS hC)
    have hRtt : Slicing.chartLocalizationAtCentre C = Curves.LocalToGlobal.localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel := by
      show RationalCharts.localizationAt (S.chartScaledHenselization c M) (RingHom.ker eps.toRingHom) = _
      unfold RationalCharts.localizationAt Curves.LocalToGlobal.localizationAt
      congr 1
      ext z
      constructor
      · rintro ⟨a, b, hb, rfl⟩
        refine ⟨a, a.2, b, b.2, fun hbP => hb ?_, rfl⟩
        rw [RingHom.mem_ker]
        show eps b = 0
        rw [heps]; exact hbP
      · rintro ⟨a, ha, b, hb, hbP, rfl⟩
        refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun hk => hbP ?_, rfl⟩
        rw [RingHom.mem_ker] at hk
        have e1 : eps ⟨b, hb⟩ = 0 := hk
        rw [heps] at e1; exact e1
    show Slicing.IsLocalIndEtaleOver D.boundaryNormalization (Slicing.chartLocalizationAtCentre C)
    rw [hO, hRtt]; exact ⟨hle, hLI⟩
  ·
    obtain ⟨V, hV, hXV⟩ := hlam
    rw [hmon, hXV, smul_smul, hXX, one_smul]
    refine ⟨hV.1, ?_⟩
    rintro (i | i)
    · obtain ⟨g, hg, hgeq⟩ := hV.2 _ (Or.inl ⟨i, rfl⟩)
      refine ⟨g, hg, ?_⟩
      show V ((C.monomialParam i : C.R) : E) = ((C.monomialParam i : C.R) : E) * g
      rw [hxp i]; exact hgeq
    · have hi : (i : ℕ) < S.dim := by have := hC.r'_eq; have := hS.numRoots_le; omega
      have hsg : ((C.boundaryParam i : C.R) : E) = S.scaledParam M ⟨i, hi⟩ := by
        show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (scaledBoundaryNat S M i) : S.chartScaledHenselization c M) : E) = _
        unfold scaledBoundaryNat toSubalgebraOrZero; rw [dif_pos hi, dif_pos (homR _)]
      obtain ⟨g, hg, hgeq⟩ := hV.2 _ (Or.inr ⟨⟨i, hi⟩, by have := hC.r'_eq; simp only; omega, rfl⟩)
      refine ⟨g, hg, ?_⟩
      show V ((C.boundaryParam i : C.R) : E) = ((C.boundaryParam i : C.R) : E) * g
      rw [hsg]; exact hgeq
  ·
    show Slicing.IsUnitIn C.R (C.laurentMonomial (-cg) * X ((C.u p0 : C.R) : E))
    rw [hmon, hu0]; exact hu

theorem existsUnitChartOfNotTangent_of_frameAndHomogeneousBasesExist (hCh : Assembly.FrameAndHomogeneousBasesExist.{u}) : ExistsUnitChartOfNotTangent.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D hV hConv X al hXt hXh hnT
  classical
  obtain ⟨ch, hch⟩ := hCh k Ω E n ρ D hV hConv
  obtain ⟨-, T, nz, z, T', -, hTw, -⟩ := exists_tower_for_derivation
    (Curves.Local.Uniformization.forallScaledGoodChartExists_of_denseCases denseCasesExistForAllData_holds) existsNonzeroDerivation D.residueField ch.frameOfResidueField hch.isStandardFrame 0
  obtain ⟨S, hSG, hC, -⟩ := TerminalCase.settingExists n ρ D ‹CharZero k› hV hConv ch.frameOfResidueField hch.isStandardFrame T nz z T' hTw
    ch.complementLength ch.complement ch.complementDegree hch.isParameterCompletion
  have hS := hSG.toIsStandardRings
  have hVB := hV.1.toIsValidWithoutGoodOrDensity
  have hOs : ∀ w, w ∈ D.boundaryNormalization ↔ w ∈ S.kummerNormalization := TerminalCase.mem_boundaryNormalization_iff_of_compat hVB hS hC

  have hXS : IsLogDerivation S X := by
    refine ⟨fun h hh => (hOs _).1 (hXt.2.1 _ ((hOs _).2 hh)), fun i hi => ?_⟩
    have hi' : (i : ℕ) < D.numBoundary := by rw [hC.r'_eq]; exact hi
    obtain ⟨w, hw, hweq⟩ := hXt.2.2 ⟨i, hi'⟩
    have hn : D.n ⟨i, hi'⟩ = S.regularParams i := hC.n_eq ⟨i, hi'⟩ i rfl
    exact ⟨w, (hOs _).1 hw, by rw [← hn]; exact hweq⟩

  have hA : ∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ Statement.derivParamResidue S X l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hnT
    intro w hw
    rw [TerminalCase.isInMaximalIdeal_boundaryNormalization_iff_of_compat hVB hS hC] at hw ⊢
    exact maps_isInMaximalIdeal_of_derivParam_tail_eq_zero hS X hXS hcon w hw

  obtain ⟨fpc, aij, Bco, eli, elll, hE⟩ :=
    (gradedFrameDerivationsExist S hSG).2.2.1 X ⟨1, S.strictHenselization.one_mem, X, hXS, (one_smul _ _).symm⟩
  let sc : Finset E :=
    Finset.univ.image (fun p => S.residueEvalInv (S.residueEval (Statement.derivCoordCoeff S X p))) ∪
      Finset.univ.image (fun x : S.CoordIndex × Fin S.dim => fpc x.1 x.2) ∪
      Finset.univ.image (fun i => S.residueEvalInv (Statement.derivParamLogResidue S X i)) ∪
      Finset.univ.image (fun x : Fin S.dim × Fin S.dim => aij x.1 x.2) ∪
      Finset.univ.image (fun l => S.residueEvalInv (Statement.derivParamResidue S X l)) ∪
      Finset.univ.image (fun x : Fin S.dim × Fin S.dim => Bco x.1 x.2) ∪
      Finset.univ.image (fun x : Fin S.dim × Fin S.dim => eli x.1 x.2) ∪
      Finset.univ.image (fun x : Fin S.dim × Fin S.dim × Fin S.dim => elll x.1 x.2.1 x.2.2)
  have hsc1 : ∀ h ∈ coeffListBeforeScaling S X fpc aij Bco eli elll, h ∈ sc := by
    intro h hh
    simp only [sc, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    rcases hh with ⟨p, rfl⟩ | ⟨p, i, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, j, rfl⟩ | ⟨l, -, rfl⟩ | ⟨l, l', rfl⟩ |
      ⟨l, i, rfl⟩ | ⟨l, l', l'', rfl⟩
    · left; left; left; left; left; left; left; exact ⟨p, rfl⟩
    · left; left; left; left; left; left; right; exact ⟨p, i, rfl⟩
    · left; left; left; left; left; right; exact ⟨i, rfl⟩
    · left; left; left; left; right; exact ⟨i, j, rfl⟩
    · left; left; left; right; exact ⟨l, rfl⟩
    · left; left; right; exact ⟨l, l', rfl⟩
    · left; right; exact ⟨l, i, rfl⟩
    · right; exact ⟨l, l', l'', rfl⟩
  have hsc2 : ∀ h ∈ sc, h ∈ S.strictHenselization := by
    intro h hh
    simp only [sc, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at hh
    rcases hh with ((((((⟨p, rfl⟩ | ⟨p, i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨l, rfl⟩) | ⟨l, l', rfl⟩) |
      ⟨l, i, rfl⟩) | ⟨l, l', l'', rfl⟩
    · exact up_mem_Osh_of_isStandardRings _
    · exact hE.2.2.2.1 p i
    · exact up_mem_Osh_of_isStandardRings _
    · exact hE.2.2.2.2.1 i j
    · exact up_mem_Osh_of_isStandardRings _
    · exact liftFieldAlgClosure_subset_Osh_of_isStandardRings (hE.2.2.2.2.2.2.2 l l')
    · exact hE.2.2.2.2.2.1 l i
    · exact hE.2.2.2.2.2.2.1 l l' l''

  have hKT : D.residueField = S.residueField := TerminalCase.kT_eq_of_compat hS hC
  obtain ⟨L, hL, hDn, hLL, hLsc⟩ := exists_ruleList_containing S hSG D hC hConv hV.1.monomials_not_mem_supportPrime
    (fun γ hγ => by rw [← hKT]; exact hV.1.positiveValues_mem_divisibleValueGroup γ hγ) hV.1.divisorEquations_mem_supportPrime sc hsc2

  obtain ⟨c, M, hMΓ, hR, ⟨mp, hmp, ζ, hζ, hprim⟩, γ, hγ, hlam, l, hl, hu⟩ :=
    exists_chart_unit_of_derivParam_tail_ne_zero hSG L hL (frameNegValuationSum S) (isCentreBoundAdmissible_frameNegValuationSum hS) X hXS fpc aij Bco eli elll hE
      (fun h hh => hLsc h (hsc1 h hh)) hA

  have hDnL : DnIsLeadCoeff S L c := dnIsLeadCoeff_of_isLeadingCoeffOfIrreducible S L c hDn (chart_centre_isAlgebraic hS hR.1)
  obtain ⟨eps, qx, nexp, rh, je, e, P, heps, hrat, -⟩ := towerChartIsRationalWithRoots S hSG D hC L hL hLL (frameNegValuationSum S) (isCentreBoundAdmissible_frameNegValuationSum hS)
    c M hMΓ hR hDnL mp hmp ⟨ζ, hζ, hprim⟩
  exact isSlicingWitness_of_unit_on_tail_coord hV hSG hC L hL (frameNegValuationSum S) (isCentreBoundAdmissible_frameNegValuationSum hS) c M hMΓ hR eps mp qx nexp rh je e P heps hrat X al hXh
    hXt γ hγ hlam l hl hu

end Foliation.AllRanks.Local.LieAlgebroid
