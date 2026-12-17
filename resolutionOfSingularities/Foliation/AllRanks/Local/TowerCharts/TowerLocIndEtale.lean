import Foliation.AllRanks.Local.TowerCharts.ChartCoordFieldWithKT
import Foliation.AllRanks.Local.TowerCharts.TowerLocContainsOsharp

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Algebra RuleLists CodimOne.CurvesInputs IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}

theorem not_Pn_of_not_Pw {b : E} (hb : b ∉ S.positiveValuationSet) : b ∉ S.residueEvalKernel := by
  intro h0
  apply hb
  show ‖S.residueEval b‖ < 1
  rw [show S.residueEval b = 0 from h0, norm_zero]
  exact one_pos

theorem chartCoordLift_mem_Pb (e) : chartCoordLift S c e ∈ chartPolynomialBase S c M := by
  refine Algebra.subset_adjoin (Or.inr ?_)
  rcases e with i | j | p
  · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))
  · exact Or.inl (Or.inr ⟨p, rfl⟩)

theorem omega_mem_Pb (i : Fin S.dim) : S.scaledParam M i ∈ chartPolynomialBase S c M :=
  Algebra.subset_adjoin (Or.inr (Or.inr ⟨i, rfl⟩))

theorem Pb_le_chartPolynomialLocalization (hS : S.IsStandardRings) : chartPolynomialBase S c M ≤ S.chartPolynomialLocalization c M := by
  intro a ha
  rw [chartPolynomialLocalization_eq_localizationAt_chartPolynomialBase]
  have h1 : a / 1 ∈ localizationAt (chartPolynomialBase S c M) S.positiveValuationSet :=
    Algebra.subset_adjoin ⟨a, ha, 1, one_mem _, one_not_mem_Pw_of_isStdRg hS, rfl⟩
  rwa [div_one] at h1

theorem X_exp_mem_chartCoordField (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M)
    (i : Fin S.dim) : S.liftedMonomial (M i) ∈ chartCoordField S c :=
  X_mem_chartCoordField_of_mem_lat hS hP.b2L1 hP.c1L7 hm.1 (mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hm hM i).2

theorem Pb_le_adjoinBoundary_chartCoordField (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M) :
    chartPolynomialBase S c M ≤ adjoinBoundary S (chartCoordField S c) := by
  have hc : c.IsTowerChart := hm.1
  refine Algebra.adjoin_le ?_
  rintro x (⟨a, ha, rfl⟩ | hx)
  · refine Algebra.subset_adjoin (Or.inl (up_mem_chartCoordField hS hP.b2L1 hP.c1L7 hc ?_))
    refine (IntermediateField.adjoin.mono _ _ _ ?_) ha
    rintro _ ⟨j, rfl⟩
    exact ⟨.inr (.inl j), rfl⟩
  · rcases hx with ((⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨p, rfl⟩) | ⟨i, rfl⟩
    · exact Algebra.subset_adjoin (Or.inl (IntermediateField.subset_adjoin _ _ ⟨.inr (.inl j), rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (IntermediateField.subset_adjoin _ _ ⟨.inl i, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (IntermediateField.subset_adjoin _ _ ⟨.inr (.inr p), rfl⟩))
    · exact omega_mem_adjoinBoundary hS hP.b2L1 hM (X_exp_mem_chartCoordField hS hP hM hm) i

theorem chartPolynomialLocalization_le_adjoinBoundaryLoc_chartCoordField (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M) :
    S.chartPolynomialLocalization c M ≤ adjoinBoundaryLoc S (chartCoordField S c) := by
  rw [chartPolynomialLocalization_eq_localizationAt_chartPolynomialBase]
  refine Algebra.adjoin_le ?_
  rintro z ⟨a, ha, b, hb, hbP, rfl⟩
  exact div_mem_localizationAt_Pn_ringPart (Pb_le_adjoinBoundary_chartCoordField hS hP hM hm ha) (Pb_le_adjoinBoundary_chartCoordField hS hP hM hm hb) (not_Pn_of_not_Pw hbP)

theorem chartPolynomialLocalization_le_Osh (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M) :
    S.chartPolynomialLocalization c M ≤ S.strictHenselization :=
  (CodimOne.CurvesInputs.chartPolynomialLocalization_le_R hS hP.c1L7 hm.1 hM).trans (towerRing_le_Osh hS hP hM hm)

theorem locAt_chartPolynomialLocalization_eq_adjoinBoundaryLoc (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M) :
    localizationAt (S.chartPolynomialLocalization c M) S.residueEvalKernel = adjoinBoundaryLoc S (chartCoordField S c) := by
  have hc : c.IsTowerChart := hm.1
  have hFF := chartCoordField_le_liftFieldAlgClosure hS hP.c1L7 hc
  have hPO := chartPolynomialLocalization_le_Osh hS hP hM hm
  apply le_antisymm
  · exact (localizationAt_mono_left (chartPolynomialLocalization_le_adjoinBoundaryLoc_chartCoordField hS hP hM hm) S.residueEvalKernel).trans (locAt_Pn_locAt_Pn_le hS (adjoinBoundary_le_Osh hS hFF))
  · have hFloc : ∀ x ∈ chartCoordField S c, x ∈ localizationAt (S.chartPolynomialLocalization c M) S.residueEvalKernel := fun x hx =>
      adjoin_le_locAt_Pn hS hPO (chartCoordLift S c) (fun e => Pb_le_chartPolynomialLocalization hS (chartCoordLift_mem_Pb e)) hFF hx
    have hD : adjoinBoundary S (chartCoordField S c) ≤ localizationAt (S.chartPolynomialLocalization c M) S.residueEvalKernel := by
      refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨i, rfl⟩)
      · exact hFloc x hx
      · have hX0 : S.liftedMonomial (M i) ≠ 0 := RuleLists.X_ne_zero_of_mem_divisibleValueGroup hS hP.b2L1 (hM i)
        have e : S.regularParams i = S.liftedMonomial (M i) * S.scaledParam M i := by
          show S.regularParams i = S.liftedMonomial (M i) * (S.regularParams i / S.liftedMonomial (M i))
          rw [mul_div_cancel₀ _ hX0]
        rw [e]
        exact mul_mem (hFloc _ (X_exp_mem_chartCoordField hS hP hM hm i))
          (le_localizationAt_Pn_of_isStdRg hS _ (Pb_le_chartPolynomialLocalization hS (omega_mem_Pb i)))
    exact (localizationAt_mono_left hD S.residueEvalKernel).trans (locAt_Pn_locAt_Pn_le hS hPO)

theorem adjoinBoundaryLoc_chartCoordFieldWithKT_le_towerLoc (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) : adjoinBoundaryLoc S (chartCoordFieldWithKT S c) ≤ localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel := by
  have hc : c.IsTowerChart := hm.1
  have hRtO := towerLoc_le_Osh hS hP hM hm
  have hRRt : S.chartScaledHenselization c M ≤ localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel := le_localizationAt_Pn_of_isStdRg hS _
  have hgen : ∀ j, Sum.elim (chartCoordLift S c) S.residueCoordLift j ∈ localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel := by
    rintro (e | p)
    · exact hRRt (CodimOne.CurvesInputs.chartPolynomialLocalization_le_R hS hP.c1L7 hc hM (Pb_le_chartPolynomialLocalization hS (chartCoordLift_mem_Pb e)))
    · exact boundaryNormalization_le_towerLoc hS hP hL hM hm (ft_subset_oSharp_of_isStdRg hS (IntermediateField.subset_adjoin k _ ⟨p, rfl⟩))
  have hD : adjoinBoundary S (chartCoordFieldWithKT S c) ≤ localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨i, rfl⟩)
    · exact locAt_Pn_locAt_Pn_le hS (towerRing_le_Osh hS hP hM hm) (adjoin_le_locAt_Pn hS hRtO _ hgen (chartCoordFieldWithKT_le_liftFieldAlgClosure hS hP.c1L7 hc) hx)
    · exact hRRt (n_mem_R_of_meetsTowerChartRules hS hP hM hm i)
  exact (localizationAt_mono_left hD S.residueEvalKernel).trans (locAt_Pn_locAt_Pn_le hS (towerRing_le_Osh hS hP hM hm))

theorem adjoinBoundaryLoc_chartCoordFieldWithKT_towerLoc_isLocalHom (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) : IsLocalHom (Subalgebra.inclusion (adjoinBoundaryLoc_chartCoordFieldWithKT_le_towerLoc hS hP hL hM hm)).toRingHom :=
  isLocalHom_inclusion_of_isUnit _ fun x hx => (isUnit_adjoinBoundaryLoc_iff hS (chartCoordFieldWithKT_le_liftFieldAlgClosure hS hP.c1L7 hm.1) x).2 (by
    have h2 := ev_ne_zero_of_isUnit_of_le_Osh hS (towerLoc_le_Osh hS hP hM hm) _ hx
    rwa [coe_inclusion_toRingHom] at h2)

theorem adjoinBoundaryLoc_isIntegrallyClosed (hS : S.IsStandardRings) {F : IntermediateField k E} (hF : F ≤ FTaField_of_isStdRg hS) :
    IsIntegrallyClosed (adjoinBoundaryLoc S F) := by
  haveI := adjoinBoundaryLoc_isRegularLocalRing hS hF
  obtain ⟨hdom, hufd⟩ := uniqueFactorization_of_isRegularLocalRing (adjoinBoundaryLoc S F)
  haveI := hdom
  haveI : UniqueFactorizationMonoid (adjoinBoundaryLoc S F) := hufd
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

theorem boundaryNormalization_isIntegrallyClosed (hS : S.IsStandardRings) : IsIntegrallyClosed S.kummerNormalization := by
  obtain ⟨hreg, -, -⟩ := hS.kummerNormalization_regular
  haveI := hreg
  obtain ⟨hdom, hufd⟩ := uniqueFactorization_of_isRegularLocalRing S.kummerNormalization
  haveI := hdom
  haveI : UniqueFactorizationMonoid S.kummerNormalization := hufd
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

theorem towerLoc_localIndEtale_over_locAt_chartPolynomialLocalization (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M) :
    @LocalIndEtale (localizationAt (S.chartPolynomialLocalization c M) S.residueEvalKernel) (localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) _ _
      (Subalgebra.inclusion (localizationAt_mono_left (CodimOne.CurvesInputs.chartPolynomialLocalization_le_R hS hP.c1L7 hm.1 hM) S.residueEvalKernel)).toRingHom.toAlgebra := by
  have hc : c.IsTowerChart := hm.1
  have hEq := locAt_chartPolynomialLocalization_eq_adjoinBoundaryLoc hS hP hM hm
  haveI := adjoinBoundaryLoc_isRegularLocalRing hS (chartCoordField_le_liftFieldAlgClosure hS hP.c1L7 hc)
  haveI : IsNoetherianRing (localizationAt (S.chartPolynomialLocalization c M) S.residueEvalKernel) :=
    isNoetherianRing_of_ringEquiv (adjoinBoundaryLoc S (chartCoordField S c)) (Subalgebra.equivOfEq _ _ hEq.symm).toRingEquiv
  exact localIndEtale_locAt_Pn hS (CodimOne.CurvesInputs.chartPolynomialLocalization_le_R hS hP.c1L7 hc hM) (towerRing_le_Osh hS hP hM hm)
    (CodimOne.CurvesInputs.R_localIndEtale_over_chartPolynomialLocalization hS hP.c1L1 hP.c1L7 regularSystemOfParametersAlgebraicIndependent Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds hc hM _)

theorem towerLoc_localIndEtale_over_adjoinBoundaryLoc_chartCoordFieldWithKT (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) :
    @LocalIndEtale (adjoinBoundaryLoc S (chartCoordFieldWithKT S c)) (localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) _ _
      (Subalgebra.inclusion (adjoinBoundaryLoc_chartCoordFieldWithKT_le_towerLoc hS hP hL hM hm)).toRingHom.toAlgebra := by
  have hc : c.IsTowerChart := hm.1
  have hPS : localizationAt (S.chartPolynomialLocalization c M) S.residueEvalKernel ≤ adjoinBoundaryLoc S (chartCoordFieldWithKT S c) :=
    (locAt_chartPolynomialLocalization_eq_adjoinBoundaryLoc hS hP hM hm).le.trans (adjoinBoundaryLoc_mono chartCoordField_le_chartCoordFieldWithKT)
  haveI := adjoinBoundaryLoc_isIntegrallyClosed hS (chartCoordFieldWithKT_le_liftFieldAlgClosure hS hP.c1L7 hc)
  exact IndEtale.indEtale_cancellation_subalgebra hPS (adjoinBoundaryLoc_chartCoordFieldWithKT_le_towerLoc hS hP hL hM hm) (towerLoc_localIndEtale_over_locAt_chartPolynomialLocalization hS hP hM hm)
    (adjoinBoundaryLoc_chartCoordFieldWithKT_towerLoc_isLocalHom hS hP hL hM hm)

theorem towerLoc_localIndEtale_over_C0 (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) :
    @LocalIndEtale (adjoinBoundaryLoc S S.liftField) (localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) _ _
      (Subalgebra.inclusion ((adjoinBoundaryLoc_mono (S := S) (liftField_le_chartCoordFieldWithKT (c := c))).trans
        (adjoinBoundaryLoc_chartCoordFieldWithKT_le_towerLoc hS hP hL hM hm))).toRingHom.toAlgebra := by
  have hc : c.IsTowerChart := hm.1
  have h1 := adjoinBoundaryLoc_mono (S := S) (liftField_le_chartCoordFieldWithKT (c := c))
  have h2 := adjoinBoundaryLoc_chartCoordFieldWithKT_le_towerLoc hS hP hL hM hm
  letI : Algebra (adjoinBoundaryLoc S S.liftField) (adjoinBoundaryLoc S (chartCoordFieldWithKT S c)) := (Subalgebra.inclusion h1).toRingHom.toAlgebra
  letI : Algebra (adjoinBoundaryLoc S (chartCoordFieldWithKT S c)) (localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) := (Subalgebra.inclusion h2).toRingHom.toAlgebra
  letI : Algebra (adjoinBoundaryLoc S S.liftField) (localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) := (Subalgebra.inclusion (h1.trans h2)).toRingHom.toAlgebra
  haveI : IsScalarTower (adjoinBoundaryLoc S S.liftField) (adjoinBoundaryLoc S (chartCoordFieldWithKT S c)) (localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) :=
    IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by
      rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
        coe_inclusion_toRingHom, coe_inclusion_toRingHom, coe_inclusion_toRingHom])
  obtain ⟨hl, hess⟩ := C0_adjoinBoundaryLoc_chartCoordFieldWithKT_essentiallyEtale hS hP.c1L7 hc
  exact Curves.Local.Uniformization.localIndEtale_comp essentiallyEtaleTrans hess hl (towerLoc_localIndEtale_over_adjoinBoundaryLoc_chartCoordFieldWithKT hS hP hL hM hm)

theorem towerLoc_localIndEtale_over_boundaryNormalization (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) :
    @LocalIndEtale S.kummerNormalization (localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) _ _
      (Subalgebra.inclusion (boundaryNormalization_le_towerLoc hS hP hL hM hm)).toRingHom.toAlgebra := by
  have hPS : adjoinBoundaryLoc S S.liftField ≤ S.kummerNormalization := paramPolyLocalization_le_Osharp hS
  haveI := boundaryNormalization_isIntegrallyClosed hS
  exact IndEtale.indEtale_cancellation_subalgebra hPS (boundaryNormalization_le_towerLoc hS hP hL hM hm) (towerLoc_localIndEtale_over_C0 hS hP hL hM hm)
    (boundaryNormalization_towerLoc_isLocalHom hS hP hL hM hm)

end Foliation.AllRanks.Local.TowerCharts

namespace Foliation.AllRanks.Local.TowerCharts

open RuleLists

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem towerChartLocalizationIndEtale : TowerChartLocalizationIndEtale (k := k) (Ω := Ω) (E := E) := by
  intro S hSG L hL Cq hCq c M hM hm
  have hS := hSG.toIsStandardRings
  have hP := hasSettingValuationFacts_of_toIsStandardRings hS
  exact ⟨ev_eq_zero_iff_mem_scaledParamIdeal hS hP hM hm, boundaryNormalization_le_towerLoc hS hP hL hM hm, towerLoc_localIndEtale_over_boundaryNormalization hS hP hL hM hm⟩

end Foliation.AllRanks.Local.TowerCharts
