import Foliation.Curves.GlobalStep.IdealNormStalk

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem preimageModel_sig'_eq_preimageModel_overlap (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (C : GluingDivisorData D X W β) :
    preimageModel C.centreBlowup (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) = preimageModel C.blowupData.mergeBlowup (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  by_cases hne : (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    ext R
    simp only [preimageModel, Set.mem_setOf_eq, Set.mem_empty_iff_false, false_and, exists_false, and_false]
  obtain ⟨R₀₀, hR₀₀⟩ := hne
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hJ₀ := C.blowupData.pairData.isFrameSupportedIdeal_isStructure₀.1
  obtain ⟨hW₀v, hW₀m⟩ := isFrameBlowupModel_isVariety_modif hWv (⟨_, hJ₀, rfl⟩ : IsFrameBlowupModel W β C.blowupData.pairData.normalizedBlowup₀)
  have hVχo : IsOpenSubspace C.blowupData.pairData.chiNonnegPart₀ C.blowupData.pairData.normalizedBlowup₀ := GluingDivisorData.isOpenIn_chiNonnegPart₀ hX hF C.blowupData.pairData
  have hVge : IsOpenSubspace (C.blowupData.pairData.psiGePart 3) C.blowupData.pairData.normalizedBlowup₀ := GluingDivisorData.isOpenIn_Vge hX hF C.blowupData.pairData three_mem_psiThresholds
  have hO₀W : IsOpenSubspace (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) C.blowupData.pairData.normalizedBlowup₀ := (ChartProperties.normalVarietyProperties k).inter hVχo hVge
  have hO₀v : IsNormalVariety (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) := (ChartProperties.normalVarietyProperties k).openVar K _ _ hW₀v hO₀W ⟨R₀₀, hR₀₀⟩
  have hVχv : IsNormalVariety C.blowupData.pairData.chiNonnegPart₀ := (ChartProperties.normalVarietyProperties k).openVar K _ _ hW₀v hVχo ⟨R₀₀, hR₀₀.1⟩
  have hV₀'v : IsNormalVariety C.blowupData.pairData.chiOrPsiLeOnePart := GluingDivisorData.isVariety_V₀' hX hF C ⟨R₀₀, Or.inl hR₀₀.1⟩
  have hO₀χ : IsOpenSubspace (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) C.blowupData.pairData.chiNonnegPart₀ := ⟨Set.inter_subset_left, hO₀W.2⟩
  have hO₀' : IsOpenSubspace (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) C.blowupData.pairData.chiOrPsiLeOnePart := ⟨fun R hR => Or.inl hR.1, hO₀W.2⟩
  obtain ⟨haI, hacos, hanbl, -⟩ := C.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart
  have hV01eq : C.blowupData.mergeBlowup = normalizedBlowup C.blowupData.pairData.chiNonnegPart₀ C.blowupData.mergeCentre := hanbl.symm
  have hnv := (ChartProperties.normalizedBlowupChartDescription k).var hVχv haI
  have hV01v : IsNormalVariety C.blowupData.mergeBlowup := by rw [hV01eq]; exact hnv.1
  have hModif : IsProperBirational C.blowupData.mergeBlowup C.blowupData.pairData.chiNonnegPart₀ := by rw [hV01eq]; exact hnv.2.1
  have haPI := C.twistedPowIdeal_spec.2.1
  have hres : ∀ J : IdealSheaf k K, IsCoherentIdeal C.blowupData.pairData.chiNonnegPart₀ J → IsCoherentIdeal (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) J :=
    fun J hJ => GluingDivisorData.isCoherentIdeal_of_subset hJ Set.inter_subset_left
  have haO := hres _ haI
  have haPO := hres _ haPI
  have hamO : IsCoherentIdeal (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) (powIdeal C.blowupData.mergeCentre C.tauMult) := ((ChartProperties.idealSheafAxioms k).ops haO haO).2.2.1 _
  have hapO : IsCoherentIdeal (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) (powIdeal (C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp) C.tauMult) :=
    ((ChartProperties.idealSheafAxioms k).ops haPO haPO).2.2.1 _
  have hPO : IsCoherentIdeal (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) (mulIdeal (powIdeal C.blowupData.mergeCentre C.tauMult) (powIdeal (C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp) C.tauMult)) :=
    ((ChartProperties.idealSheafAxioms k).ops hamO hapO).1
  have hJO : IsCoherentIdeal (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) (mulIdeal (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.firstCentreIdeal) (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.secondCentreIdeal)) :=
    GluingDivisorData.isCoherentIdeal_of_subset (GluingDivisorData.isCoherentIdeal_mulIdeal_extendByUnitIdeal_firstCentreIdeal_secondCentreIdeal hX hF C) (fun R hR => Or.inl hR.1)

  have h1 : normalizedBlowup (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) C.blowupData.mergeCentre = preimageModel C.blowupData.mergeBlowup (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) := by
    rw [((ChartProperties.normalizedBlowupChartDescription k).res hVχv haI hO₀χ).1, hV01eq]; rfl

  have h2 : normalizedBlowup (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) (mulIdeal (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.firstCentreIdeal) (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.secondCentreIdeal)) =
      preimageModel C.centreBlowup (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) := by
    rw [((ChartProperties.normalizedBlowupChartDescription k).res hV₀'v (GluingDivisorData.isCoherentIdeal_mulIdeal_extendByUnitIdeal_firstCentreIdeal_secondCentreIdeal hX hF C) hO₀').1]; rfl

  have hicl : ∀ R ∈ C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3,
      Desingularization.LogRegularModels.integralClosureIdeal R (mulIdeal (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.firstCentreIdeal) (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.secondCentreIdeal) R) =
        Desingularization.LogRegularModels.integralClosureIdeal R (mulIdeal (powIdeal C.blowupData.mergeCentre C.tauMult) (powIdeal (C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp) C.tauMult) R) := by
    intro R hR
    have e1 : extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.firstCentreIdeal R = C.firstCentreIdeal R := if_pos hR.1
    have e2 : extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.secondCentreIdeal R = C.secondCentreIdeal R := if_pos hR.1
    have hJeq : mulIdeal (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.firstCentreIdeal) (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.secondCentreIdeal) R = mulIdeal C.firstCentreIdeal C.secondCentreIdeal R := by
      unfold mulIdeal; rw [e1, e2]
    rw [hJeq]
    have hPJ : mulIdeal (powIdeal C.blowupData.mergeCentre C.tauMult) (powIdeal (C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp) C.tauMult) R ⊆ mulIdeal C.firstCentreIdeal C.secondCentreIdeal R := by
      unfold mulIdeal spanIn
      apply Submodule.span_mono
      rintro z ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, Submodule.subset_span (Or.inl (C.isTwistedBracketPower_centre.2.1 R hR.1 hx)), y,
        Submodule.subset_span (Or.inl (C.isTwistedBracketPower_twisted.2.1 R hR.1 hy)), rfl⟩
    have hJP : mulIdeal C.firstCentreIdeal C.secondCentreIdeal R ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (mulIdeal (powIdeal C.blowupData.mergeCentre C.tauMult) (powIdeal (C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp) C.tauMult) R) := by
      intro f hf
      rw [(ChartProperties.normalizedBlowupProperties k).icl_test hVχv hModif (fun R' hR' => Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR') hR.1]
      intro R' hR' hdR'
      have hRl : IsLocalSubalgebra R' := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR'
      have hdd : ∃ R₁ ∈ C.blowupData.pairData.chiNonnegPart₀, Dominates R' R₁ := ⟨R, hR.1, hdR'⟩
      obtain ⟨φ, -, hφ, hall⟩ := exists_generators_on_overlap hX hF C hR hR' hdR'
      obtain ⟨e, he, -⟩ := C.isDeltaDiffIdeal.2.2.2 R' hR'
      obtain ⟨hpa', -, -, hc₁, hc₂⟩ := hall e he
      have hf' : f ∈ spanIn R' (mulIdeal C.firstCentreIdeal C.secondCentreIdeal R) := FrameOfVariety.spanIn_mono hdR'.1 (Submodule.subset_span hf)
      rw [← pull_eq_spanIn hVχv _ hR.1 hRl hdR', ((ChartProperties.idealSheafAxioms k).pull_ops (I := C.firstCentreIdeal) (J := C.secondCentreIdeal) hVχv hRl hdd).1,
        mulIdeal_eq_spanIn_mul_of_principal hc₁ hc₂] at hf'
      apply ((ChartProperties.integralClosureAxioms k).span (R := R') (I := mulIdeal (powIdeal C.blowupData.mergeCentre C.tauMult) (powIdeal (C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp) C.tauMult) R)).2.2.1
      rw [← pull_eq_spanIn hVχv _ hR.1 hRl hdR', ((ChartProperties.idealSheafAxioms k).pull_ops (I := powIdeal C.blowupData.mergeCentre C.tauMult)
        (J := powIdeal (C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp) C.tauMult) hVχv hRl hdd).1,
        mulIdeal_eq_spanIn_mul_of_principal (((ChartProperties.idealSheafAxioms k).pull_ops (I := C.blowupData.mergeCentre) (J := C.blowupData.mergeCentre) hVχv hRl hdd).2.2 C.tauMult ▸
          IdealExtension.powIdeal_eq_spanIn_pow hφ C.tauMult)
          (((ChartProperties.idealSheafAxioms k).pull_ops (I := C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp) (J := C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp) hVχv hRl hdd).2.2 C.tauMult ▸
          IdealExtension.powIdeal_eq_spanIn_pow hpa' C.tauMult)]
      exact hf'
    have hsp := (ChartProperties.integralClosureAxioms k).span (R := R) (I := mulIdeal C.firstCentreIdeal C.secondCentreIdeal R)
    apply Set.Subset.antisymm
    · exact (ChartProperties.integralClosureAxioms k).mono le_rfl hJP
    · exact (ChartProperties.integralClosureAxioms k).mono le_rfl (fun x hx => hsp.2.2.1 (Submodule.subset_span (hPJ hx)))
  have h3 := (ChartProperties.normalizedBlowupProperties k).icl hO₀v hJO hPO hicl

  have h4 := ((ChartProperties.normalizedBlowupProperties k).mul hO₀v hamO hapO).1
  have h5 := (ChartProperties.normalizedBlowupProperties k).pow hO₀v haO (GluingDivisorData.m_pos C)

  have hnvO := (ChartProperties.normalizedBlowupChartDescription k).var hO₀v haO
  have h6 : normalizedBlowup (normalizedBlowup (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) C.blowupData.mergeCentre)
      (pullback (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) (powIdeal (C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp) C.tauMult)) =
      normalizedBlowup (C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) C.blowupData.mergeCentre := by
    refine IdealExtension.nbl_eq_self_of_principal hnvO.1
      ((ChartProperties.idealSheafAxioms k).pull_idl hO₀v (isOpenIn_self hnvO.1) hnvO.2.1.1 hapO).1 ?_
    intro R' hR'
    have hR'' := hR'
    rw [h1] at hR''
    obtain ⟨hR'V, R₀, hR₀, hd⟩ := hR''
    have hRl : IsLocalSubalgebra R' := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR'V
    obtain ⟨φ, -, -, hall⟩ := exists_generators_on_overlap hX hF C hR₀ hR'V hd
    obtain ⟨e, he, -⟩ := C.isDeltaDiffIdeal.2.2.2 R' hR'V
    obtain ⟨hpa', -⟩ := hall e he
    refine ⟨(e * φ ^ C.twistExp) ^ C.tauMult, ?_⟩
    rw [((ChartProperties.idealSheafAxioms k).pull_ops (I := C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp) (J := C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp) hO₀v hRl ⟨R₀, hR₀, hd⟩).2.2 C.tauMult]
    apply IdealExtension.powIdeal_eq_spanIn_pow
    rw [pull_eq_spanIn hO₀v _ hR₀ hRl hd, ← pull_eq_spanIn hVχv _ hR₀.1 hRl hd, hpa']
  rw [← h2, h3, h4, h5, h6, h1]

end

end Foliation.Curves.GlobalStep
