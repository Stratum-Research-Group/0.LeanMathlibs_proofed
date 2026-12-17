import Foliation.Curves.GlobalStep.TauPowerIntegralClosure

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

theorem tauIdealIntegralInclusion : TauIdealIntegralInclusion.{u} := by
  intro k K _ _ _ _ D X W β hX hF G R hR
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have E := GluingBlowupData.modificationFacts hX hF G.blowupData.pairData
  have hJ₀ := G.blowupData.pairData.isFrameSupportedIdeal_isStructure₀.1
  have hW₀M : IsPrincipalizingBlowupModel D X G.blowupData.pairData.normalizedBlowup₀ := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ₀).1.1
  have hPGχ : IsPreGood D X G.blowupData.pairData.normalizedBlowup₀ G.blowupData.pairData.chiNonnegPart₀ :=
    GluingBlowupData.isPreGood_of_subset G.blowupData.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1 E.Vχ₀o (GluingBlowupData.posPart_subset _ _ _)
  have hVχv : IsNormalVariety G.blowupData.pairData.chiNonnegPart₀ := GluingBlowupData.isVariety_of_isOpenIn E.isVariety_blowup₀ E.Vχ₀o ⟨R, hR⟩
  have hVχW : LiesOver G.blowupData.pairData.chiNonnegPart₀ W := fun R hR => E.modif_blowup₀.1 R (E.Vχ₀o.1 hR)
  obtain ⟨hm, -, heqm, hτI, hτP, hτC, -⟩ := G.isTauAndBIdeals
  have heqχ : ∀ R ∈ G.blowupData.pairData.chiNonnegPart₀, ∃ g : K, IsDeltaLocalEquation D X G.blowupData.pairData.normalizedBlowup₀ G.tauMult R g :=
    fun R hR => heqm R (GluingBlowupData.posPart_subset _ _ _ hR)
  have hτZ : IsCosupportedInNonGoodLocus D X G.blowupData.pairData.chiNonnegPart₀ G.Iτ := isCosupportedInNonGoodLocus_of_isCosupportedIn_pull hX hF hVχv hVχW
    (GluingBlowupData.isCoherentIdeal_of_subset hτI (GluingBlowupData.posPart_subset _ _ _)) (fun R hR => hτC R (GluingBlowupData.posPart_subset _ _ _ hR))
  have hτP' : ∀ R ∈ G.blowupData.pairData.chiNonnegPart₀, IsPrincipalAt G.Iτ R := fun R hR => hτP R (GluingBlowupData.posPart_subset _ _ _ hR)
  obtain ⟨haI, -, -, -⟩ := G.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart
  obtain ⟨-, haPI, -, haPicl, -⟩ := G.twistedPowIdeal_spec
  have haTI : IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ G.tauBracket := G.isTwistedBracketPower_centre.1

  obtain ⟨L, iF, iA, ikL, iST, ch, i₀, hchm, hRA, hIτch⟩ :=
    exists_kummerChart_generating_of_mem kummerChartExists chartsWithGeneratorCover hX hW₀M hPGχ hm heqχ hτZ hτP' hR
  letI := iF; letI := iA; letI := ikL; haveI := iST

  obtain ⟨S, hSfin, hSA, ⟨s₀, hs₀S, -⟩, hSgen⟩ := haI ch.A ch.isChart ch.spec_subset
  obtain ⟨r, fe, hfe⟩ := hSfin.fin_embedding
  set f : Fin r → K := ⇑fe with hf
  have hGf : IsGeneratedOn ch.A G.blowupData.mergeCentre (Set.range f) :=
    ⟨by rw [hf, hfe]; exact hSA, fun R' hR' => by rw [hf, hfe]; exact hSgen R' hR'⟩
  obtain ⟨S', hS'fin, hS'A, -, hS'gen⟩ := haPI ch.A ch.isChart ch.spec_subset
  obtain ⟨r', fe', hfe'⟩ := hS'fin.fin_embedding
  set f' : Fin r' → K := ⇑fe' with hf'
  have hGf' : IsGeneratedOn ch.A (G.blowupData.twistedPowIdeal G.deltaDiffIdeal G.twistExp) (Set.range f') :=
    ⟨by rw [hf', hfe']; exact hS'A, fun R' hR' => by rw [hf', hfe']; exact hS'gen R' hR'⟩
  obtain ⟨-, hsame⟩ := G.isTwistedBracketPower_centre.2.2 L ch hchm i₀ hIτch r f hGf
  obtain ⟨haTpeq, -⟩ := G.isTwistedBracketPower_twisted.2.2 L ch hchm i₀ hIτch r' f' hGf'

  have hA' : ∀ x, x ∈ ch.A' ↔ IsIntegral ch.A x := fun x => by rw [← SetLike.mem_coe, ch.A'_eq]; rfl
  have hgint : ∀ x ∈ insert ch.g (Set.range ch.t), IsIntegral K x := by
    rintro z (rfl | ⟨i, rfl⟩)
    · exact IsIntegral.of_pow ch.m_pos (by rw [ch.g_pow]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow ch.m_pos (by rw [ch.t_pow]; exact isIntegral_algebraMap)
  have hBc : IsAffineChart ch.A' := isChart_integralClosure_of_finite ch.A ch.isChart (insert ch.g (Set.range ch.t))
    ((Set.finite_range _).insert _) (fun z hz => (hgint z hz).isAlgebraic) ch.adjoin_eq_top ch.A' ch.A'_eq
  have hδ := kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation rootScaledDerivationPreservesKummerNormalisation hX hW₀M hPGχ ch
  have hTA : ch.T i₀ ∈ ch.A := kummerChart_T_mem_chart hPGχ hτZ ch i₀ hIτch
  have ht : ch.t i₀ ∈ ch.A' := kummerChart_root_mem_of_mem ch i₀ hTA
  have hdt : ch.δ (ch.t i₀) ∈ ch.A' :=
    kummerChart_derivation_root_mem rootScaledDerivationPreservesKummerNormalisation hX hW₀M hPGχ ch hτZ (ch.T_ne_zero i₀) hTA hIτch ht (ch.t_pow i₀)
  set F : Fin r → L := fun i => algebraMap K L (f i) with hF
  have hFA' : ∀ i, F i ∈ ch.A' := fun i => kummerChart_algebraMap_mem_integralClosure' ch (hGf.1 ⟨i, rfl⟩)
  set J : Submodule ch.A' L := Submodule.span ch.A' (GluingBlowupData.tauGenerators (ch.t i₀) ch.δ F) with hJ

  have hstep : ∀ i, algebraMap K L (f' i) ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' ((J ^ G.twistExp : Submodule ch.A' L) : Set L) := by
    intro i
    rw [(ChartProperties.integralClosureAxioms k).val]
    intro O3 hO3 hA'O3
    let OK : Subalgebra k K := O3.comap (IsScalarTower.toAlgHom k K L)
    have hOKmem : ∀ x : K, x ∈ OK ↔ algebraMap K L x ∈ O3 := fun x => Iff.rfl
    have hOKval : IsValuationSubalgebra OK := fun x => by
      rcases hO3 (algebraMap K L x) with h | h
      · exact Or.inl ((hOKmem x).2 h)
      · right; rw [hOKmem, map_inv₀]; exact h
    have hAOK : ch.A ≤ OK := fun x hx => (hOKmem x).2 (hA'O3 (kummerChart_algebraMap_mem_integralClosure' ch hx))
    obtain ⟨hOKloc, -, hOKgen⟩ := (ChartProperties.subalgebraSpectrumProperties k).val hOKval
    obtain ⟨R', ⟨hR'A, hdOK⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hOKloc hAOK
    have hR'V : R' ∈ G.blowupData.pairData.chiNonnegPart₀ := ch.spec_subset hR'A
    have hmemaP : f' i ∈ G.blowupData.twistedPowIdeal G.deltaDiffIdeal G.twistExp R' := by
      rw [hGf'.2 R' hR'A]; exact Submodule.subset_span ⟨i, rfl⟩
    have hicl := haPicl R' hR'V hmemaP
    rw [(ChartProperties.integralClosureAxioms k).val] at hicl
    have hsp := hicl OK hOKval hdOK.1
    have hne : (Set.range f).Nonempty := ⟨s₀, by rw [hf, hfe]; exact hs₀S⟩
    obtain ⟨g, hgS, hgspan⟩ := hOKgen (Set.range f) (Set.finite_range f) hne
    have hrangeOK : ∀ s ∈ Set.range f, s ∈ spanIn OK {g} := fun s hs => by
      rw [← hgspan]; exact Submodule.subset_span hs
    have hpow : powIdeal G.blowupData.mergeCentre G.twistExp R' ⊆ spanIn OK {g ^ G.twistExp} := by
      intro z hz
      have e : G.blowupData.mergeCentre R' = spanIn R' (Set.range f) := hGf.2 R' hR'A
      have hz' : z ∈ (Submodule.span R' (Set.range f)) ^ G.twistExp := by
        unfold powIdeal at hz; rw [e] at hz; unfold spanIn at hz; rwa [Submodule.span_eq] at hz
      exact GluingBlowupData.mem_spanIn_pow_of_forall_mem hdOK.1 hrangeOK G.twistExp z hz'
    have hsp' : f' i ∈ spanIn OK {g ^ G.twistExp} := by
      unfold spanIn at hsp ⊢
      exact Submodule.span_le.2 hpow hsp
    rw [GluingBlowupData.mem_spanIn_singleton] at hsp'
    obtain ⟨u, hu, hfu⟩ := hsp'
    obtain ⟨i₁, rfl⟩ := hgS
    have hgJ : F i₁ ∈ J := Submodule.subset_span ⟨0, i₁, by simp⟩
    have hgM : F i₁ ^ G.twistExp ∈ J ^ G.twistExp := Submodule.pow_mem_pow J hgJ G.twistExp
    rw [hfu, map_mul, map_pow]
    have := Submodule.smul_mem (Submodule.span O3 ((J ^ G.twistExp : Submodule ch.A' L) : Set L))
      (⟨algebraMap K L u, (hOKmem u).1 hu⟩ : O3) (Submodule.subset_span hgM)
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    exact this

  have hcore : ∀ i j, ch.t i₀ ^ j * (⇑ch.δ)^[j] (algebraMap K L (f' i)) ∈
      Desingularization.LogRegularModels.integralClosureIdeal ch.A' ((J ^ G.twistExp : Submodule ch.A' L) : Set L) := fun i =>
    GluingBlowupData.pow_mul_derivation_iterate_mem_icl hBc ch.δ hδ ht hdt F hFA' G.twistExp (kummerChart_algebraMap_mem_integralClosure' ch (hGf'.1 ⟨i, rfl⟩)) (hstep i)

  have hRpt : IsPoint R := ⟨ch.A, ch.isChart, hRA⟩
  have hRnoeth : IsNoetherianRing R := ((ChartProperties.subalgebraSpectrumProperties k).pt hRpt).2.2.2.1
  have hPI : IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ (powIdeal G.tauBracket G.twistExp) := ((ChartProperties.idealSheafAxioms k).ops haTI haTI).2.2.1 G.twistExp
  have hPsub : powIdeal G.tauBracket G.twistExp R ⊆ R := isCoherentIdeal_subset hVχv hPI hR
  obtain ⟨T₀, hT₀P, hT₀fin, hT₀span⟩ := (ChartProperties.subalgebraSpectrumProperties k).fin_span hRnoeth hPsub
  have hiclT₀ : Desingularization.LogRegularModels.integralClosureIdeal R (powIdeal G.tauBracket G.twistExp R) = Desingularization.LogRegularModels.integralClosureIdeal R T₀ := by
    rw [← ((ChartProperties.integralClosureAxioms k).span (R := R) (I := powIdeal G.tauBracket G.twistExp R)).2.1, ← hT₀span,
      ((ChartProperties.integralClosureAxioms k).span (R := R) (I := T₀)).2.1]
  have hAR : ch.A ≤ R := GluingBlowupData.le_of_mem_spec hRA
  have hTA' : ∀ y ∈ GluingBlowupData.tauGenerators (ch.t i₀) ch.δ F, ∃ x ∈ ch.twistedDerivativeIdeal f i₀, (x : L) = y := by
    rintro y ⟨j, i, rfl⟩
    refine ⟨⟨_, ch.A'.mul_mem (ch.A'.pow_mem ht j) (GluingBlowupData.derivation_iterate_mem hδ j (hFA' i))⟩,
      Ideal.subset_span ⟨j, i, rfl⟩, rfl⟩
  rw [haTpeq R hRA, hiclT₀]
  apply (ChartProperties.integralClosureAxioms k).mono le_rfl
  have hX0 : ch.twistedDerivativePowSet f' i₀ ⊆ Desingularization.LogRegularModels.integralClosureIdeal R T₀ := by
    rintro x ⟨j, i, hx⟩
    by_cases hx0 : x = 0
    · rw [hx0]; exact (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.zero_mem _)
    apply mem_icl_of_forall_isValuationSubalgebra_extension (L := L) hT₀fin
    intro O3 hO3 hRO3
    have hA'O3 : ch.A' ≤ O3 := fun y hy =>
      mem_valuationRing_of_isIntegral hO3 (le_trans (imageInExtension_mono hAR) hRO3) ((hA' y).1 hy)
    have hy := ((ChartProperties.integralClosureAxioms k).val).1 (hcore i j) O3 hO3 hA'O3
    rcases isValuationSubalgebra_mem_span_eq_zero_or_multiple hO3 le_rfl hy with hy0 | ⟨s, hsJ, c, hc, hys⟩
    · exfalso; apply hx0
      apply (algebraMap K L).injective
      rw [hx, hy0, map_zero, zero_pow ch.m_pos.ne']
    have hsm : s ^ G.tauMult ∈ (J ^ G.tauMult) ^ G.twistExp := by
      rw [← pow_mul, mul_comm, pow_mul]; exact Submodule.pow_mem_pow _ hsJ _
    have hJm : ∀ z ∈ J ^ G.tauMult, z ∈ Submodule.span O3 (algebraMap K L '' G.tauBracket R) := by
      intro z hz
      obtain ⟨xI, hxI, rfl⟩ := GluingBlowupData.exists_mem_pow_of_mem_span_pow (ch.twistedDerivativeIdeal f i₀) (GluingBlowupData.tauGenerators (ch.t i₀) ch.δ F) hTA' G.tauMult z hz
      have h1 : (xI : L) ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier ((ch.twistedDerivativeIdeal f i₀) ^ G.tauMult)) :=
        (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span ⟨xI, hxI, rfl⟩)
      rw [hsame] at h1
      have h2 := ((ChartProperties.integralClosureAxioms k).val).1 h1 O3 hO3 hA'O3
      unfold spanIn at h2
      refine (Submodule.span_le.2 ?_) h2
      rintro _ ⟨e, he, rfl⟩
      have h3 := mem_span_of_mem_ideal_span he
      have h4 : (e : L) ∈ Submodule.span O3 (Subtype.val '' {x : ch.A' | ∃ f ∈ sections ch.A G.tauBracket,
          (x : L) = algebraMap K L f}) := FrameOfVariety.spanIn_mono hA'O3 h3
      refine (Submodule.span_mono ?_) h4
      rintro _ ⟨x', ⟨f₀, hf₀, hx'⟩, rfl⟩
      exact ⟨f₀, hf₀.2 R hRA, hx'.symm⟩
    have hsm' := GluingBlowupData.mem_span_image_pow_of_mem_pow hA'O3 (J ^ G.tauMult) hRO3 (G.tauBracket R) hJm G.twistExp _ hsm
    have hsm'' : s ^ G.tauMult ∈ Submodule.span O3 (algebraMap K L '' T₀) := by
      refine (Submodule.span_le.2 ?_) hsm'
      rintro _ ⟨p, hp, rfl⟩
      have : p ∈ spanIn R T₀ := by rw [hT₀span]; exact Submodule.subset_span hp
      exact algebraMap_mem_span_of_mem_spanIn hRO3 this
    have hxe : algebraMap K L x = c ^ G.tauMult * s ^ G.tauMult := by rw [hx, hys, mul_pow, hchm]
    have hxmem : algebraMap K L x ∈ Submodule.span O3 (algebraMap K L '' T₀) := by
      rw [hxe]
      have := Submodule.smul_mem (Submodule.span O3 (algebraMap K L '' T₀)) (⟨c ^ G.tauMult, O3.pow_mem hc _⟩ : O3) hsm''
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
    rcases isValuationSubalgebra_mem_span_eq_zero_or_multiple hO3 le_rfl hxmem with h0 | ⟨s', ⟨t₀, ht₀, rfl⟩, c', hc', he⟩
    · exfalso; apply hx0; apply (algebraMap K L).injective; rw [h0, map_zero]
    · exact ⟨t₀, ht₀, c', hc', he⟩
  intro z hz
  rw [← ((ChartProperties.integralClosureAxioms k).span (R := R) (I := T₀)).1]
  unfold spanIn at hz ⊢
  exact (Submodule.span_le.2 (fun y hy => Submodule.subset_span (hX0 hy))) hz

theorem bracketPushforwardIntegralClosureBound : BracketPushforwardIntegralClosureBound.{u} := bracketPushforwardIntegralClosureBound_of_tauIdealIntegralInclusion tauIdealIntegralInclusion

end Foliation.Curves.GlobalStep
