import Foliation.Curves.GlobalStep.DerivOrderAtPreGoodPoint
import Foliation.Curves.GlobalStep.OverlapPrincipalGenerators
import Foliation.Curves.GlobalStep.UnconditionalStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section defs
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

def thirdBlowupCentre (G : GluingDivisorData D X W β) : IdealSheaf k K := addIdeal (pullback G.blowupData.pairData.chiNonnegPart₀ (powIdeal G.Iτ G.deltaDiffMult)) (powIdeal G.deltaDiffIdeal G.tauMult)

noncomputable def thirdBlowup (G : GluingDivisorData D X W β) : Model k K := normalizedBlowup G.blowupData.mergeBlowup (thirdBlowupCentre G)

noncomputable def thirdBlowupModel (G : GluingDivisorData D X W β) : Model k K := normalizedBlowup G.blowupData.mergeModel (extendByClosure G.blowupData.mergeBlowup (thirdBlowupCentre G))

end defs

section setup
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem isPrincipalizingBlowupModel_firstBlowupModel (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingBlowupData D X W β) : IsPrincipalizingBlowupModel D X G.mergeModel := by
  obtain ⟨hB01, -, -, -⟩ := G.mergeBlowupPreGoodInModel
  obtain ⟨J01, hJ01, hW01eq⟩ := id hB01
  exact hW01eq ▸ (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ01).1.1

theorem thirdBlowup_properties (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β) {R' : Subalgebra k K}
    (hR' : R' ∈ G.blowupData.mergeBlowup) :
    IsCoherentIdeal G.blowupData.mergeBlowup (thirdBlowupCentre G) ∧ IsNormalVariety (thirdBlowup G) ∧ LiesOver (thirdBlowup G) G.blowupData.mergeBlowup ∧ IsPrincipalizingBlowupModel D X (thirdBlowupModel G) ∧
      IsPreGood D X (thirdBlowupModel G) (thirdBlowup G) ∧
      (∀ R3 ∈ thirdBlowup G, ∀ R1 ∈ G.blowupData.mergeBlowup, Dominates R3 R1 → ∀ g : K,
        IsDeltaLocalEquation D X G.blowupData.mergeModel G.blowupData.cartierMult R1 g → IsDeltaLocalEquation D X (thirdBlowupModel G) G.blowupData.cartierMult R3 g) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hVχv, hV01v, hOv, hV01W, hV₀v, hVχW⟩ := overlap_isVariety_and_over hX hF G.blowupData hR'
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hW01M := isPrincipalizingBlowupModel_firstBlowupModel hX hF G.blowupData
  have hV01pg : IsPreGood D X G.blowupData.mergeModel G.blowupData.mergeBlowup := G.blowupData.mergeBlowupPreGoodInModel.2.2.1

  have hIτχ : IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ G.Iτ := GluingDivisorData.isCoherentIdeal_of_subset (GluingDivisorData.isCoherentIdeal_Iτ G) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _)
  have hIτcχ : IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ G.Iτ (pullback W β) := GluingDivisorData.isCosupportedIn_of_subset (GluingDivisorData.isCosupportedIn_Iτ G) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _)
  have hIτN : IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ (powIdeal G.Iτ G.deltaDiffMult) := ((ChartProperties.idealSheafAxioms k).ops hIτχ hIτχ).2.2.1 _
  have hIτNc : IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ (powIdeal G.Iτ G.deltaDiffMult) (pullback W β) :=
    ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hVχv) hIτχ hIτχ hIτcχ).2.2.2.1 _
  have hP := (ChartProperties.idealSheafAxioms k).pull_idl hVχv (isOpenIn_self hV01v) hOv hIτN
  have hpp : ∀ S ∈ G.blowupData.mergeBlowup, pullback G.blowupData.pairData.chiNonnegPart₀ (pullback W β) S = pullback W β S := fun S hS =>
    (ChartProperties.idealSheafAxioms k).pull_pull hWv hVχv hVχW (Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hS) (hOv S hS)
  have hcos1 : IsCosupportedIn G.blowupData.mergeBlowup (pullback G.blowupData.pairData.chiNonnegPart₀ (powIdeal G.Iτ G.deltaDiffMult)) (pullback W β) := by
    intro S hS; rw [← hpp S hS]; exact hP.2.1 _ hIτNc S hS
  have hZ1 : IsCosupportedInNonGoodLocus D X G.blowupData.mergeBlowup (pullback G.blowupData.pairData.chiNonnegPart₀ (powIdeal G.Iτ G.deltaDiffMult)) :=
    isCosupportedInNonGoodLocus_of_isCosupportedIn_pull hX hF hV01v hV01W hP.1 hcos1
  obtain ⟨hN, hIhI, hIhc, hD3pt⟩ := G.isDeltaDiffIdeal
  have hIhm : IsCoherentIdeal G.blowupData.mergeBlowup (powIdeal G.deltaDiffIdeal G.tauMult) := ((ChartProperties.idealSheafAxioms k).ops hIhI hIhI).2.2.1 _
  have hZ2 : IsCosupportedInNonGoodLocus D X G.blowupData.mergeBlowup (powIdeal G.deltaDiffIdeal G.tauMult) :=
    isCosupportedInNonGoodLocus_of_isCosupportedIn_pull hX hF hV01v hV01W hIhm (((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hV01v) hIhI hIhI hIhc).2.2.2.1 _)

  have hpr1 : ∀ R ∈ G.blowupData.mergeBlowup, IsPrincipalAt (pullback G.blowupData.pairData.chiNonnegPart₀ (powIdeal G.Iτ G.deltaDiffMult)) R := by
    intro R hR
    obtain ⟨Rχ, hRχ, hd⟩ := hOv R hR
    obtain ⟨T, hT⟩ := GluingDivisorData.principal_Iτ G Rχ (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hRχ)
    refine ⟨T ^ G.deltaDiffMult, ?_⟩
    rw [pull_eq_spanIn hVχv _ hRχ (Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR) hd, IdealExtension.powIdeal_eq_spanIn_pow hT G.deltaDiffMult,
      Seeing.spanIn_spanIn_of_le hd.1]
  have hpr2 : ∀ R ∈ G.blowupData.mergeBlowup, IsPrincipalAt (powIdeal G.deltaDiffIdeal G.tauMult) R := by
    intro R hR
    obtain ⟨e, he, -⟩ := hD3pt R hR
    exact ⟨e ^ G.tauMult, IdealExtension.powIdeal_eq_spanIn_pow he G.tauMult⟩
  obtain ⟨-, hinvP, hsum⟩ := invariantIdealBasicProperties k K D X G.blowupData.mergeModel G.blowupData.mergeBlowup hX hW01M hV01pg
  have hinv := (hsum _ _ hZ1 hZ2 (hinvP _ hZ1 hpr1) (hinvP _ hZ2 hpr2)).1
  have hJI : IsCoherentIdeal G.blowupData.mergeBlowup (thirdBlowupCentre G) := ((ChartProperties.idealSheafAxioms k).ops hP.1 hIhm).2.1
  have hJZ : IsCosupportedInNonGoodLocus D X G.blowupData.mergeBlowup (thirdBlowupCentre G) :=
    ⟨hJI, ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hV01v) hP.1 hIhm hZ1.2).2.1⟩
  obtain ⟨hpg, hpull⟩ := blowupOfInvariantIdealPreGood k K D X G.blowupData.mergeModel G.blowupData.mergeBlowup hX hW01M hV01pg (thirdBlowupCentre G) hJZ hinv
  have hr2 := closureIdealBlowupIsModel k K D X G.blowupData.mergeModel G.blowupData.mergeBlowup hX hW01M hV01pg.1 (thirdBlowupCentre G) hJZ
  have hnv := (ChartProperties.normalizedBlowupChartDescription k).var hV01v hJI
  exact ⟨hJI, hnv.1, hnv.2.1.1, hr2.2.2.2.1, hpg,
    fun R3 hR3 R1 hR1 hd g hg => hpull G.blowupData.cartierMult G.blowupData.isDeltaCartierMultiple.1 R3 hR3 R1 hR1 hd g hg⟩

end setup

section point
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem two_mem_psiThresholds : (2 : ℚ) ∈ psiThresholds := by simp [psiThresholds]

theorem div_pow_mem_at_firstBlowup_point (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β) {R₀ R1 : Subalgebra k K}
    (hR₀ : R₀ ∈ G.blowupData.pairData.chiNonnegPart₀ ∩ G.blowupData.pairData.psiGePart 2) (hR1 : R1 ∈ G.blowupData.mergeBlowup) (hd1 : Dominates R1 R₀) {φ e bg : K}
    (hφ : pullback G.blowupData.pairData.chiNonnegPart₀ G.blowupData.mergeCentre R1 = spanIn R1 {φ}) (he : G.deltaDiffIdeal R1 = spanIn R1 {e})
    (hbg : G.bIdeal R₀ = spanIn R₀ {bg}) :
    bg / φ ^ G.tauMult ∈ R1 ∧ bg ^ G.twistExp / (e * φ ^ G.twistExp) ^ G.tauMult ∈ R1 := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hVχv, hV01v, hOv, hV01W, hV₀v, hVχW⟩ := overlap_isVariety_and_over hX hF G.blowupData hR1
  have hR₀V : R₀ ∈ G.blowupData.pairData.structureSpace₀ := GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR₀.1
  obtain ⟨haI, hacos, -, -⟩ := G.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart
  obtain ⟨hM0, haPI, haPpull, -, haPcos⟩ := G.twistedPowIdeal_spec
  have hpa' : pullback G.blowupData.pairData.chiNonnegPart₀ (G.blowupData.twistedPowIdeal G.deltaDiffIdeal G.twistExp) R1 = spanIn R1 {e * φ ^ G.twistExp} := by
    rw [haPpull R1 hR1]
    exact mulIdeal_eq_spanIn_mul_of_principal he (IdealExtension.powIdeal_eq_spanIn_pow hφ G.twistExp)
  have hbg0 : bg ≠ 0 := coherentIdeal_generator_ne_zero hV₀v (GluingDivisorData.isCoherentIdeal_Ib G) hR₀V hbg
  have hbgR : bg ∈ R₀ := ((ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV₀v) (GluingDivisorData.isCoherentIdeal_Ib G) hR₀V).1
    (hbg ▸ mem_spanIn_singleton_self R₀ bg)
  have hC₁ : (0 : ℝ) < G.centreValBound := by exact_mod_cast G.centreVal_le.1
  have hvb : ∀ w : AnalyticFrameLocus W β, w.pt.R = ⊤ → w.pt.HasCenter R₀ →
      (G.tauMult : ℝ) * G.centreValBound ≤ - Real.log (w.pt.v bg) := by
    intro w hwt hc
    have hwb := G.isTauAndBIdeals.2.2.2.2.2.2.2.2.2.2 w ⟨R₀, hR₀V, hc⟩
    have hnb : idealNorm G.blowupData.pairData.structureSpace₀ G.bIdeal w.pt = w.pt.v bg := by
      obtain ⟨⟨g, hg, hgv⟩, -⟩ := (ChartProperties.valuationPointAxioms k).norm (J := G.bIdeal) hV₀v hR₀V hc (Set.finite_singleton bg)
        (Set.singleton_nonempty bg) (Set.singleton_subset_iff.2 hbgR) hbg
      rw [Set.mem_singleton_iff.1 hg] at hgv; exact hgv
    unfold negLogIdealNorm at hwb
    rw [hnb] at hwb
    rw [hwb]
    have hψ2 : (2 : ℝ) ≤ G.blowupData.pairData.ψ w := by
      have := le_psi_of_centre_mem_superlevel hX hF G.blowupData.pairData two_mem_psiThresholds hR₀.2 w hc
      exact_mod_cast this
    have hmax : (1 : ℝ) ≤ max 0 (G.blowupData.pairData.ψ w - 1) := le_max_of_le_right (by linarith)
    have hmr : (0 : ℝ) ≤ G.tauMult := Nat.cast_nonneg _
    have h3 : G.centreValBound * 1 ≤ G.centreValBound * max 0 (G.blowupData.pairData.ψ w - 1) := mul_le_mul_of_nonneg_left hmax hC₁.le
    have h4 := mul_le_mul_of_nonneg_left h3 hmr
    linarith
  refine ⟨?_, ?_⟩
  · exact div_pow_mem_of_negLogIdealNorm_ge hX hF G haI hacos (K₁ := G.centreValBound) (fun w hw => (G.centreVal_le.2 w hw).1) hR₀.1 hR1 hd1 hφ hbg0 hbgR
      (fun w hwt hc => hvb w hwt hc)
  · refine div_pow_mem_of_negLogIdealNorm_ge hX hF G haPI haPcos (K₁ := G.twistExp * G.centreValBound) (fun w hw => (G.centreVal_le.2 w hw).2) hR₀.1 hR1 hd1 hpa'
      (pow_ne_zero _ hbg0) (R₀.pow_mem hbgR _) (fun w hwt hc => ?_)
    have := hvb w hwt hc
    rw [pt_v_pow w.pt hwt, Real.log_pow]
    have hmr : (0 : ℝ) ≤ G.tauMult := Nat.cast_nonneg _
    have hMr : (1 : ℝ) ≤ G.twistExp := by exact_mod_cast hM0
    have h5 : (G.twistExp : ℝ) * (G.tauMult * G.centreValBound) ≤ G.twistExp * (-Real.log (w.pt.v bg)) :=
      mul_le_mul_of_nonneg_left this (by linarith)
    nlinarith

theorem idealsPrincipal_at_thirdBlowup_point (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β) {R₀ R1 R3 : Subalgebra k K}
    (hR₀ : R₀ ∈ G.blowupData.pairData.chiNonnegPart₀ ∩ G.blowupData.pairData.psiGePart 2) (hR1 : R1 ∈ G.blowupData.mergeBlowup) (hd1 : Dominates R1 R₀)
    (hR3 : R3 ∈ thirdBlowup G) (hd3 : Dominates R3 R1)
    (heff : ∀ T e : K, G.Iτ R₀ = spanIn R₀ {T} → G.deltaDiffIdeal R1 = spanIn R1 {e} → T ^ G.deltaDiffMult / e ^ G.tauMult ∈ R3) :
    ∃ φ : K, φ ≠ 0 ∧ pullback G.blowupData.pairData.chiNonnegPart₀ G.blowupData.mergeCentre R1 = spanIn R1 {φ} ∧ ∀ e : K, G.deltaDiffIdeal R1 = spanIn R1 {e} →
      pullback G.blowupData.pairData.chiNonnegPart₀ (G.blowupData.twistedPowIdeal G.deltaDiffIdeal G.twistExp) R1 = spanIn R1 {e * φ ^ G.twistExp} ∧
      pullback G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal R3 = spanIn R3 {φ ^ G.tauMult} ∧
      pullback G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal R3 = spanIn R3 {(e * φ ^ G.twistExp) ^ G.tauMult} := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hVχv, hV01v, hOv, hV01W, hV₀v, hVχW⟩ := overlap_isVariety_and_over hX hF G.blowupData hR1
  obtain ⟨-, hV3v, hO3, hW3M, hV3pg, hpull⟩ := thirdBlowup_properties hX hF G hR1
  have hR3l : IsLocalSubalgebra R3 := Seeing.isLocalSubalgebra_of_mem_isVariety hV3v hR3
  have hR1l : IsLocalSubalgebra R1 := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR1
  have hd30 : Dominates R3 R₀ := Seeing.dominates_trans hd3 hd1
  have hdd : ∃ R ∈ G.blowupData.pairData.chiNonnegPart₀, Dominates R3 R := ⟨R₀, hR₀.1, hd30⟩
  have hR₀V : R₀ ∈ G.blowupData.pairData.structureSpace₀ := GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR₀.1
  obtain ⟨haI, hacos, hanbl, -⟩ := G.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart
  have hV01eq : G.blowupData.mergeBlowup = normalizedBlowup G.blowupData.pairData.chiNonnegPart₀ G.blowupData.mergeCentre := hanbl.symm
  have hnv := (ChartProperties.normalizedBlowupChartDescription k).var hVχv haI
  obtain ⟨φ, hφ⟩ : IsPrincipalAt (pullback G.blowupData.pairData.chiNonnegPart₀ G.blowupData.mergeCentre) R1 := by
    have := hR1; rw [hV01eq] at this; exact hnv.2.2.1 R1 this
  have hφ0 : φ ≠ 0 := coherentIdeal_generator_ne_zero hV01v ((ChartProperties.idealSheafAxioms k).pull_idl hVχv (isOpenIn_self hV01v) hOv haI).1 hR1 hφ

  have htr : ∀ (c : IdealSheaf k K) (g : K), pullback G.blowupData.pairData.chiNonnegPart₀ c R1 = spanIn R1 {g} →
      pullback G.blowupData.pairData.chiNonnegPart₀ c R3 = spanIn R3 {g} := by
    intro c g hg
    have h1 : spanIn R3 (c R₀) = spanIn R3 (spanIn R1 (c R₀)) := (Seeing.spanIn_spanIn_of_le hd3.1 (c R₀)).symm
    rw [pull_eq_spanIn hVχv c hR₀.1 hR3l hd30, h1, ← pull_eq_spanIn hVχv c hR₀.1 hR1l hd1, hg, Seeing.spanIn_spanIn_of_le hd3.1]

  obtain ⟨hN, hIhI, hIhc, hD3pt⟩ := G.isDeltaDiffIdeal
  obtain ⟨e₁, he₁, -⟩ := hD3pt R1 hR1
  have he₁0 : e₁ ≠ 0 := coherentIdeal_generator_ne_zero hV01v hIhI hR1 he₁
  have hIh3 : pullback G.blowupData.mergeBlowup G.deltaDiffIdeal R3 = spanIn R3 {e₁} := by
    rw [pull_eq_spanIn hV01v G.deltaDiffIdeal hR1 hR3l hd3, he₁, Seeing.spanIn_spanIn_of_le hd3.1]
  have heff3 : ∀ T e : K, G.Iτ R₀ = spanIn R₀ {T} → pullback G.blowupData.mergeBlowup G.deltaDiffIdeal R3 = spanIn R3 {e} →
      T ^ G.deltaDiffMult / e ^ G.tauMult ∈ R3 := by
    intro T e hT he
    have h0 := heff T e₁ hT he₁
    have hu : IsUnitIn R3 (e / e₁) := GluingBlowupData.isUnitIn_div_of_spanIn_eq he₁0 (he.symm.trans hIh3)
    have he0 : e ≠ 0 := by
      intro h; apply hu.2.1; rw [h, zero_div]
    have : T ^ G.deltaDiffMult / e ^ G.tauMult = T ^ G.deltaDiffMult / e₁ ^ G.tauMult * ((e / e₁)⁻¹) ^ G.tauMult := by
      rw [inv_div, div_pow, div_mul_div_comm, mul_comm (e₁ ^ G.tauMult) (e ^ G.tauMult),
        mul_div_mul_right _ _ (pow_ne_zero _ he₁0)]
    rw [this]
    exact R3.mul_mem h0 (R3.pow_mem hu.2.2 _)
  obtain ⟨φa, -, hφa, haT⟩ := derivOrder_bound_at_preGood_point hX hF G haI hacos G.isTwistedBracketPower_centre hW3M hV3pg hV3v hO3 hpull hR₀.1 hR3 hd30
    ⟨φ, htr _ _ hφ⟩ heff3
  have hφφa : spanIn R3 {φa ^ G.tauMult} = spanIn R3 {φ ^ G.tauMult} := spanIn_singleton_pow_eq (hφa.symm.trans (htr _ _ hφ)) G.tauMult
  rw [hφφa] at haT
  refine ⟨φ, hφ0, hφ, fun e he => ?_⟩
  obtain ⟨hM0, haPI, haPpull, -, haPcos⟩ := G.twistedPowIdeal_spec
  have hpa' : pullback G.blowupData.pairData.chiNonnegPart₀ (G.blowupData.twistedPowIdeal G.deltaDiffIdeal G.twistExp) R1 = spanIn R1 {e * φ ^ G.twistExp} := by
    rw [haPpull R1 hR1]
    exact mulIdeal_eq_spanIn_mul_of_principal he (IdealExtension.powIdeal_eq_spanIn_pow hφ G.twistExp)
  obtain ⟨φ', -, hφ', haTp⟩ := derivOrder_bound_at_preGood_point hX hF G haPI haPcos G.isTwistedBracketPower_twisted hW3M hV3pg hV3v hO3 hpull hR₀.1 hR3 hd30
    ⟨_, htr _ _ hpa'⟩ heff3
  have hφφ' : spanIn R3 {φ' ^ G.tauMult} = spanIn R3 {(e * φ ^ G.twistExp) ^ G.tauMult} :=
    spanIn_singleton_pow_eq (hφ'.symm.trans (htr _ _ hpa')) G.tauMult
  rw [hφφ'] at haTp

  have hpow : ∀ c cT : IdealSheaf k K, (∀ R ∈ G.blowupData.pairData.chiNonnegPart₀, powIdeal c G.tauMult R ⊆ cT R) → ∀ g : K,
      pullback G.blowupData.pairData.chiNonnegPart₀ c R3 = spanIn R3 {g} → cT R₀ ⊆ spanIn R3 {g ^ G.tauMult} →
      pullback G.blowupData.pairData.chiNonnegPart₀ cT R3 = spanIn R3 {g ^ G.tauMult} := by
    intro c cT hsub g hg hcT
    apply Set.Subset.antisymm
    · rw [pull_eq_spanIn hVχv cT hR₀.1 hR3l hd30]
      exact spanIn_subset_spanIn_singleton le_rfl hcT
    · have h1 : pullback G.blowupData.pairData.chiNonnegPart₀ (powIdeal c G.tauMult) R3 = spanIn R3 {g ^ G.tauMult} := by
        rw [((ChartProperties.idealSheafAxioms k).pull_ops (I := c) (J := c) hVχv hR3l hdd).2.2 G.tauMult]
        exact IdealExtension.powIdeal_eq_spanIn_pow hg G.tauMult
      rw [← h1, pull_eq_spanIn hVχv _ hR₀.1 hR3l hd30, pull_eq_spanIn hVχv _ hR₀.1 hR3l hd30]
      unfold spanIn
      exact Submodule.span_mono (hsub R₀ hR₀.1)
  have hT := hpow G.blowupData.mergeCentre G.tauBracket G.isTwistedBracketPower_centre.2.1 φ (htr _ _ hφ) haT
  have hTp := hpow _ G.twistedTauBracket G.isTwistedBracketPower_twisted.2.1 _ (htr _ _ hpa') haTp

  obtain ⟨bg, hbg⟩ := G.isTauAndBIdeals.2.2.2.2.2.2.2.2.1 R₀ hR₀V
  obtain ⟨hb1, hb2⟩ := div_pow_mem_at_firstBlowup_point hX hF G hR₀ hR1 hd1 hφ he hbg
  have hc : ∀ (cT J : IdealSheaf k K) (g x : K), pullback G.blowupData.pairData.chiNonnegPart₀ cT R3 = spanIn R3 {g} → J R₀ = spanIn R₀ {x} →
      x / g ∈ R3 → g ≠ 0 → pullback G.blowupData.pairData.chiNonnegPart₀ (addIdeal cT J) R3 = spanIn R3 {g} := by
    intro cT J g x hcT hJ hx hg0
    rw [((ChartProperties.idealSheafAxioms k).pull_ops (I := cT) (J := J) hVχv hR3l hdd).2.1]
    show spanIn R3 (pullback G.blowupData.pairData.chiNonnegPart₀ cT R3 ∪ pullback G.blowupData.pairData.chiNonnegPart₀ J R3) = _
    rw [hcT, pull_eq_spanIn hVχv J hR₀.1 hR3l hd30, hJ, Seeing.spanIn_spanIn_of_le hd30.1]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_singleton le_rfl
      rintro y (hy | hy)
      · exact hy
      · rw [GluingBlowupData.mem_spanIn_singleton] at hy ⊢
        obtain ⟨r, hr, rfl⟩ := hy
        exact ⟨r * (x / g), R3.mul_mem hr hx, by field_simp⟩
    · unfold spanIn
      exact Submodule.span_mono (fun z hz => Or.inl (Submodule.subset_span hz))
  have hc₁ : pullback G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal R3 = spanIn R3 {φ ^ G.tauMult} :=
    hc _ _ _ bg hT hbg (hd3.1 hb1) (pow_ne_zero _ hφ0)
  have he0 : e ≠ 0 := coherentIdeal_generator_ne_zero hV01v hIhI hR1 he
  have hc₂ : pullback G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal R3 = spanIn R3 {(e * φ ^ G.twistExp) ^ G.tauMult} :=
    hc _ _ _ (bg ^ G.twistExp) hTp (IdealExtension.powIdeal_eq_spanIn_pow hbg G.twistExp) (hd3.1 hb2)
      (pow_ne_zero _ (mul_ne_zero he0 (pow_ne_zero _ hφ0)))
  exact ⟨hpa', hc₁, hc₂⟩

end point

end Foliation.Curves.GlobalStep
