import Foliation.Curves.GlobalStep.OverlapPrincipalGenerators

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section v01
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem exists_chart_generators_at_firstBlowup_point (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β)
    {L₀ : Type u} [Field L₀] [Algebra K L₀] [Algebra k L₀] [IsScalarTower k K L₀]
    (ch : KummerChart D X G.blowupData.pairData.normalizedBlowup₀ G.blowupData.pairData.chiNonnegPart₀ L₀) (hchm : ch.m = G.tauMult)
    {R₁ R' : Subalgebra k K} (hR₁A : R₁ ∈ spec ch.A) (hR' : R' ∈ G.blowupData.mergeBlowup) (hd : Dominates R' R₁)
    (hprinc : IsPrincipalAt (pullback G.blowupData.pairData.chiNonnegPart₀ G.blowupData.mergeCentre) R') :
    ∃ φ e : K, φ ≠ 0 ∧ e ≠ 0 ∧ pullback G.blowupData.pairData.chiNonnegPart₀ G.blowupData.mergeCentre R' = spanIn R' {φ} ∧ G.deltaDiffIdeal R' = spanIn R' {e} ∧
      (∀ f ∈ G.blowupData.mergeCentre R₁, e ^ G.tauMult * (ch.l * D f) ^ (G.tauMult * G.deltaDiffMult) / (ch.G ^ G.deltaDiffMult * φ ^ (G.tauMult * G.deltaDiffMult)) ∈ R') ∧
      (∀ f ∈ G.blowupData.twistedPowIdeal G.deltaDiffIdeal G.twistExp R₁,
        e ^ G.tauMult * (ch.l * D f) ^ (G.tauMult * G.deltaDiffMult) / (ch.G ^ G.deltaDiffMult * (e * φ ^ G.twistExp) ^ (G.tauMult * G.deltaDiffMult)) ∈ R') := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hR₀ : R₁ ∈ G.blowupData.pairData.chiNonnegPart₀ := ch.spec_subset hR₁A

  have hJ₀ := G.blowupData.pairData.isFrameSupportedIdeal_isStructure₀.1
  obtain ⟨hW₀v, hW₀m⟩ := isFrameBlowupModel_isVariety_modif hWv (⟨_, hJ₀, rfl⟩ : IsFrameBlowupModel W β G.blowupData.pairData.normalizedBlowup₀)
  have hW₀M : IsPrincipalizingBlowupModel D X G.blowupData.pairData.normalizedBlowup₀ := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ₀).1.1
  have hVχo : IsOpenSubspace G.blowupData.pairData.chiNonnegPart₀ G.blowupData.pairData.normalizedBlowup₀ := GluingDivisorData.isOpenIn_chiNonnegPart₀ hX hF G.blowupData.pairData
  have hVχpg : IsPreGood D X G.blowupData.pairData.normalizedBlowup₀ G.blowupData.pairData.chiNonnegPart₀ :=
    GluingBlowupData.isPreGood_of_subset G.blowupData.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1 hVχo (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.blowupData.pairData)
  have hVχv : IsNormalVariety G.blowupData.pairData.chiNonnegPart₀ := (ChartProperties.normalVarietyProperties k).openVar K _ _ hW₀v hVχo ⟨R₁, hR₀⟩
  have hVχW : LiesOver G.blowupData.pairData.chiNonnegPart₀ W := fun R hR => hW₀m.1 R (hVχo.1 hR)

  obtain ⟨hB01, hO01, hpg01, -⟩ := G.blowupData.mergeBlowupPreGoodInModel
  obtain ⟨J01, hJ01, hW01eq⟩ := id hB01
  have hW01M : IsPrincipalizingBlowupModel D X G.blowupData.mergeModel := hW01eq ▸ (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ01).1.1
  obtain ⟨hW01v, hW01m⟩ := isFrameBlowupModel_isVariety_modif hWv hB01
  obtain ⟨haI, hacos, hanbl, -⟩ := G.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart
  have hV01eq : G.blowupData.mergeBlowup = normalizedBlowup G.blowupData.pairData.chiNonnegPart₀ G.blowupData.mergeCentre := hanbl.symm
  have hnv := (ChartProperties.normalizedBlowupChartDescription k).var hVχv haI
  have hV01v : IsNormalVariety G.blowupData.mergeBlowup := by rw [hV01eq]; exact hnv.1
  have hOv : LiesOver G.blowupData.mergeBlowup G.blowupData.pairData.chiNonnegPart₀ := by rw [hV01eq]; exact hnv.2.1.1
  have hV01W : LiesOver G.blowupData.mergeBlowup W := over_trans hOv hVχW
  have hV01pg : IsPreGood D X G.blowupData.mergeModel G.blowupData.mergeBlowup := hpg01

  have hZpull : ∀ J : IdealSheaf k K, IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ J → IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ J (pullback W β) →
      IsCoherentIdeal G.blowupData.mergeBlowup (pullback G.blowupData.pairData.chiNonnegPart₀ J) ∧ IsCosupportedInNonGoodLocus D X G.blowupData.mergeBlowup (pullback G.blowupData.pairData.chiNonnegPart₀ J) := by
    intro J hJ hJc
    have hP := (ChartProperties.idealSheafAxioms k).pull_idl hVχv (isOpenIn_self hV01v) hOv hJ
    have hpp : ∀ S ∈ G.blowupData.mergeBlowup, pullback G.blowupData.pairData.chiNonnegPart₀ (pullback W β) S = pullback W β S := fun S hS =>
      (ChartProperties.idealSheafAxioms k).pull_pull hWv hVχv hVχW (Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hS) (hOv S hS)
    have hcos : IsCosupportedIn G.blowupData.mergeBlowup (pullback G.blowupData.pairData.chiNonnegPart₀ J) (pullback W β) := by
      intro S hS
      rw [← hpp S hS]
      exact hP.2.1 _ hJc S hS
    exact ⟨hP.1, isCosupportedInNonGoodLocus_of_isCosupportedIn_pull hX hF hV01v hV01W hP.1 hcos⟩

  obtain ⟨hN, hIhI, hIhc, hD3pt⟩ := G.isDeltaDiffIdeal
  have hIhZ : IsCosupportedInNonGoodLocus D X G.blowupData.mergeBlowup G.deltaDiffIdeal := isCosupportedInNonGoodLocus_of_isCosupportedIn_pull hX hF hV01v hV01W hIhI hIhc
  obtain ⟨e₀, he₀, -⟩ := hD3pt R' hR'
  have he₀0 : e₀ ≠ 0 := coherentIdeal_generator_ne_zero hV01v hIhI hR' he₀
  obtain ⟨hpcI, hcZ⟩ := hZpull G.blowupData.mergeCentre haI hacos
  obtain ⟨φ₀, hφ₀⟩ := hprinc
  have hφ₀0 : φ₀ ≠ 0 := coherentIdeal_generator_ne_zero hV01v hpcI hR' hφ₀
  obtain ⟨Ae, hAe, hR'Ae, hAeV, e, heA, he0, hIhe⟩ := GluingDivisorData.exists_chart_generator_of_eq_spanIn hV01v hIhI hR' he₀0 he₀
  obtain ⟨Aφ, hAφ, hR'Aφ, hAφV, φ, hφA, hφ0, hcφ⟩ := GluingDivisorData.exists_chart_generator_of_eq_spanIn hV01v hpcI hR' hφ₀0 hφ₀

  have hU₁ := ((ChartProperties.normalVarietyProperties k).above hV01v ch.isChart.1).1
  have hsAe : IsOpenSubspace (spec Ae) G.blowupData.mergeBlowup := ⟨hAeV, fun R hR => ⟨Ae, hAe, hR, subset_rfl⟩⟩
  have hsAφ : IsOpenSubspace (spec Aφ) G.blowupData.mergeBlowup := ⟨hAφV, fun R hR => ⟨Aφ, hAφ, hR, subset_rfl⟩⟩
  have hUo : IsOpenSubspace (spec Ae ∩ spec Aφ ∩ {R ∈ G.blowupData.mergeBlowup | ch.A ≤ R}) G.blowupData.mergeBlowup :=
    (ChartProperties.normalVarietyProperties k).inter ((ChartProperties.normalVarietyProperties k).inter hsAe hsAφ) hU₁
  have hR'U : R' ∈ spec Ae ∩ spec Aφ ∩ {R ∈ G.blowupData.mergeBlowup | ch.A ≤ R} :=
    ⟨⟨hR'Ae, hR'Aφ⟩, hR', (GluingDivisorData.le_of_mem_spec hR₁A).trans hd.1⟩
  obtain ⟨s, hsA, hsu, hsU⟩ := (ChartProperties.normalVarietyProperties k).basis hUo hR'U hAe hR'Ae
  obtain ⟨hA01, hspecA01⟩ := hb.away_chart hAe hsA hsu.2.1
  have hR'A01 : R' ∈ spec (away Ae s) := by rw [hspecA01]; exact ⟨hR'Ae, hsu⟩
  have hA01V : spec (away Ae s) ⊆ G.blowupData.mergeBlowup := fun R hR => (hsU hR).2.1
  have hIhA01 : ∀ R ∈ spec (away Ae s), G.deltaDiffIdeal R = spanIn R {e} := fun R hR => hIhe R (hsU hR).1.1
  have hcA01 : ∀ R ∈ spec (away Ae s), pullback G.blowupData.pairData.chiNonnegPart₀ G.blowupData.mergeCentre R = spanIn R {φ} := fun R hR => hcφ R (hsU hR).1.2
  have hleA01 : ∀ R ∈ spec (away Ae s), ch.A ≤ R := fun R hR => (hsU hR).2.2
  have heA01 : e ∈ away Ae s := GluingDivisorData.le_away Ae s heA
  have hφA01 : φ ∈ away Ae s :=
    hb.mem_local.2 fun R hR => GluingDivisorData.le_of_mem_spec (hsU hR).1.2 hφA

  have hbelow : ∀ R ∈ spec (away Ae s), ∃ R₁ ∈ spec ch.A, Dominates R R₁ := fun R hR => by
    obtain ⟨R₁, ⟨hR₁A, hdR₁⟩, -⟩ := hb.centre (GluingDivisorData.isLocalSubalgebra_of_mem_spec hR) (hleA01 R hR)
    exact ⟨R₁, hR₁A, hdR₁⟩

  obtain ⟨L, _, _, _, _, g, t, ε, δ, hg, ht, hε, hgen3, hδ⟩ :=
    exists_kummerExtension_derivation_extending D ch.l ch.G (1 : K) e (GluingDivisorData.m_pos G) hN
  have : CharZero L := charZero_of_algebra k L
  have hm := GluingDivisorData.m_pos G
  have hm₀ : 0 < G.blowupData.cartierMult := G.blowupData.isDeltaCartierMultiple.1
  have hG0 : ch.G ≠ 0 := kummerChart_localEquation_ne_zero ch
  have hε0 : ε ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hε
    exact he0 ((map_eq_zero_iff _ (algebraMap K L).injective).1 hε.symm)
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hg
    exact hG0 ((map_eq_zero_iff _ (algebraMap K L).injective).1 hg.symm)

  have hgenl : ∀ R ∈ spec (away Ae s), ∀ R₀' ∈ X, Dominates R R₀' → IsLocalGeneratorAt k D R₀' ch.l := by
    intro R hR R₀' hR₀' hdR
    obtain ⟨R₁, hR₁A, hdR₁⟩ := hbelow R hR
    obtain ⟨R₂, hR₂X, hd12⟩ := over_of_isPrincipalizingBlowupModel hW₀M R₁ (hVχo.1 (ch.spec_subset hR₁A))
    have := ch.isGeneratorAt R₁ hR₁A R₂ hR₂X hd12
    have he : R₀' = R₂ := (ChartProperties.normalVarietyProperties k).dom_eq hX.1 hR₀' hR₂X (GluingDivisorData.isLocalSubalgebra_of_mem_spec hR) hdR (Seeing.dominates_trans hdR₁ hd12)
    rw [he]; exact this
  have heqn : ∀ R ∈ spec (away Ae s),
      IsDeltaLocalEquation D X G.blowupData.mergeModel (G.tauMult * G.deltaDiffMult * G.blowupData.cartierMult) R ((ch.G ^ G.deltaDiffMult / e ^ G.tauMult) ^ G.blowupData.cartierMult) := by
    intro R hR
    have hRV := hA01V hR
    obtain ⟨R₁, hR₁A, hdR₁⟩ := hbelow R hR
    have hR₁χ := ch.spec_subset hR₁A
    have hG1 : IsDeltaLocalEquation D X G.blowupData.pairData.normalizedBlowup₀ G.tauMult R₁ ch.G := hchm ▸ ch.isDeltaLocalEquation R₁ hR₁A
    obtain ⟨g₀, hg₀⟩ := G.blowupData.isDeltaCartierMultiple.2.1 R₁ (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR₁χ)
    obtain ⟨kk, hkk⟩ := G.isTauAndBIdeals.2.1
    have hg₀k : IsDeltaLocalEquation D X G.blowupData.pairData.normalizedBlowup₀ G.tauMult R₁ (g₀ ^ kk) := by
      have := isDeltaLocalEquation_pow (n := kk) hg₀
      rwa [mul_comm, ← hkk] at this
    obtain ⟨hu1, hu2⟩ := isDeltaLocalEquation_ratio_isUnit hX hW₀M hm (hVχo.1 hR₁χ) hG1 hg₀k
    obtain ⟨g₀₁, hg₀₁⟩ := exists_deltaLocalEquation_on_overlap G.blowupData hRV
    obtain ⟨eR, heR, hunit⟩ := hD3pt R hRV
    have hU3 := hunit R₁ (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR₁χ) hdR₁ g₀ g₀₁ hg₀ hg₀₁
    have heR0 : eR ≠ 0 := coherentIdeal_generator_ne_zero hV01v hIhI hRV heR
    have hee : IsUnitIn R (e / eR) := GluingBlowupData.isUnitIn_div_of_spanIn_eq heR0 ((hIhA01 R hR).symm.trans heR)
    have hu12 : IsUnitIn R (ch.G / g₀ ^ kk) := by
      refine ⟨hdR₁.1 hu1, div_ne_zero hG0 (pow_ne_zero _ hg₀.1), ?_⟩
      rw [inv_div]; exact hdR₁.1 hu2
    have hUu : IsUnitIn R ((ch.G / g₀ ^ kk) ^ (G.deltaDiffMult * G.blowupData.cartierMult) /
        ((e / eR) ^ ((G.blowupData.cartierMult * kk) * G.blowupData.cartierMult) * (eR ^ G.blowupData.cartierMult * g₀₁ ^ G.deltaDiffMult / g₀ ^ G.deltaDiffMult) ^ (G.blowupData.cartierMult * kk))) := by
      rw [div_eq_mul_inv]
      exact GluingBlowupData.isUnitIn_mul (GluingBlowupData.isUnitIn_pow hu12 _) (GluingBlowupData.isUnitIn_inv (GluingBlowupData.isUnitIn_mul (GluingBlowupData.isUnitIn_pow hee _) (GluingBlowupData.isUnitIn_pow hU3 _)))
    have hexpr := pow_div_pow_mul_eq_of_ne_zero ch.G e eR g₀ g₀₁ G.deltaDiffMult G.blowupData.cartierMult kk hg₀.1 he0 heR0 hg₀₁.1
    rw [hkk, hexpr]
    have h1 := isDeltaLocalEquation_pow (n := (G.blowupData.cartierMult * kk) * G.deltaDiffMult) hg₀₁
    exact isDeltaLocalEquation_unit_mul h1 hUu.2.1 hUu.1 hUu.2.2
  have hTsupp : ∀ E, IsPrimeDivisorPoint G.blowupData.mergeModel E → E ∈ spec (away Ae s) → E ∉ preimageNonGoodLocus D X G.blowupData.mergeModel →
      ∀ i, (![(1 : K) ^ (G.deltaDiffMult * G.blowupData.cartierMult), e ^ (G.tauMult * G.blowupData.cartierMult)] : Fin 2 → K) i ∈ E ∧
        ((![(1 : K) ^ (G.deltaDiffMult * G.blowupData.cartierMult), e ^ (G.tauMult * G.blowupData.cartierMult)] : Fin 2 → K) i)⁻¹ ∈ E := by
    intro E hE hEA hnZ i
    have hEV := hA01V hEA
    obtain ⟨he1, he2⟩ := generator_isUnit_of_not_mem_preimageNonGoodLocus hX hW01M hV01pg hIhZ hEV hnZ (hIhA01 E hEA)
    fin_cases i
    · show (1 : K) ^ (G.deltaDiffMult * G.blowupData.cartierMult) ∈ E ∧ ((1 : K) ^ (G.deltaDiffMult * G.blowupData.cartierMult))⁻¹ ∈ E
      simp only [one_pow, inv_one]; exact ⟨E.one_mem, E.one_mem⟩
    · show e ^ (G.tauMult * G.blowupData.cartierMult) ∈ E ∧ (e ^ (G.tauMult * G.blowupData.cartierMult))⁻¹ ∈ E
      exact ⟨E.pow_mem he1 _, by rw [← inv_pow]; exact E.pow_mem he2 _⟩
  have hTne : ∀ i, (![(1 : K) ^ (G.deltaDiffMult * G.blowupData.cartierMult), e ^ (G.tauMult * G.blowupData.cartierMult)] : Fin 2 → K) i ≠ 0 := by
    intro i; fin_cases i
    · exact (pow_ne_zero _ one_ne_zero : (1 : K) ^ (G.deltaDiffMult * G.blowupData.cartierMult) ≠ 0)
    · exact (pow_ne_zero _ he0 : e ^ (G.tauMult * G.blowupData.cartierMult) ≠ 0)
  have hgpow : (g / ε) ^ (G.tauMult * G.deltaDiffMult * G.blowupData.cartierMult) = algebraMap K L ((ch.G ^ G.deltaDiffMult / e ^ G.tauMult) ^ G.blowupData.cartierMult) := by
    have e1 : (g / ε) ^ (G.tauMult * G.deltaDiffMult) = (g ^ G.tauMult) ^ G.deltaDiffMult / (ε ^ G.deltaDiffMult) ^ G.tauMult := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm G.deltaDiffMult G.tauMult]
    rw [pow_mul, e1, hg, hε, ← map_pow, ← map_pow, ← map_div₀, ← map_pow]
  have htpow : ∀ i, (![t, ε] : Fin 2 → L) i ^ (G.tauMult * G.deltaDiffMult * G.blowupData.cartierMult) =
      algebraMap K L ((![(1 : K) ^ (G.deltaDiffMult * G.blowupData.cartierMult), e ^ (G.tauMult * G.blowupData.cartierMult)] : Fin 2 → K) i) := by
    intro i; fin_cases i
    · show t ^ (G.tauMult * G.deltaDiffMult * G.blowupData.cartierMult) = algebraMap K L ((1 : K) ^ (G.deltaDiffMult * G.blowupData.cartierMult))
      rw [mul_assoc, pow_mul, ht, map_pow]
    · show ε ^ (G.tauMult * G.deltaDiffMult * G.blowupData.cartierMult) = algebraMap K L (e ^ (G.tauMult * G.blowupData.cartierMult))
      rw [mul_comm G.tauMult G.deltaDiffMult, mul_assoc, pow_mul, hε, map_pow]
  have hgen' : IntermediateField.adjoin K (insert (g / ε) (Set.range (![t, ε] : Fin 2 → L))) = ⊤ := by
    rw [eq_top_iff, ← hgen3, IntermediateField.adjoin_le_iff]
    have ht' : t ∈ IntermediateField.adjoin K (insert (g / ε) (Set.range (![t, ε] : Fin 2 → L))) :=
      IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
    have hε' : ε ∈ IntermediateField.adjoin K (insert (g / ε) (Set.range (![t, ε] : Fin 2 → L))) :=
      IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
    have hgε : g / ε ∈ IntermediateField.adjoin K (insert (g / ε) (Set.range (![t, ε] : Fin 2 → L))) :=
      IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx | hx <;> subst hx
    · have h := mul_mem hgε hε'
      rwa [div_mul_cancel₀ _ hε0] at h
    · exact ht'
    · exact hε'
  have hδ' : ∀ a : K, (ε • δ) (algebraMap K L a) = (g / ε)⁻¹ * algebraMap K L (ch.l * D a) := by
    intro a
    rw [Derivation.smul_apply, hδ, smul_eq_mul, inv_div]
    field_simp
  let ch' : KummerChart D X G.blowupData.mergeModel G.blowupData.mergeBlowup L :=
    { A := away Ae s, isChart := hA01, spec_subset := hA01V, l := ch.l, isGeneratorAt := hgenl, m := G.tauMult * G.deltaDiffMult * G.blowupData.cartierMult,
      m_pos := by positivity, G := (ch.G ^ G.deltaDiffMult / e ^ G.tauMult) ^ G.blowupData.cartierMult, isDeltaLocalEquation := heqn, r := 2,
      T := ![(1 : K) ^ (G.deltaDiffMult * G.blowupData.cartierMult), e ^ (G.tauMult * G.blowupData.cartierMult)], T_ne_zero := hTne, T_isUnit_off_nonGoodLocus := hTsupp,
      g := g / ε, t := ![t, ε], g_pow := hgpow, t_pow := htpow, adjoin_eq_top := hgen', δ := ε • δ, δ_eq := hδ',
      A' := integralClosureInExtension (away Ae s) L, A'_eq := coe_integralClosureInExtension (away Ae s) L }

  have hδA : ∀ x ∈ ch'.A', ch'.δ x ∈ ch'.A' := kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation rootScaledDerivationPreservesKummerNormalisation hX hW01M hV01pg ch'
  have hde : ch'.δ (algebraMap K L e) / algebraMap K L e ∈ ch'.A' :=
    kummerChart_logDeriv_mem rootScaledDerivationPreservesKummerNormalisation hX hW01M hV01pg ch' hIhZ he0 heA01 hIhA01
  have hdφ : ch'.δ (algebraMap K L φ) / algebraMap K L φ ∈ ch'.A' :=
    kummerChart_logDeriv_mem rootScaledDerivationPreservesKummerNormalisation hX hW01M hV01pg ch' hcZ hφ0 hφA01 hcA01
  have hchδ : ∀ x, ch'.δ x = ε * δ x := fun x => by
    show (ε • δ) x = ε * δ x
    rw [Derivation.smul_apply, smul_eq_mul]

  have hloc : IsLocalizationOf (away Ae s) R' := (hb.spec_iff.1 hR'A01).2
  have hnorm : ∀ x : K, IsIntegral (away Ae s) x → x ∈ away Ae s := hA01.2.2
  have hint : ∀ z : L, IsIntegral (away Ae s) z → IsIntegral (away Ae s) (ch'.δ z) := fun z hz => hδA z hz
  have hB : ∀ x ∈ localizedIntegralClosure (away Ae s) R' L, ch'.δ x ∈ localizedIntegralClosure (away Ae s) R' L := fun x hx =>
    derivation_mem_localizedIntegralClosure ch'.δ hint hx

  have key : ∀ φ' : K, φ' ≠ 0 → ch'.δ (algebraMap K L φ') / algebraMap K L φ' ∈ localizedIntegralClosure (away Ae s) R' L →
      ∀ f ∈ spanIn R' {φ'}, e ^ G.tauMult * (ch.l * D f) ^ (G.tauMult * G.deltaDiffMult) / (ch.G ^ G.deltaDiffMult * φ' ^ (G.tauMult * G.deltaDiffMult)) ∈ R' := by
    intro φ' hφ'0 hdφ' f hf
    rw [GluingBlowupData.mem_spanIn_singleton] at hf
    obtain ⟨r, hr, rfl⟩ := hf
    have hφ'L : algebraMap K L φ' ≠ 0 := (map_ne_zero _).2 hφ'0
    have hrO : algebraMap K L r ∈ localizedIntegralClosure (away Ae s) R' L := algebraMap_mem_localizedIntegralClosure_of_mem hloc hr
    have hq : ch'.δ (algebraMap K L (r * φ')) / algebraMap K L φ' ∈ localizedIntegralClosure (away Ae s) R' L := by
      have e1 : ch'.δ (algebraMap K L (r * φ')) / algebraMap K L φ' =
          ch'.δ (algebraMap K L r) + algebraMap K L r * (ch'.δ (algebraMap K L φ') / algebraMap K L φ') := by
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
      rw [e1]
      exact (localizedIntegralClosure (away Ae s) R' L).add_mem (hB _ hrO) ((localizedIntegralClosure (away Ae s) R' L).mul_mem hrO hdφ')
    have hpow := (localizedIntegralClosure (away Ae s) R' L).pow_mem hq (G.tauMult * G.deltaDiffMult)
    apply mem_of_algebraMap_mem_localizedIntegralClosure (L := L) hnorm hloc.1
    convert hpow using 1
    rw [hchδ, hδ]
    have hGL : algebraMap K L ch.G = g ^ G.tauMult := by rw [hg]
    have hεN : algebraMap K L e = ε ^ G.deltaDiffMult := hε.symm
    simp only [map_div₀, map_mul, map_pow, hGL, hεN]
    have h1 : g ^ (G.deltaDiffMult * G.tauMult) * g⁻¹ ^ (G.deltaDiffMult * G.tauMult) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hg0, one_pow]
    have h2 : algebraMap K L φ' ^ (G.deltaDiffMult * G.tauMult) * (algebraMap K L φ')⁻¹ ^ (G.deltaDiffMult * G.tauMult) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hφ'L, one_pow]
    field_simp
    linear_combination (-(ε ^ (G.deltaDiffMult * G.tauMult) * (algebraMap K L) ch.l ^ (G.deltaDiffMult * G.tauMult) *
      (algebraMap K L) (D (r * φ')) ^ (G.deltaDiffMult * G.tauMult)) *
        (algebraMap K L φ' ^ (G.deltaDiffMult * G.tauMult) * (algebraMap K L φ')⁻¹ ^ (G.deltaDiffMult * G.tauMult))) * h1 +
      (-(ε ^ (G.deltaDiffMult * G.tauMult) * (algebraMap K L) ch.l ^ (G.deltaDiffMult * G.tauMult) * (algebraMap K L) (D (r * φ')) ^ (G.deltaDiffMult * G.tauMult))) * h2

  obtain ⟨hM0, haPI, haPpull, -, haPcos⟩ := G.twistedPowIdeal_spec
  have hpa' : pullback G.blowupData.pairData.chiNonnegPart₀ (G.blowupData.twistedPowIdeal G.deltaDiffIdeal G.twistExp) R' = spanIn R' {e * φ ^ G.twistExp} := by
    rw [haPpull R' hR']
    exact mulIdeal_eq_spanIn_mul_of_principal (hIhA01 R' hR'A01) (IdealExtension.powIdeal_eq_spanIn_pow (hcA01 R' hR'A01) G.twistExp)
  have hRl : IsLocalSubalgebra R' := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR'
  refine ⟨φ, e, hφ0, he0, hcA01 R' hR'A01, hIhA01 R' hR'A01, ?_, ?_⟩
  · intro f hf
    refine key φ hφ0 (mem_localizedIntegralClosure_of_isIntegral hdφ) f ?_
    rw [← hcA01 R' hR'A01]
    exact Submodule.subset_span ⟨R₁, hR₀, hd, hf⟩
  · intro f hf
    have hφM0 : e * φ ^ G.twistExp ≠ 0 := mul_ne_zero he0 (pow_ne_zero _ hφ0)
    refine key (e * φ ^ G.twistExp) hφM0 ?_ f ?_
    · apply mem_localizedIntegralClosure_of_isIntegral
      have hφL : algebraMap K L φ ≠ 0 := (map_ne_zero _).2 hφ0
      have heL : algebraMap K L e ≠ 0 := (map_ne_zero _).2 he0
      have e1 : ch'.δ (algebraMap K L (e * φ ^ G.twistExp)) / algebraMap K L (e * φ ^ G.twistExp) =
          ch'.δ (algebraMap K L e) / algebraMap K L e +
            algebraMap k L (G.twistExp : k) * (ch'.δ (algebraMap K L φ) / algebraMap K L φ) := by
        rw [map_mul, map_pow, Derivation.leibniz, Derivation.leibniz_pow, map_natCast]
        simp only [smul_eq_mul, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos G.twistExp with h0 | hpos
        · rw [h0]; simp
        · have hp : (algebraMap K L φ) ^ G.twistExp = (algebraMap K L φ) ^ (G.twistExp - 1) * algebraMap K L φ := by
            rw [← pow_succ, Nat.sub_add_cancel hpos]
          rw [hp]; field_simp; ring
      rw [e1]
      exact ch'.A'.add_mem hde (ch'.A'.mul_mem (ch'.A'.algebraMap_mem _) hdφ)
    · rw [← hpa']
      exact Submodule.subset_span ⟨R₁, hR₀, hd, hf⟩

end v01

end Foliation.Curves.GlobalStep
