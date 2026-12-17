import Foliation.Curves.GlobalStep.KummerExtensionIntegralClosure
import Foliation.Curves.GlobalStep.TwistedDerivPowerGluedIdeal
import Foliation.Curves.GlobalStep.KummerRootDerivation
import Foliation.Curves.GlobalStep.DerivPowerChartIndependence
import Foliation.Curves.GlobalStep.DerivPowerGluedIdeal
import Foliation.Curves.GlobalStep.SpreadingOfDeltaEquation
import Foliation.Curves.GlobalStep.SecondBlowupCentreIdeal
import Foliation.Curves.GlobalStep.TauIdealsDefinition
import Foliation.Curves.GlobalStep.ColonOfJoinIdeal
import Foliation.Curves.GlobalStep.BlowupSeesMinimum
import Foliation.Curves.GlobalStep.BoundaryValuationSpaceCompact
import Foliation.Curves.GlobalStep.KummerCoverDerivation
import Foliation.Curves.GlobalStep.NormalisedValuationLemmas

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section basic
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isDeltaLocalEquation_pow {D : Derivation k K K} {X W : Model k K} {m n : ℕ} {R : Subalgebra k K} {g : K}
    (h : IsDeltaLocalEquation D X W m R g) : IsDeltaLocalEquation D X W (n * m) R (g ^ n) := by
  refine ⟨pow_ne_zero _ h.1, fun E hE hRE ν hν OX hOX hd => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 E hE hRE ν hν OX hOX hd
  rw [AddValuation.map_pow]
  refine ⟨fun hl => by rw [h1 hl, nsmul_zero], fun hl l hgen => ?_⟩
  obtain ⟨hle, f, hf, heq⟩ := h2 hl l hgen
  refine ⟨fun f' hf' => ?_, f, hf, ?_⟩
  · have := nsmul_le_nsmul_right (hle f' hf') n
    rw [smul_add, ← mul_smul, ← mul_smul] at this
    exact this
  · rw [mul_smul, mul_smul, heq, smul_add]

theorem coherentIdeal_generator_ne_zero [Desingularization.PerfectBaseField k] {V : Model k K} (hV : IsNormalVariety V) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J)
    {R : Subalgebra k K} (hR : R ∈ V) {e : K} (he : J R = spanIn R {e}) : e ≠ 0 := by
  rintro rfl
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hJT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV) hJ hR
  have : f ∈ J R := by rw [hJT]; exact Submodule.subset_span hfT
  rw [he] at this
  unfold spanIn at this
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at this
  obtain ⟨a, ha⟩ := this
  rw [smul_zero] at ha
  exact hf0 ha.symm

theorem pull_subset_of_dominates [Desingularization.PerfectBaseField k] (W : Model k K) (J : IdealSheaf k K) {R R' : Subalgebra k K} (hd : Dominates R' R) :
    pullback W J R ⊆ pullback W J R' := by
  intro x hx
  have h1 : pullback W J R ⊆ spanIn R' {f | ∃ R₀ ∈ W, Dominates R R₀ ∧ f ∈ J R₀} := FrameOfVariety.spanIn_mono hd.1
  refine Submodule.span_mono ?_ (h1 hx)
  rintro f ⟨R₀, hR₀, hd₀, hf⟩
  exact ⟨R₀, hR₀, Seeing.dominates_trans hd hd₀, hf⟩

theorem pow_div_pow_mul_eq_of_ne_zero {F : Type*} [Field F] (Gc e eR g₀ g₀₁ : F) (N m₀ kk : ℕ) (hg0 : g₀ ≠ 0) (he : e ≠ 0)
    (heR : eR ≠ 0) (hg01 : g₀₁ ≠ 0) :
    (Gc ^ N / e ^ (m₀ * kk)) ^ m₀ = ((Gc / g₀ ^ kk) ^ (N * m₀) /
      ((e / eR) ^ ((m₀ * kk) * m₀) * (eR ^ m₀ * g₀₁ ^ N / g₀ ^ N) ^ (m₀ * kk))) * g₀₁ ^ ((m₀ * kk) * N) := by
  have e1 : (Gc / g₀ ^ kk) ^ (N * m₀) = Gc ^ (N * m₀) / (g₀ ^ (kk * N * m₀)) := by
    rw [div_pow, ← pow_mul, mul_assoc]
  have e2 : (e / eR) ^ ((m₀ * kk) * m₀) = e ^ ((m₀ * kk) * m₀) / eR ^ ((m₀ * kk) * m₀) := div_pow _ _ _
  have e3 : (eR ^ m₀ * g₀₁ ^ N / g₀ ^ N) ^ (m₀ * kk) =
      eR ^ (m₀ * (m₀ * kk)) * g₀₁ ^ (N * (m₀ * kk)) / g₀ ^ (N * (m₀ * kk)) := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have e4 : (Gc ^ N / e ^ (m₀ * kk)) ^ m₀ = Gc ^ (N * m₀) / e ^ ((m₀ * kk) * m₀) := by
    rw [div_pow, ← pow_mul, ← pow_mul]
  rw [e1, e2, e3, e4]
  have h5 : kk * N * m₀ = N * (m₀ * kk) := by ring
  have h6 : m₀ * (m₀ * kk) = (m₀ * kk) * m₀ := by ring
  have h7 : (m₀ * kk) * N = N * (m₀ * kk) := by ring
  rw [h5, h6, h7]
  have : g₀₁ ^ (N * (m₀ * kk)) ≠ 0 := pow_ne_zero _ hg01
  have : g₀ ^ (N * (m₀ * kk)) ≠ 0 := pow_ne_zero _ hg0
  have : eR ^ ((m₀ * kk) * m₀) ≠ 0 := pow_ne_zero _ heR
  have : e ^ ((m₀ * kk) * m₀) ≠ 0 := pow_ne_zero _ he
  field_simp

end basic

section eq01
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem exists_deltaLocalEquation_on_overlap {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (G : GluingBlowupData D X W β) {R : Subalgebra k K}
    (hR : R ∈ G.mergeBlowup) : ∃ g : K, IsDeltaLocalEquation D X G.mergeModel G.cartierMult R g := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨RP, hRP, -, -, -, -, -, -, hdRP⟩ := id hR
  obtain ⟨hRPW, R₀, hR₀χ, hdP0⟩ := id hRP
  obtain ⟨g₀, hg₀⟩ := G.isDeltaCartierMultiple.2.1 R₀ hR₀χ.1
  have hrel := G.mergeBlowupPreGoodInModel.2.2.2 R hR R₀ hR₀χ.1 (Seeing.dominates_trans hdRP hdP0) g₀ hg₀
  by_cases hB : LiesOverB W β R
  · have hBP : LiesOverB W β RP := fun h1 => hB (pull_subset_of_dominates W β hdRP h1)
    have hP1 : RP ∈ G.pairData.preimageChiNonnegPart₁ := (G.preimageOpenAndAgreeOverB.2.2 RP hRPW hBP).1 hRP
    obtain ⟨-, R₁, hR₁χ, hdP1⟩ := hP1
    obtain ⟨g₁, hg₁⟩ := G.isDeltaCartierMultiple.2.2 R₁ hR₁χ.1
    obtain ⟨hor, h10, h01⟩ := hrel.2 R₁ hR₁χ.1 (Seeing.dominates_trans hdRP hdP1) g₁ hg₁
    rcases hor with h | h
    · exact ⟨g₀, h10 h⟩
    · exact ⟨g₁, h01 h⟩
  · exact ⟨g₀, hrel.1 hB⟩

end eq01

section core
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

omit [CharZero k] in
theorem over_of_isPrincipalizingBlowupModel {W : Model k K} (hW : IsPrincipalizingBlowupModel D X W) : LiesOver W X := by
  obtain ⟨J, -, -, rfl, -⟩ := hW
  exact over_nbl_self X J

theorem exists_generator_pull_twistedBracket_le_pow (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β) {c cT : IdealSheaf k K}
    (hc : IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ c) (hcc : IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ c (pullback W β))
    (hcT : IsTwistedBracketPower D X G.blowupData.pairData.normalizedBlowup₀ G.blowupData.pairData.chiNonnegPart₀ G.tauMult c G.Iτ cT)
    {R₀ R' : Subalgebra k K} (hR₀ : R₀ ∈ G.blowupData.pairData.chiNonnegPart₀) (hR' : R' ∈ G.blowupData.mergeBlowup) (hd : Dominates R' R₀)
    (hprinc : IsPrincipalAt (pullback G.blowupData.pairData.chiNonnegPart₀ c) R')
    (heff : ∀ T e : K, G.Iτ R₀ = spanIn R₀ {T} → G.deltaDiffIdeal R' = spanIn R' {e} → T ^ G.deltaDiffMult / e ^ G.tauMult ∈ R') :
    ∃ φ : K, φ ≠ 0 ∧ pullback G.blowupData.pairData.chiNonnegPart₀ c R' = spanIn R' {φ} ∧ cT R₀ ⊆ spanIn R' {φ ^ G.tauMult} := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1

  have hJ₀ := G.blowupData.pairData.isFrameSupportedIdeal_isStructure₀.1
  obtain ⟨hW₀v, hW₀m⟩ := isFrameBlowupModel_isVariety_modif hWv (⟨_, hJ₀, rfl⟩ : IsFrameBlowupModel W β G.blowupData.pairData.normalizedBlowup₀)
  have hW₀M : IsPrincipalizingBlowupModel D X G.blowupData.pairData.normalizedBlowup₀ := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ₀).1.1
  have hVχo : IsOpenSubspace G.blowupData.pairData.chiNonnegPart₀ G.blowupData.pairData.normalizedBlowup₀ := GluingDivisorData.isOpenIn_chiNonnegPart₀ hX hF G.blowupData.pairData
  have hVχpg : IsPreGood D X G.blowupData.pairData.normalizedBlowup₀ G.blowupData.pairData.chiNonnegPart₀ :=
    GluingBlowupData.isPreGood_of_subset G.blowupData.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1 hVχo (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.blowupData.pairData)
  have hVχv : IsNormalVariety G.blowupData.pairData.chiNonnegPart₀ := (ChartProperties.normalVarietyProperties k).openVar K _ _ hW₀v hVχo ⟨R₀, hR₀⟩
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

  have hGeq : ∀ R ∈ G.blowupData.pairData.chiNonnegPart₀, ∃ g : K, IsDeltaLocalEquation D X G.blowupData.pairData.normalizedBlowup₀ G.tauMult R g :=
    fun R hR => G.isTauAndBIdeals.2.2.1 R (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR)
  have hIτχ : IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ G.Iτ := GluingDivisorData.isCoherentIdeal_of_subset (GluingDivisorData.isCoherentIdeal_Iτ G) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _)
  have hIτcχ : IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ G.Iτ (pullback W β) := GluingDivisorData.isCosupportedIn_of_subset (GluingDivisorData.isCosupportedIn_Iτ G) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _)
  have hIτZ : IsCosupportedInNonGoodLocus D X G.blowupData.pairData.chiNonnegPart₀ G.Iτ := isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull hX hF hW₀v hW₀m.1 hVχo hIτχ hIτcχ
  obtain ⟨L₁, _, _, _, _, ch, i₀, hchm, hR₀A, hIτA⟩ := exists_kummerChart_generating_of_mem kummerChartExists chartsWithGeneratorCover hX hW₀M hVχpg
    (GluingDivisorData.m_pos G) hGeq hIτZ (fun R hR => GluingDivisorData.principal_Iτ G R (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR)) hR₀
  obtain ⟨r', f, hgen, -⟩ := exists_finite_isGeneratedOn_ne_zero hc ch.isChart ch.spec_subset
  have hcTR₀ := (hcT.2.2 L₁ ch hchm i₀ hIτA r' f hgen).1 R₀ hR₀A
  rw [kummerChart_twistedDerivativePowSet_eq_scaledIteratePowerSet] at hcTR₀
  have hTA : ch.T i₀ ∈ ch.A := kummerChart_T_mem_chart hVχpg hIτZ ch i₀ hIτA
  have hT0 : ch.T i₀ ≠ 0 := ch.T_ne_zero i₀

  obtain ⟨hN, hIhI, hIhc, hD3pt⟩ := G.isDeltaDiffIdeal
  have hIhZ : IsCosupportedInNonGoodLocus D X G.blowupData.mergeBlowup G.deltaDiffIdeal := isCosupportedInNonGoodLocus_of_isCosupportedIn_pull hX hF hV01v hV01W hIhI hIhc
  obtain ⟨e₀, he₀, -⟩ := hD3pt R' hR'
  have he₀0 : e₀ ≠ 0 := coherentIdeal_generator_ne_zero hV01v hIhI hR' he₀
  obtain ⟨hpcI, hcZ⟩ := hZpull c hc hcc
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
    ⟨⟨hR'Ae, hR'Aφ⟩, hR', (GluingDivisorData.le_of_mem_spec hR₀A).trans hd.1⟩
  obtain ⟨s, hsA, hsu, hsU⟩ := (ChartProperties.normalVarietyProperties k).basis hUo hR'U hAe hR'Ae
  obtain ⟨hA01, hspecA01⟩ := hb.away_chart hAe hsA hsu.2.1
  have hR'A01 : R' ∈ spec (away Ae s) := by rw [hspecA01]; exact ⟨hR'Ae, hsu⟩
  have hA01V : spec (away Ae s) ⊆ G.blowupData.mergeBlowup := fun R hR => (hsU hR).2.1
  have hIhA01 : ∀ R ∈ spec (away Ae s), G.deltaDiffIdeal R = spanIn R {e} := fun R hR => hIhe R (hsU hR).1.1
  have hcA01 : ∀ R ∈ spec (away Ae s), pullback G.blowupData.pairData.chiNonnegPart₀ c R = spanIn R {φ} := fun R hR => hcφ R (hsU hR).1.2
  have hleA01 : ∀ R ∈ spec (away Ae s), ch.A ≤ R := fun R hR => (hsU hR).2.2
  have heA01 : e ∈ away Ae s := GluingDivisorData.le_away Ae s heA
  have hφA01 : φ ∈ away Ae s :=
    hb.mem_local.2 fun R hR => GluingDivisorData.le_of_mem_spec (hsU hR).1.2 hφA
  have hTA01 : ch.T i₀ ∈ away Ae s := hb.mem_local.2 fun R hR => hleA01 R hR hTA

  have hbelow : ∀ R ∈ spec (away Ae s), ∃ R₁ ∈ spec ch.A, Dominates R R₁ := fun R hR => by
    obtain ⟨R₁, ⟨hR₁A, hdR₁⟩, -⟩ := hb.centre (GluingDivisorData.isLocalSubalgebra_of_mem_spec hR) (hleA01 R hR)
    exact ⟨R₁, hR₁A, hdR₁⟩

  obtain ⟨L, _, _, _, _, g, t, ε, δ, hg, ht, hε, hgen3, hδ⟩ :=
    exists_kummerExtension_derivation_extending D ch.l ch.G (ch.T i₀) e (GluingDivisorData.m_pos G) hN
  have : CharZero L := charZero_of_algebra k L
  have hm := GluingDivisorData.m_pos G
  have hm₀ : 0 < G.blowupData.cartierMult := G.blowupData.isDeltaCartierMultiple.1
  have hG0 : ch.G ≠ 0 := kummerChart_localEquation_ne_zero ch
  have hε0 : ε ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hε
    exact he0 ((map_eq_zero_iff _ (algebraMap K L).injective).1 hε.symm)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at ht
    exact hT0 ((map_eq_zero_iff _ (algebraMap K L).injective).1 ht.symm)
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
    have hRl := GluingDivisorData.isLocalSubalgebra_of_mem_spec hR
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
      ∀ i, (![ch.T i₀ ^ (G.deltaDiffMult * G.blowupData.cartierMult), e ^ (G.tauMult * G.blowupData.cartierMult)] : Fin 2 → K) i ∈ E ∧
        ((![ch.T i₀ ^ (G.deltaDiffMult * G.blowupData.cartierMult), e ^ (G.tauMult * G.blowupData.cartierMult)] : Fin 2 → K) i)⁻¹ ∈ E := by
    intro E hE hEA hnZ i
    have hEV := hA01V hEA
    obtain ⟨he1, he2⟩ := generator_isUnit_of_not_mem_preimageNonGoodLocus hX hW01M hV01pg hIhZ hEV hnZ (hIhA01 E hEA)
    obtain ⟨R₁, hR₁A, hdR₁⟩ := hbelow E hEA
    have hnZ₁ : R₁ ∉ preimageNonGoodLocus D X G.blowupData.pairData.normalizedBlowup₀ := by
      rintro ⟨-, R₂, hR₂, hd2, hlc⟩
      exact hnZ ⟨hE.1, R₂, hR₂, Seeing.dominates_trans hdR₁ hd2, hlc⟩
    obtain ⟨hT1, hT2⟩ := generator_isUnit_of_not_mem_preimageNonGoodLocus hX hW₀M hVχpg hIτZ (ch.spec_subset hR₁A) hnZ₁ (hIτA R₁ hR₁A)
    fin_cases i
    · show ch.T i₀ ^ (G.deltaDiffMult * G.blowupData.cartierMult) ∈ E ∧ (ch.T i₀ ^ (G.deltaDiffMult * G.blowupData.cartierMult))⁻¹ ∈ E
      exact ⟨E.pow_mem (hdR₁.1 hT1) _, by rw [← inv_pow]; exact E.pow_mem (hdR₁.1 hT2) _⟩
    · show e ^ (G.tauMult * G.blowupData.cartierMult) ∈ E ∧ (e ^ (G.tauMult * G.blowupData.cartierMult))⁻¹ ∈ E
      exact ⟨E.pow_mem he1 _, by rw [← inv_pow]; exact E.pow_mem he2 _⟩
  have hTne : ∀ i, (![ch.T i₀ ^ (G.deltaDiffMult * G.blowupData.cartierMult), e ^ (G.tauMult * G.blowupData.cartierMult)] : Fin 2 → K) i ≠ 0 := by
    intro i; fin_cases i
    · exact (pow_ne_zero _ hT0 : ch.T i₀ ^ (G.deltaDiffMult * G.blowupData.cartierMult) ≠ 0)
    · exact (pow_ne_zero _ he0 : e ^ (G.tauMult * G.blowupData.cartierMult) ≠ 0)
  have hgpow : (g / ε) ^ (G.tauMult * G.deltaDiffMult * G.blowupData.cartierMult) = algebraMap K L ((ch.G ^ G.deltaDiffMult / e ^ G.tauMult) ^ G.blowupData.cartierMult) := by
    have e1 : (g / ε) ^ (G.tauMult * G.deltaDiffMult) = (g ^ G.tauMult) ^ G.deltaDiffMult / (ε ^ G.deltaDiffMult) ^ G.tauMult := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm G.deltaDiffMult G.tauMult]
    rw [pow_mul, e1, hg, hε, ← map_pow, ← map_pow, ← map_div₀, ← map_pow]
  have htpow : ∀ i, (![t, ε] : Fin 2 → L) i ^ (G.tauMult * G.deltaDiffMult * G.blowupData.cartierMult) =
      algebraMap K L ((![ch.T i₀ ^ (G.deltaDiffMult * G.blowupData.cartierMult), e ^ (G.tauMult * G.blowupData.cartierMult)] : Fin 2 → K) i) := by
    intro i; fin_cases i
    · show t ^ (G.tauMult * G.deltaDiffMult * G.blowupData.cartierMult) = algebraMap K L (ch.T i₀ ^ (G.deltaDiffMult * G.blowupData.cartierMult))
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
      T := ![ch.T i₀ ^ (G.deltaDiffMult * G.blowupData.cartierMult), e ^ (G.tauMult * G.blowupData.cartierMult)], T_ne_zero := hTne, T_isUnit_off_nonGoodLocus := hTsupp,
      g := g / ε, t := ![t, ε], g_pow := hgpow, t_pow := htpow, adjoin_eq_top := hgen', δ := ε • δ, δ_eq := hδ',
      A' := integralClosureInExtension (away Ae s) L, A'_eq := coe_integralClosureInExtension (away Ae s) L }

  have hδA : ∀ x ∈ ch'.A', ch'.δ x ∈ ch'.A' := kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation rootScaledDerivationPreservesKummerNormalisation hX hW01M hV01pg ch'
  have hde : ch'.δ (algebraMap K L e) / algebraMap K L e ∈ ch'.A' :=
    kummerChart_logDeriv_mem rootScaledDerivationPreservesKummerNormalisation hX hW01M hV01pg ch' hIhZ he0 heA01 hIhA01
  obtain ⟨-, hIτZ'⟩ := hZpull G.Iτ hIτχ hIτcχ
  have hIτA01 : ∀ R ∈ spec (away Ae s), pullback G.blowupData.pairData.chiNonnegPart₀ G.Iτ R = spanIn R {ch.T i₀} := by
    intro R hR
    obtain ⟨R₁, hR₁A, hdR₁⟩ := hbelow R hR
    rw [pull_eq_spanIn hVχv G.Iτ (ch.spec_subset hR₁A) (GluingDivisorData.isLocalSubalgebra_of_mem_spec hR) hdR₁, hIτA R₁ hR₁A, Seeing.spanIn_spanIn_of_le hdR₁.1]
  have hdT : ch'.δ (algebraMap K L (ch.T i₀)) / algebraMap K L (ch.T i₀) ∈ ch'.A' :=
    kummerChart_logDeriv_mem rootScaledDerivationPreservesKummerNormalisation hX hW01M hV01pg ch' hIτZ' hT0 hTA01 hIτA01
  have hdφ : ch'.δ (algebraMap K L φ) / algebraMap K L φ ∈ ch'.A' :=
    kummerChart_logDeriv_mem rootScaledDerivationPreservesKummerNormalisation hX hW01M hV01pg ch' hcZ hφ0 hφA01 hcA01
  have hchδ : ∀ x, ch'.δ x = ε * δ x := fun x => by
    show (ε • δ) x = ε * δ x
    rw [Derivation.smul_apply, smul_eq_mul]

  have hloc : IsLocalizationOf (away Ae s) R' := (hb.spec_iff.1 hR'A01).2
  have hnorm : ∀ x : K, IsIntegral (away Ae s) x → x ∈ away Ae s := hA01.2.2
  have hint : ∀ z : L, IsIntegral (away Ae s) z → IsIntegral (away Ae s) (ch'.δ z) := fun z hz => hδA z hz
  have hB : ∀ x ∈ localizedIntegralClosure (away Ae s) R' L, ε * δ x ∈ localizedIntegralClosure (away Ae s) R' L := by
    intro x hx
    rw [← hchδ]; exact derivation_mem_localizedIntegralClosure ch'.δ hint hx
  have hmN : 0 < G.tauMult * G.deltaDiffMult := Nat.mul_pos hm hN
  have htε : t / ε ∈ localizedIntegralClosure (away Ae s) R' L := by
    refine mem_localizedIntegralClosure_of_pow_eq hloc (heff (ch.T i₀) e (hIτA R₀ hR₀A) (hIhA01 R' hR'A01)) hmN ?_
    rw [div_pow, pow_mul, ht, mul_comm G.tauMult G.deltaDiffMult, pow_mul, hε, map_div₀, map_pow, map_pow]
  have hmL : ((G.tauMult : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hdt : ε * δ t / t ∈ localizedIntegralClosure (away Ae s) R' L := by
    apply mem_localizedIntegralClosure_of_isIntegral
    have e1 : ε * δ t / t = ch'.δ (algebraMap K L (ch.T i₀)) / algebraMap K L (ch.T i₀) *
        algebraMap k L ((G.tauMult : k)⁻¹) := by
      rw [hchδ, ← ht, Derivation.leibniz_pow, map_inv₀, map_natCast]
      simp only [nsmul_eq_mul, smul_eq_mul]
      have hpm : t ^ G.tauMult = t ^ (G.tauMult - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [hpm]
      field_simp
    rw [e1]
    exact (ch'.A'.mul_mem hdT (ch'.A'.algebraMap_mem _) : _ ∈ ch'.A')
  have hdφ' : ε * δ (algebraMap K L φ) / algebraMap K L φ ∈ localizedIntegralClosure (away Ae s) R' L := by
    apply mem_localizedIntegralClosure_of_isIntegral; rw [← hchδ]; exact hdφ
  have hφL : algebraMap K L φ ≠ 0 := (map_ne_zero _).2 hφ0
  have hf : ∀ i, ∃ b ∈ localizedIntegralClosure (away Ae s) R' L, algebraMap K L (f i) = algebraMap K L φ * b := by
    intro i
    have h1 : f i ∈ c R₀ := by rw [hgen.2 R₀ hR₀A]; exact Submodule.subset_span ⟨i, rfl⟩
    have h2 : f i ∈ pullback G.blowupData.pairData.chiNonnegPart₀ c R' := Submodule.subset_span ⟨R₀, hR₀, hd, h1⟩
    rw [hcA01 R' hR'A01, GluingBlowupData.mem_spanIn_singleton] at h2
    obtain ⟨r, hr, hfr⟩ := h2
    exact ⟨algebraMap K L r, algebraMap_mem_localizedIntegralClosure_of_mem hloc hr, by rw [hfr, map_mul, mul_comm]⟩
  have hind : ∀ i j, ∃ b ∈ localizedIntegralClosure (away Ae s) R' L,
      t ^ j * (⇑δ)^[j] (algebraMap K L (f i)) = algebraMap K L φ * b :=
    fun i => exists_pow_mul_iterate_derivation_eq_mul δ _ hε0 ht0 hφL hB htε hdt hdφ' (hf i)

  refine ⟨φ, hφ0, hcA01 R' hR'A01, ?_⟩
  have hR'pt : IsPoint R' := Seeing.isPoint_of_mem_isVariety hV01v hR'
  have hR'n : IsNormal R' := (hb.pt hR'pt).2.1
  have hS : scaledIteratePowerSet D ch.l ch.G (ch.T i₀) ch.m f ⊆ spanIn R' {φ ^ G.tauMult} := by
    rintro x ⟨j, i, rfl⟩
    obtain ⟨b, hbB, hb'⟩ := hind i j
    have hx : algebraMap K L (ch.T i₀ ^ j * (scaledIterate D ch.l ch.G ch.m (f i) j ^ ch.m / ch.G ^ j)) =
        (algebraMap K L φ * b) ^ G.tauMult := by
      rw [← hb', map_mul, hchm, algebraMap_scaledIterate_pow D ch.l ch.G G.tauMult hm g hg hG0 δ hδ (f i) j, map_pow, ← ht, mul_pow,
        ← pow_mul, ← pow_mul, mul_comm j G.tauMult]
    have hq : ch.T i₀ ^ j * (scaledIterate D ch.l ch.G ch.m (f i) j ^ ch.m / ch.G ^ j) / φ ^ G.tauMult ∈ R' := by
      apply mem_of_algebraMap_mem_localizedIntegralClosure (L := L) hnorm hloc.1
      rw [map_div₀, hx, map_pow, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ hφL)]
      exact (localizedIntegralClosure (away Ae s) R' L).pow_mem hbB _
    rw [GluingBlowupData.mem_spanIn_singleton]
    exact ⟨_, hq, by rw [div_mul_cancel₀ _ (pow_ne_zero _ hφ0)]⟩
  have hicl := (ChartProperties.integralClosureAxioms k).span (R := R') (I := ({φ ^ G.tauMult} : Set K))
  have hprinc' : Desingularization.LogRegularModels.integralClosureIdeal R' (spanIn R' {φ ^ G.tauMult}) = spanIn R' {φ ^ G.tauMult} := by
    rw [hicl.2.1, (ChartProperties.integralClosureAxioms k).princ hR'n]
  rw [hcTR₀, ← hprinc']
  refine (ChartProperties.integralClosureAxioms k).mono hd.1 ?_
  intro x hx
  apply ((ChartProperties.integralClosureAxioms k).span (R := R') (I := spanIn R' {φ ^ G.tauMult})).2.2.1
  have h1 : spanIn R₀ (scaledIteratePowerSet D ch.l ch.G (ch.T i₀) ch.m f) ⊆
      spanIn R' (scaledIteratePowerSet D ch.l ch.G (ch.T i₀) ch.m f) := FrameOfVariety.spanIn_mono hd.1
  have h2 := h1 hx
  unfold spanIn at h2 ⊢
  rw [SetLike.mem_coe] at h2 ⊢
  refine Submodule.span_le.2 ?_ h2
  intro y hy
  exact Submodule.subset_span (hS hy)

end core

end Foliation.Curves.GlobalStep
