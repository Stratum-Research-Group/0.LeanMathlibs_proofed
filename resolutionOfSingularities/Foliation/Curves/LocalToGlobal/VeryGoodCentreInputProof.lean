import Foliation.Curves.LocalToGlobal.GoodDerivationOnKummerCover
import Foliation.Curves.LocalToGlobal.RegularityDescentEssEtale
import Foliation.Curves.LocalToGlobal.KummerCoverAndVeryGoodCentre

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

set_option maxHeartbeats 1000000 in

theorem veryGoodCentreInputOfNoetherian_holds (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (hS : S.IsStandard) (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S)
    (hL2 : ValuationRingPreimageHenselian S) (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (h5 : BaseMonomialMembership S.residueField S.frame)
    (hin : ChartRingIndEtaleOverRegularLocal S Ch) (hB3 : ScaledDerivationIsGood S Ch) : VeryGoodCentreInputOfNoetherian S Ch := by
  classical
  intro Cq hCq c s0 M γT hCM hMB hC4 hμ hN hdag
  have hc : c.IsTowerChart := hMB.1
  have hM := mv_mem_divisibleValueGroup_and_Lat hCM hMB
  have hMl : ∀ i, S.scaleExponent s0 M i ∈ c.lattice := fun i => (hM i).2
  haveI : CharZero k := hS.charZero

  obtain ⟨⟨hPdom, hPic, hPreg, -, -⟩, ⟨hPR, hRic, hRind⟩, ⟨hFK, hFalg⟩, -⟩ := hin Cq hCq c s0 M γT hCM hMB hμ
  obtain ⟨-, ⟨h2a, ⟨hPS, hEssP⟩, ⟨hreg, hspan, hdim⟩, h2d, hFF⟩, hpart3⟩ :=
    galoisClosureChartEtale_holds S Ch hS hOK h1 hL2 hL4 hD5 h7 hin Cq hCq c s0 M γT hCM hMB hμ
  haveI := hreg
  haveI := hPreg
  set St := S.chartInterKummer c (S.scaleExponent s0 M) with hStdef
  haveI hStloc : IsLocalRing St := hreg.toIsLocalRing

  have hAR := chartAlgebra_le_henselRing hS hOK hL4 h7 hCM hMB
  have hASt : ∀ a ∈ S.affineRing, a ∈ St := fun a ha => mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨hAR ha, mem_kummerExtension_of_mem_baseField c (hS.affineRing_le ha)⟩
  have hIC : ∀ h ∈ S.kummerExtension c, IsIntegral (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) h → h ∈ St := by
    intro h hK hI
    have : h ∈ (St : Set E) := by
      rw [h2a]
      exact Algebra.subset_adjoin ⟨h, Algebra.subset_adjoin ⟨hK, hI⟩, 1, Subalgebra.one_mem _,
        one_not_mem_Pw hS, (div_one h).symm⟩
    exact this
  haveI := hPdom
  have hfrac := exists_div_Stil_of_mem_kummerExtension (M := S.scaleExponent s0 M) hPS hIC hFK hFalg
  have hfracR : ∀ x ∈ S.kummerExtension c, ∃ a ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), ∃ b ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), b ≠ 0 ∧ x = a / b :=
    fun x hx => ktil_subset_fractionSet hS hOK h1 hL2 hL4 hD5 h7 hCM hMB hμ hx
  haveI := hPic
  haveI := hRic
  obtain ⟨hnorm, hIntSt⟩ := stil_isIntegrallyClosed_and_integralClosure_le (S := S) (c := c) (M := S.scaleExponent s0 M) hPS hEssP Algebra.essentiallyEtaleOverNormalIsNormal
    hAR hfracR
  haveI := hnorm
  haveI := ktil_finiteDimensional hS h1 hc
  haveI := ktil_isGalois hS h1 hc
  have hleKp : S.veryGoodSubfield c (S.scaleExponent s0 M) ≤ S.kummerExtension c := fun x hx => veryGoodSubfield_le_kummerExtension hS h1 hc hMl x hx
  have hStKt : ∀ x ∈ St, x ∈ S.kummerExtension c := fun x hx => (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hx).2
  haveI : FiniteDimensional S.functionField (S.veryGoodSubfield c (S.scaleExponent s0 M)) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hleKp).toLinearMap
      (IntermediateField.inclusion hleKp).injective
  have hStfrac : ∀ x ∈ S.kummerExtension c, ∃ a ∈ St, ∃ b ∈ St, b ≠ 0 ∧ x = a / b := hfrac

  set R1 := S.centreLocalRing c (S.scaleExponent s0 M) with hR1def
  have hKfrac : ∀ x ∈ S.functionField, ∃ a ∈ (St ⊓ S.functionField.toSubalgebra : Subalgebra k E),
      ∃ b ∈ (St ⊓ S.functionField.toSubalgebra : Subalgebra k E), b ≠ 0 ∧ x = a / b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hS.affineRing_fraction x hx
    exact ⟨a, ⟨hASt a ha, hS.affineRing_le ha⟩, b, ⟨hASt b hb, hS.affineRing_le hb⟩, hb0, e⟩
  haveI : IsIntegrallyClosed R1 := isIntegrallyClosed_inf_intermediateField St S.functionField
    (fun x hx => by obtain ⟨a, ha, b, hb, hb0, e⟩ := hKfrac x hx; exact ⟨a, ha.1, b, hb.1, hb0, e⟩) hKfrac
  haveI : IsNoetherianRing R1 := hN
  haveI hN' : IsNoetherianRing ↥(St ⊓ S.functionField.toSubalgebra) := hN
  haveI hIC' : IsIntegrallyClosed ↥(St ⊓ S.functionField.toSubalgebra) := (inferInstance : IsIntegrallyClosed R1)
  have hCS : ∀ x ∈ S.kummerExtension c, IsIntegral R1 x → x ∈ St := fun x hx hi =>
    mem_of_isIntegral_of_isIntegrallyClosed St (hStfrac x hx) (isIntegral_of_subalgebra_le inf_le_left hi)
  have hloc := exists_integral_fraction_in_subfield hleKp St hStKt R1 (fun r hr => hr.2) hCS hdag
  haveI hSpN : IsNoetherianRing (ringInfSubfield (Kp := S.veryGoodSubfield c (S.scaleExponent s0 M)) St) :=
    isNoetherianRing_inf_subfield St S.functionField (S.veryGoodSubfield c (S.scaleExponent s0 M)) hKfrac (fun x hx hi => hCS x (hleKp hx) hi) hloc

  have hF : ∀ x ∈ ((S.veryGoodSubfield c (S.scaleExponent s0 M)).restrictScalars k).toSubalgebra, x ≠ 0 →
      x⁻¹ ∈ ((S.veryGoodSubfield c (S.scaleExponent s0 M)).restrictScalars k).toSubalgebra :=
    fun x hx _ => (show x⁻¹ ∈ S.veryGoodSubfield c (S.scaleExponent s0 M) from inv_mem hx)
  haveI hSploc : IsLocalRing (ringInfSubfield (Kp := S.veryGoodSubfield c (S.scaleExponent s0 M)) St) := isLocalRing_inf_intermediateField St _ hF
  have hKKp : ∀ x ∈ S.functionField, x ∈ S.veryGoodSubfield c (S.scaleExponent s0 M) := fun x hx => (S.veryGoodSubfield c (S.scaleExponent s0 M)).algebraMap_mem ⟨x, hx⟩
  have hSpfrac : ∀ x ∈ S.veryGoodSubfield c (S.scaleExponent s0 M), ∃ a ∈ ringInfSubfield (Kp := S.veryGoodSubfield c (S.scaleExponent s0 M)) St,
      ∃ b ∈ ringInfSubfield (Kp := S.veryGoodSubfield c (S.scaleExponent s0 M)) St, b ≠ 0 ∧ x = a / b := by
    intro x hx
    letI : Algebra S.affineRing S.functionField := (Subalgebra.inclusion (show S.affineRing ≤ S.functionField.toSubalgebra from fun a ha => hS.affineRing_le ha)).toRingHom.toAlgebra
    haveI : IsScalarTower S.affineRing S.functionField E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsFractionRing S.affineRing S.functionField := isFractionRing_of_le_intermediateField S.affineRing S.functionField (fun a ha => hS.affineRing_le ha) hS.affineRing_fraction
    have hxK := hleKp hx
    have hintK : IsIntegral S.functionField x :=
      IntermediateField.isIntegral_iff.1 (Algebra.IsIntegral.isIntegral (R := S.functionField) (⟨x, hxK⟩ : S.kummerExtension c))
    have hA' : IsAlgebraic S.affineRing x := (IsFractionRing.isAlgebraic_iff S.affineRing S.functionField E).2 hintK.isAlgebraic
    obtain ⟨y, hy0, hyi⟩ := hA'.exists_integral_multiple
    have hyE : (y : E) ≠ 0 := fun h => hy0 (Subtype.ext h)
    have hyS : (y : E) ∈ ringInfSubfield (Kp := S.veryGoodSubfield c (S.scaleExponent s0 M)) St := ⟨hASt _ y.2, hKKp _ (hS.affineRing_le y.2)⟩
    have hyx : (y : E) * x ∈ ringInfSubfield (Kp := S.veryGoodSubfield c (S.scaleExponent s0 M)) St :=
      ⟨hIntSt ⟨mul_mem (mem_kummerExtension_of_mem_baseField c (hS.affineRing_le y.2)) hxK, hyi⟩,
        (show (y : E) * x ∈ S.veryGoodSubfield c (S.scaleExponent s0 M) from mul_mem (hKKp _ (hS.affineRing_le y.2)) hx)⟩
    exact ⟨_, hyx, _, hyS, hyE, by field_simp⟩
  haveI hSpIC : IsIntegrallyClosed (ringInfSubfield (Kp := S.veryGoodSubfield c (S.scaleExponent s0 M)) St) :=
    isIntegrallyClosed_inf_intermediateField St ((S.veryGoodSubfield c (S.scaleExponent s0 M)).restrictScalars k) (fun x hx => hStfrac x (hleKp hx)) hSpfrac
  have hR1Sp : R1 ≤ ringInfSubfield (Kp := S.veryGoodSubfield c (S.scaleExponent s0 M)) St := fun x hx => ⟨hx.1, hKKp x hx.2⟩

  haveI : IsAlgClosed E := hS.isAlgClosed
  haveI : Algebra.IsAlgebraic S.functionField E := hS.isAlgebraic
  haveI : IsAlgClosure S.functionField E := ⟨hS.isAlgClosed, hS.isAlgebraic⟩
  haveI : Normal S.functionField E := IsAlgClosure.normal S.functionField E
  have hinert : ∀ σ : S.kummerExtension c ≃ₐ[S.functionField] S.kummerExtension c, (∀ x ∈ S.veryGoodSubfield c (S.scaleExponent s0 M), galoisImage σ x = x) →
      (∀ s, s ∈ St ↔ galoisImage σ s ∈ St) → (∀ s ∈ St, galoisImage σ s - s = 0 ∨ (galoisImage σ s - s)⁻¹ ∉ St) → σ = 1 := by
    intro σ hfix hpres hres
    let σ' : E ≃ₐ[S.functionField] E := σ.liftNormal E
    have hσ' : ∀ y : S.kummerExtension c, σ' (y : E) = ((σ y : S.kummerExtension c) : E) := fun y =>
      AlgEquiv.liftNormal_commutes σ E y
    have hgal : ∀ x ∈ S.kummerExtension c, σ' x = galoisImage σ x := fun x hx => by
      rw [show x = ((⟨x, hx⟩ : S.kummerExtension c) : E) from rfl, hσ', galoisImage_coe]
    have hout : ∀ x, x ∉ S.kummerExtension c → σ' x ∉ S.kummerExtension c := by
      intro x hx hσx
      apply hx
      have : σ' (((σ⁻¹ ⟨σ' x, hσx⟩ : S.kummerExtension c)) : E) = σ' x := by
        rw [hσ']; show ((σ (σ⁻¹ ⟨σ' x, hσx⟩) : S.kummerExtension c) : E) = σ' x
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      rw [← σ'.injective this]; exact Subtype.mem _
    have hσS : ∀ s, s ∈ St ↔ σ' s ∈ St := by
      intro s
      by_cases hsK : s ∈ S.kummerExtension c
      · rw [hgal s hsK]; exact hpres s
      · exact ⟨fun h => absurd (hStKt s h) hsK, fun h => absurd (hStKt _ h) (hout s hsK)⟩
    have hres' : ∀ s ∈ St, σ' s - s = 0 ∨ (σ' s - s)⁻¹ ∉ St := fun s hs => by
      rw [hgal s (hStKt s hs)]; exact hres s hs
    have hx : ∀ i, σ' (S.chartMonomialCoord c i) = S.chartMonomialCoord c i := fun i => by
      have hKp : S.chartMonomialCoord c i ∈ S.veryGoodSubfield c (S.scaleExponent s0 M) := rootsAtCenter_mem_veryGoodSubfield c (S.scaleExponent s0 M) (.inl i)
      rw [hgal _ (hleKp hKp)]; exact hfix _ hKp
    have hω : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → σ' (S.scaledParam (S.scaleExponent s0 M) i) = S.scaledParam (S.scaleExponent s0 M) i := by
      intro i hi
      have hKp : S.scaledParam (S.scaleExponent s0 M) i ∈ S.veryGoodSubfield c (S.scaleExponent s0 M) := by
        have : S.scaledParam (S.scaleExponent s0 M) i = S.rootsAtCenter c (S.scaleExponent s0 M) (.inr ⟨i, hi⟩) := by rw [rootsAtCenter_inr hS]
        rw [this]; exact rootsAtCenter_mem_veryGoodSubfield c _ _
      rw [hgal _ (hleKp hKp)]; exact hfix _ hKp
    have hall := inertiaSet_fixes_kummerExtension hS h1 h7 hc hMl (fun i => (hM i).1) hspan hdim
      (fun τ p => by obtain ⟨_, -, -, hz, -⟩ := (hpart3 τ).2.2.2 p; exact hz) hfrac σ' hσS hres' hx hω
    ext y
    have := hall (y : E) y.2
    rw [hσ'] at this
    exact this
  obtain ⟨hlocal, hess⟩ := essentiallyEtale_of_ringInfSubfield hleKp St hStKt hStfrac hSpfrac R1 hR1Sp hdag hinert
  letI : Algebra (ringInfSubfield (Kp := S.veryGoodSubfield c (S.scaleExponent s0 M)) St) St :=
    (Subalgebra.inclusion (inf_le_left : ringInfSubfield (Kp := S.veryGoodSubfield c (S.scaleExponent s0 M)) St ≤ St)).toRingHom.toAlgebra
  haveI := hlocal
  have hregSp : IsRegularLocalRing (ringInfSubfield (Kp := S.veryGoodSubfield c (S.scaleExponent s0 M)) St) := isRegularLocalRing_of_essentiallyEtale_of_isRegularLocalRing hess
  refine ⟨hregSp, ?_⟩

  obtain ⟨-, hγL, -, ⟨hLam, hGood⟩, b, cc, hcc0, hgeq⟩ := hB3 Cq hCq c s0 M γT hCM hMB hC4
  set θ : Derivation k E E := (S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M))⁻¹ • S.foliationDerivation with hθdef
  have hθapp : ∀ x, θ x = (S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M))⁻¹ * S.foliationDerivation x := fun x => by
    rw [hθdef, Derivation.smul_apply, smul_eq_mul]
  have hgK : S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M) ∈ S.veryGoodSubfield c (S.scaleExponent s0 M) := by
    rw [hgeq]
    refine mul_mem (prod_mem fun i _ => zpow_mem (rootsAtCenter_mem_veryGoodSubfield c _ (.inl i)) _) (prod_mem fun i _ => ?_)
    by_cases hi : (i : ℕ) < S.numRoots
    · have : S.scaledParam (S.scaleExponent s0 M) i = S.rootsAtCenter c (S.scaleExponent s0 M) (.inr ⟨i, hi⟩) := by rw [rootsAtCenter_inr hS]
      rw [this]; exact zpow_mem (rootsAtCenter_mem_veryGoodSubfield c _ _) _
    · rw [hcc0 i (not_lt.1 hi), zpow_zero]; exact one_mem _
  have hKtK : S.functionField ≤ (S.kummerExtension c).restrictScalars k := fun x hx => mem_kummerExtension_of_mem_baseField c hx
  have hKpK : S.functionField ≤ (S.veryGoodSubfield c (S.scaleExponent s0 M)).restrictScalars k := fun x hx => hKKp x hx
  have hintK : ∀ x ∈ S.kummerExtension c, IsIntegral S.functionField x := fun x hx =>
    IntermediateField.isIntegral_iff.1 (Algebra.IsIntegral.isIntegral (R := S.functionField) (⟨x, hx⟩ : S.kummerExtension c))
  have hθR : ∀ x ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), θ x ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := hLam.1
  have hθSt : ∀ x ∈ St, θ x ∈ St := by
    intro x hx
    refine mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨hθR x (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hx).1, ?_⟩
    rw [hθapp]
    exact mul_mem (inv_mem (hleKp hgK))
      (derivation_apply_mem_of_isIntegral S.functionField ((S.kummerExtension c).restrictScalars k) hKtK S.foliationDerivation hS.foliationDerivation_mem (hStKt x hx) (hintK x (hStKt x hx)))
  have hθSp : ∀ x ∈ ringInfSubfield (Kp := S.veryGoodSubfield c (S.scaleExponent s0 M)) St, θ x ∈ ringInfSubfield (Kp := S.veryGoodSubfield c (S.scaleExponent s0 M)) St := by
    intro x hx
    refine ⟨hθSt x hx.1, ?_⟩
    show θ x ∈ S.veryGoodSubfield c (S.scaleExponent s0 M)
    rw [hθapp]
    exact mul_mem (inv_mem hgK) (derivation_apply_mem_of_isIntegral S.functionField ((S.veryGoodSubfield c (S.scaleExponent s0 M)).restrictScalars k) hKpK S.foliationDerivation
      hS.foliationDerivation_mem hx.2 (hintK x (hStKt x hx.1)))

  obtain ⟨hH, hmaxR⟩ := henselRing_isHenselianLocalAt hD5 hc hM
  haveI hRloc : IsLocalRing (S.chartScaledHenselization c (S.scaleExponent s0 M)) := hH.toIsLocalRing
  have hGoodR := isGood_resDer_of_isGoodDerivation (S := S) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hmaxR θ hθR hGood

  letI iSR : Algebra St (S.chartScaledHenselization c (S.scaleExponent s0 M)) :=
    (Subalgebra.inclusion (inf_le_left : St ≤ S.chartScaledHenselization c (S.scaleExponent s0 M))).toRingHom.toAlgebra
  have hmaxSt := mem_maximalIdeal_Stil_iff hS hL2 hD5 hc hM (M := S.scaleExponent s0 M)
  haveI hlocSR : IsLocalHom (algebraMap St (S.chartScaledHenselization c (S.scaleExponent s0 M))) := ⟨fun a ha => by
    by_contra hna
    have h1 : a ∈ maximalIdeal St := (mem_maximalIdeal _).2 hna
    have h2 : algebraMap St (S.chartScaledHenselization c (S.scaleExponent s0 M)) a ∈ maximalIdeal (S.chartScaledHenselization c (S.scaleExponent s0 M)) :=
      (hmaxR _).2 ((hmaxSt a).1 h1)
    exact (mem_maximalIdeal _).1 h2 ha⟩
  haveI : Module.Flat St (S.chartScaledHenselization c (S.scaleExponent s0 M)) := by
    obtain ⟨hle', hFF2⟩ := hFF
    exact hFF2.toFlat
  have hm : (maximalIdeal St).map (algebraMap St (S.chartScaledHenselization c (S.scaleExponent s0 M))) = maximalIdeal (S.chartScaledHenselization c (S.scaleExponent s0 M)) := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun s hs => (hmaxR _).2 ((hmaxSt s).1 hs)) ?_
    have hmI : S.positiveValuationIdeal (S.chartScaledHenselization c (S.scaleExponent s0 M)) = maximalIdeal (S.chartScaledHenselization c (S.scaleExponent s0 M)) := by
      unfold positiveValuationIdeal
      have : {a : S.chartScaledHenselization c (S.scaleExponent s0 M) | (a : E) ∈ S.positiveValuationSet} = (maximalIdeal (S.chartScaledHenselization c (S.scaleExponent s0 M)) : Set _) := by
        ext a; exact (hmaxR a).symm
      rw [this, Ideal.span_eq]
    rw [← hmI, ← h2d]
    refine Ideal.span_le.2 ?_
    rintro a ⟨haS, haP⟩
    have : a = algebraMap St (S.chartScaledHenselization c (S.scaleExponent s0 M)) ⟨a, haS⟩ := Subtype.ext rfl
    rw [this]
    exact Ideal.mem_map_of_mem _ ((hmaxSt ⟨a, haS⟩).2 haP)
  have halg := residueField_algebraic_of_localIndEtale (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) St (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPS inf_le_left hRind hlocSR
  have hGoodSt : Statement.RankOne.IsLogCanonical k (restrictDerivationToSubalgebra St θ hθSt) :=
    (isGood_iff_of_flat_unramified hm halg (restrictDerivationToSubalgebra (S.chartScaledHenselization c (S.scaleExponent s0 M)) θ hθR)
      (restrictDerivationToSubalgebra St θ hθSt) (fun s => Subtype.ext rfl)).2 hGoodR

  have hGoodSp := shifted_derivation_isGood flatUnramifiedOfEssEtaleLocal
    (ringInfSubfield (Kp := S.veryGoodSubfield c (S.scaleExponent s0 M)) St) St inf_le_left hlocal hess θ hθSp hθSt hGoodSt
  have hGA := isLogCanonicalAt_of_isGood_resDer _ θ hθSp hGoodSp
  have hfun : (fun x => (S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M))⁻¹ * S.foliationDerivation x) = ⇑θ := funext fun x => (hθapp x).symm
  rw [hfun]
  exact hGA

end

end Foliation.Curves.LocalToGlobal
