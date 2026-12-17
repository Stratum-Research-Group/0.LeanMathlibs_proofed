import Foliation.Curves.GlobalStep.ValuationChartDataAndLocalProps
import Foliation.Curves.GlobalStep.GaussValuationOfDerivation
import Foliation.Curves.GlobalStep.TDerivationStrictBoundAlgebra
import Foliation.Curves.GlobalStep.CentreOnNormalisedBlowup
import Foliation.Curves.GlobalStep.RootChartAtFirstBlowupPoint
import Foliation.Curves.GlobalStep.IdealValueBoundsAtCentreOfBlowup

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section main
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem withTopInt_natCast_mul_toNat (j : ℕ) (T : ℤ) (hT : 0 ≤ T) : ((j * T.toNat : ℕ) : WithTop ℤ) = ((j * T : ℤ) : WithTop ℤ) := by
  rw [← WithTop.coe_natCast]; congr 1; push_cast; rw [Int.toNat_of_nonneg hT]

theorem tDerivationStrictBound_at (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingSecondBlowupData D X W β) {ν : AddValuation K (WithTop ℤ)}
    {R₀ : Subalgebra k K} {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (d : ValuationChartData G ν R₀ L) (e e' : L) (hM : d.IsLeastValuePair e e') (T Av Apv : ℤ) (hT : d.μ d.tauRoot = T)
    (hAv : d.μ e = Av) (hApv : d.μ e' = Apv)
    (hlt : Apv - G.divisorData.twistExp * Av < ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * T) :
    (∀ x ∈ d.firstTauIdeal, d.μ e < d.μ (d.tauRoot * d.chart.δ x)) ∧ ∀ x ∈ d.secondTauIdeal, d.μ e' < d.μ (d.tauRoot * d.chart.δ x) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero L := charZero_of_algebra k L
  set C := G.divisorData with hCdef
  set ch := d.chart with hchdef

  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hJ₀ := C.blowupData.pairData.isFrameSupportedIdeal_isStructure₀.1
  obtain ⟨hW₀v, hW₀m⟩ := isFrameBlowupModel_isVariety_modif hWv (⟨_, hJ₀, rfl⟩ : IsFrameBlowupModel W β C.blowupData.pairData.normalizedBlowup₀)
  have hW₀M : IsPrincipalizingBlowupModel D X C.blowupData.pairData.normalizedBlowup₀ := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ₀).1.1
  have hVχo : IsOpenSubspace C.blowupData.pairData.chiNonnegPart₀ C.blowupData.pairData.normalizedBlowup₀ := GluingDivisorData.isOpenIn_chiNonnegPart₀ hX hF C.blowupData.pairData
  have hVχpg : IsPreGood D X C.blowupData.pairData.normalizedBlowup₀ C.blowupData.pairData.chiNonnegPart₀ :=
    GluingBlowupData.isPreGood_of_subset C.blowupData.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1 hVχo (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ C.blowupData.pairData)
  have hR₀χ : R₀ ∈ C.blowupData.pairData.chiNonnegPart₀ := ch.spec_subset d.mem_spec_chart
  have hVχv : IsNormalVariety C.blowupData.pairData.chiNonnegPart₀ := (ChartProperties.normalVarietyProperties k).openVar K _ _ hW₀v hVχo ⟨R₀, hR₀χ⟩
  have hIτχ : IsCoherentIdeal C.blowupData.pairData.chiNonnegPart₀ C.Iτ := GluingDivisorData.isCoherentIdeal_of_subset (GluingDivisorData.isCoherentIdeal_Iτ C) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _)
  have hIτZ : IsCosupportedInNonGoodLocus D X C.blowupData.pairData.chiNonnegPart₀ C.Iτ :=
    isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull hX hF hW₀v hW₀m.1 hVχo hIτχ (GluingDivisorData.isCosupportedIn_of_subset (GluingDivisorData.isCosupportedIn_Iτ C) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _))
  have hIbχ : IsCoherentIdeal C.blowupData.pairData.chiNonnegPart₀ C.bIdeal := GluingDivisorData.isCoherentIdeal_of_subset (GluingDivisorData.isCoherentIdeal_Ib C) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _)
  have hIbZ : IsCosupportedInNonGoodLocus D X C.blowupData.pairData.chiNonnegPart₀ C.bIdeal :=
    isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull hX hF hW₀v hW₀m.1 hVχo hIbχ (GluingDivisorData.isCosupportedIn_of_subset (GluingDivisorData.isCosupportedIn_Ib C) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _))

  have hδA : ∀ x ∈ ch.A', ch.δ x ∈ ch.A' := kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation rootScaledDerivationPreservesKummerNormalisation hX hW₀M hVχpg ch
  have hintK : ∀ a ∈ ch.A, algebraMap K L a ∈ ch.A' := fun a ha => (kummerChart_mem_integralClosure_iff ch _).2 (isIntegral_algebraMap_of_mem ha)
  have hTA : ch.T d.tauIndex ∈ ch.A := kummerChart_T_mem_chart hVχpg hIτZ ch d.tauIndex d.hτ
  have hT1A : ch.T d.boundaryIndex ∈ ch.A := kummerChart_T_mem_chart hVχpg hIbZ ch d.boundaryIndex d.boundaryIdeal_eq
  have hT0ne : ch.T d.tauIndex ≠ 0 := ch.T_ne_zero d.tauIndex
  have hT1ne : ch.T d.boundaryIndex ≠ 0 := ch.T_ne_zero d.boundaryIndex
  have hdT0 : ch.δ (algebraMap K L (ch.T d.tauIndex)) / algebraMap K L (ch.T d.tauIndex) ∈ ch.A' :=
    kummerChart_logDeriv_mem rootScaledDerivationPreservesKummerNormalisation hX hW₀M hVχpg ch hIτZ hT0ne hTA d.hτ
  have hdT1 : ch.δ (algebraMap K L (ch.T d.boundaryIndex)) / algebraMap K L (ch.T d.boundaryIndex) ∈ ch.A' :=
    kummerChart_logDeriv_mem rootScaledDerivationPreservesKummerNormalisation hX hW₀M hVχpg ch hIbZ hT1ne hT1A d.boundaryIdeal_eq
  set T0L := algebraMap K L (ch.T d.tauIndex) with hT0Ldef
  set T1L := algebraMap K L (ch.T d.boundaryIndex) with hT1Ldef
  have hT0L0 : T0L ≠ 0 := (map_ne_zero _).2 hT0ne
  have hT1L0 : T1L ≠ 0 := (map_ne_zero _).2 hT1ne
  have hT1LA : T1L ∈ ch.A' := hintK _ hT1A

  have htm : d.tauRoot ^ ch.m = T0L := ch.t_pow d.tauIndex
  have hmpos := ch.m_pos
  have htA : d.tauRoot ∈ ch.A' := (kummerChart_mem_integralClosure_iff ch _).2 (IsIntegral.of_pow hmpos (by rw [htm]; exact isIntegral_algebraMap_of_mem hTA))
  have ht0 : d.tauRoot ≠ 0 := by
    intro h; rw [h, zero_pow hmpos.ne'] at htm; exact hT0L0 htm.symm
  set u := ch.δ T0L / T0L * algebraMap k L ((ch.m : k)⁻¹) with hudef
  have hu : u ∈ ch.A' := ch.A'.mul_mem hdT0 (ch.A'.algebraMap_mem _)
  have hmL : ((ch.m : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 hmpos.ne'
  have hδt : ch.δ d.tauRoot = d.tauRoot * u := by
    rw [hudef, ← htm, Derivation.leibniz_pow, map_inv₀, map_natCast]
    simp only [nsmul_eq_mul, smul_eq_mul]
    have hpm : d.tauRoot ^ ch.m = d.tauRoot ^ (ch.m - 1) * d.tauRoot := by rw [← pow_succ, Nat.sub_add_cancel hmpos]
    rw [hpm]
    field_simp
  have hv : ch.δ T1L / T1L ∈ ch.A' := hdT1
  have hδT1 : ch.δ T1L = T1L * (ch.δ T1L / T1L) := by field_simp

  have hkμ : ∀ c : k, c ≠ 0 → d.μ (algebraMap k L c) = 0 := d.isDivisorial.1
  have hTnn : 0 ≤ T := by have := d.nonneg_on_integralClosure _ htA; rw [hT] at this; exact_mod_cast this
  obtain ⟨μQ, hQle, hQeq, hQpos, hQ64, hQk⟩ :=
    exists_gaussValuation_on_fractionField ch.A' (exists_div_eq_of_kummerChart ch) ch.δ hδA d.μ hkμ d.nonneg_on_integralClosure T.toNat
  have hjρ : ∀ j : ℕ, ((j * T.toNat : ℕ) : WithTop ℤ) = ((j * T : ℤ) : WithTop ℤ) := fun j => withTopInt_natCast_mul_toNat j T hTnn
  have htj : ∀ (j : ℕ) (y : L), d.μ (d.tauRoot ^ j * y) = d.μ y + ((j * T.toNat : ℕ) : WithTop ℤ) := by
    intro j y
    rw [AddValuation.map_mul, AddValuation.map_pow, hT, hjρ, add_comm, withTopInt_nsmul_coe]

  have h64 : ∀ y ∈ ch.A', ∀ w ∈ ch.A', ch.δ y = y * w → μQ y = d.μ y := by
    intro y hy w hw hyw
    refine hQ64 y hy (fun j => ?_)
    induction j with
    | zero => exact ⟨1, ch.A'.one_mem, by simp⟩
    | succ j ih =>
      obtain ⟨c, hc, hcj⟩ := ih
      refine ⟨w * c + ch.δ c, ch.A'.add_mem (ch.A'.mul_mem hw hc) (hδA c hc), ?_⟩
      rw [Function.iterate_succ_apply', hcj, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hyw]; ring
  have hQT0 : μQ T0L = d.μ T0L := h64 T0L (hintK _ hTA) _ hdT0 (by field_simp)
  have hQT1 : μQ T1L = d.μ T1L := h64 T1L hT1LA _ hv hδT1
  set Q : AddValuation K (WithTop ℤ) := μQ.comap (algebraMap K L) with hQdef
  have hQv : ∀ x : K, Q x = μQ (algebraMap K L x) := fun x => rfl
  have hQkK : ∀ c : k, c ≠ 0 → Q (algebraMap k K c) = 0 := by
    intro c hc; rw [hQv, ← IsScalarTower.algebraMap_apply]; exact hQk c hc
  have hQA : ∀ x ∈ ch.A, 0 ≤ Q x := fun x hx => hQpos _ (hintK x hx)

  set P := posValueIdeal ch.A Q hQA with hPdef
  have hR₁A : localizationAt ch.A P ∈ spec ch.A := ⟨P, posValueIdeal_isPrime ch.A Q hQA, rfl⟩
  set R₁ := localizationAt ch.A P with hR₁def
  have hQR₁ : ValuationDominates Q (R₁ : Set K) := valuationDominates_localizationAt_posValueIdeal ch.A Q hQA
  have hR₁χ : R₁ ∈ C.blowupData.pairData.chiNonnegPart₀ := ch.spec_subset hR₁A
  obtain ⟨haI, hacos, hanbl, -⟩ := C.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart
  have hfa : C.blowupData.mergeCentre R₁ = spanIn R₁ (Set.range d.firstGens) := d.firstGens_generate.2 R₁ hR₁A
  have hne : ∃ i, d.firstGens i ≠ 0 := by
    obtain ⟨-, -, Tset, -, ⟨f0, hf0T, hf00⟩, hTset⟩ := (ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hVχv) haI hR₁χ
    by_contra hc; push Not at hc
    have : f0 ∈ C.blowupData.mergeCentre R₁ := by rw [hTset]; exact Submodule.subset_span hf0T
    rw [hfa] at this
    unfold spanIn at this
    rw [SetLike.mem_coe] at this
    have hz : Set.range d.firstGens ⊆ {0} := by rintro _ ⟨i, rfl⟩; exact hc i
    have := Submodule.span_mono hz this
    rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
    exact hf00 this
  obtain ⟨c', hc'nbl, hd, hQc', i₁, hfi0, hmin, -⟩ := exists_centre_on_nbl C.blowupData.pairData.chiNonnegPart₀ C.blowupData.mergeCentre hR₁χ d.firstGens hfa hne Q hQkK hQR₁
  have hc' : c' ∈ C.blowupData.mergeBlowup := by
    have h := hanbl; change normalizedBlowup C.blowupData.pairData.chiNonnegPart₀ C.blowupData.mergeCentre = C.blowupData.mergeBlowup at h; rw [← h]; exact hc'nbl
  have hnv := (ChartProperties.normalizedBlowupChartDescription k).var hVχv haI
  have hprinc : IsPrincipalAt (pullback C.blowupData.pairData.chiNonnegPart₀ C.blowupData.mergeCentre) c' := hnv.2.2.1 c' hc'nbl
  obtain ⟨φ, eh, hφ0, heh0, hφ, heh, hz1, hz2⟩ := exists_chart_generators_at_firstBlowup_point hX hF C ch d.chart_index_eq hR₁A hc' hd hprinc

  obtain ⟨-, hV01v, hOv, -, -, -⟩ := overlap_isVariety_and_over hX hF C.blowupData hc'
  have hc'l : IsLocalSubalgebra c' := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hc'
  have hQc'0 : ∀ x ∈ c', 0 ≤ Q x := fun x hx => (hQc' x hx).1
  have hpP := (ChartProperties.idealSheafAxioms k).pull_idl hVχv (isOpenIn_self hV01v) hOv haI
  have hφc : φ ∈ c' := isCoherentIdeal_subset hV01v hpP.1 hc' (hφ ▸ mem_spanIn_singleton_self c' φ)
  obtain ⟨hN, hIhI, -, -⟩ := C.isDeltaDiffIdeal
  have hehc : eh ∈ c' := isCoherentIdeal_subset hV01v hIhI hc' (heh ▸ mem_spanIn_singleton_self c' eh)
  obtain ⟨hM0, haPI, haPpull, -, -⟩ := C.twistedPowIdeal_spec
  have hpa' : pullback C.blowupData.pairData.chiNonnegPart₀ (C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp) c' = spanIn c' {eh * φ ^ C.twistExp} := by
    rw [haPpull c' hc']
    exact mulIdeal_eq_spanIn_mul_of_principal heh (IdealExtension.powIdeal_eq_spanIn_pow hφ C.twistExp)
  have hfa' : C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp R₁ = spanIn R₁ (Set.range d.secondGens) := d.secondGens_generate.2 R₁ hR₁A
  have hpullf : pullback C.blowupData.pairData.chiNonnegPart₀ C.blowupData.mergeCentre c' = spanIn c' (Set.range d.firstGens) := by
    rw [pull_eq_spanIn hVχv _ hR₁χ hc'l hd, hfa, Seeing.spanIn_spanIn_of_le hd.1]
  have hpullf' : pullback C.blowupData.pairData.chiNonnegPart₀ (C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp) c' = spanIn c' (Set.range d.secondGens) := by
    rw [pull_eq_spanIn hVχv _ hR₁χ hc'l hd, hfa', Seeing.spanIn_spanIn_of_le hd.1]
  have lb : ∀ (S : Set K) (v : WithTop ℤ), (∀ x ∈ S, v ≤ Q x) → ∀ y ∈ spanIn c' S, v ≤ Q y := by
    intro S v hS y hy
    unfold spanIn at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hS x hx
    | zero => simp
    | add x y _ _ hx hy => exact le_trans (le_min hx hy) (AddValuation.map_add Q _ _)
    | smul a x _ hx =>
      show v ≤ Q ((a : K) * x)
      rw [AddValuation.map_mul]; exact le_trans hx (le_add_of_nonneg_left (hQc'0 a a.2))
  have ub : ∀ g : K, ∀ x ∈ spanIn c' {g}, Q g ≤ Q x := by
    intro g x hx
    rw [GluingBlowupData.mem_spanIn_singleton] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    rw [AddValuation.map_mul]; exact le_add_of_nonneg_left (hQc'0 r hr)
  have hQφle : ∀ i, Q φ ≤ Q (d.firstGens i) := by
    intro i
    refine ub φ _ ?_
    rw [← hφ, hpullf]; exact Submodule.subset_span ⟨i, rfl⟩
  have hQφeq : Q (d.firstGens i₁) = Q φ := by
    refine le_antisymm ?_ (hQφle i₁)
    refine lb (Set.range d.firstGens) _ (fun x hx => ?_) φ ?_
    · obtain ⟨i, rfl⟩ := hx; exact hmin i
    · rw [← hpullf, hφ]; exact mem_spanIn_singleton_self c' φ
  have hφ'0 : eh * φ ^ C.twistExp ≠ 0 := mul_ne_zero heh0 (pow_ne_zero _ hφ0)
  have hne' : Nonempty (Fin d.numSecondGens) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have hmem : eh * φ ^ C.twistExp ∈ spanIn c' (Set.range d.secondGens) := by
      rw [← hpullf', hpa']; exact mem_spanIn_singleton_self c' _
    have hr : Set.range d.secondGens = ∅ := Set.range_eq_empty d.secondGens
    rw [hr] at hmem
    unfold spanIn at hmem
    rw [SetLike.mem_coe, Submodule.span_empty, Submodule.mem_bot] at hmem
    exact hφ'0 hmem
  obtain ⟨i'₁, -, hmin'⟩ := Finset.univ.exists_min_image (fun i => Q (d.secondGens i)) Finset.univ_nonempty
  have hQφ'le : ∀ i, Q (eh * φ ^ C.twistExp) ≤ Q (d.secondGens i) := by
    intro i
    refine ub _ _ ?_
    rw [← hpa', hpullf']; exact Submodule.subset_span ⟨i, rfl⟩
  have hQφ'eq : Q (d.secondGens i'₁) = Q (eh * φ ^ C.twistExp) := by
    refine le_antisymm ?_ (hQφ'le i'₁)
    refine lb (Set.range d.secondGens) _ (fun x hx => ?_) _ ?_
    · obtain ⟨i, rfl⟩ := hx; exact hmin' i (Finset.mem_univ _)
    · rw [← hpullf', hpa']; exact mem_spanIn_singleton_self c' _
  obtain ⟨qφ, hqφ⟩ := exists_int_val_eq_of_ne_zero Q hφ0
  obtain ⟨qe, hqe⟩ := exists_int_val_eq_of_ne_zero Q heh0
  obtain ⟨qφ', hqφ'⟩ := exists_int_val_eq_of_ne_zero Q hφ'0
  have hqrel : qφ' = qe + C.twistExp * qφ := by
    have h := hqφ'
    rw [AddValuation.map_mul, AddValuation.map_pow, hqe, hqφ, withTopInt_nsmul_coe, ← WithTop.coe_add] at h
    exact (WithTop.coe_inj.1 h).symm
  have hqe0 : 0 ≤ qe := by have := hQc'0 eh hehc; rw [hqe] at this; exact_mod_cast this

  have hg0 : ch.g ≠ 0 := kummerChart_equationRoot_ne_zero ch
  have hgm : ch.g ^ C.tauMult = algebraMap K L ch.G := d.chart_index_eq ▸ ch.g_pow
  have hlD : ∀ f : K, algebraMap K L (ch.l * D f) = ch.g * ch.δ (algebraMap K L f) := by
    intro f; rw [ch.δ_eq f]; field_simp
  have hNtop : C.deltaDiffMult • (⊤ : WithTop ℤ) = ⊤ := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [hn, succ_nsmul, WithTop.add_top]
  have hmC : 0 < C.tauMult := GluingDivisorData.m_pos C
  have hKV : ∀ (f φ0 : K), φ0 ≠ 0 → algebraMap K L f ∈ ch.A' →
      eh ^ C.tauMult * (ch.l * D f) ^ (C.tauMult * C.deltaDiffMult) / (ch.G ^ C.deltaDiffMult * φ0 ^ (C.tauMult * C.deltaDiffMult)) ∈ c' →
      ∀ (q0 : ℤ), Q φ0 = q0 → ∀ j : ℕ,
        ((C.deltaDiffMult * q0 - qe : ℤ) : WithTop ℤ) ≤ C.deltaDiffMult • d.μ (d.tauRoot ^ j * (⇑ch.δ)^[j + 1] (algebraMap K L f)) := by
    intro f φ0 hφ00 hfA hz q0 hq0 j
    set z := eh ^ C.tauMult * (ch.l * D f) ^ (C.tauMult * C.deltaDiffMult) / (ch.G ^ C.deltaDiffMult * φ0 ^ (C.tauMult * C.deltaDiffMult)) with hzdef
    have hQz : 0 ≤ Q z := hQc'0 _ hz
    have hφL : algebraMap K L φ0 ≠ 0 := (map_ne_zero _).2 hφ00
    have hid : algebraMap K L z * algebraMap K L φ0 ^ (C.tauMult * C.deltaDiffMult) =
        algebraMap K L eh ^ C.tauMult * (ch.δ (algebraMap K L f)) ^ (C.tauMult * C.deltaDiffMult) := by
      rw [hzdef, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hlD, ← hgm]
      field_simp
      ring
    by_cases hδf : ch.δ (algebraMap K L f) = 0
    · have : (⇑ch.δ)^[j + 1] (algebraMap K L f) = 0 := by
        rw [Function.iterate_succ_apply, hδf, derivation_iterate_zero]
      rw [this, mul_zero, AddValuation.map_zero, hNtop]
      exact le_top
    obtain ⟨qd, hqd⟩ := exists_int_val_eq_of_ne_zero μQ hδf
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul] at hid
      have heL : algebraMap K L eh ≠ 0 := (map_ne_zero _).2 heh0
      exact (mul_ne_zero (pow_ne_zero _ heL) (pow_ne_zero _ hδf)) hid.symm
    obtain ⟨qz, hqz⟩ := exists_int_val_eq_of_ne_zero Q hz0
    have hval := congrArg μQ hid
    rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow,
      AddValuation.map_pow, hqd] at hval
    have e1 : μQ (algebraMap K L z) = qz := hqz
    have e2 : μQ (algebraMap K L φ0) = q0 := hq0
    have e3 : μQ (algebraMap K L eh) = qe := hqe
    rw [e1, e2, e3, withTopInt_nsmul_coe, withTopInt_nsmul_coe, withTopInt_nsmul_coe, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj] at hval
    have hqz0 : 0 ≤ qz := by rw [hqz] at hQz; exact_mod_cast hQz
    have hkey : (C.deltaDiffMult : ℤ) * q0 - qe ≤ C.deltaDiffMult * qd := by
      have hm' : (0 : ℤ) < C.tauMult := by exact_mod_cast hmC
      have : (C.tauMult : ℤ) * (C.deltaDiffMult * q0 - qe) ≤ C.tauMult * (C.deltaDiffMult * qd) := by push_cast at hval; nlinarith
      exact le_of_mul_le_mul_left this hm'
    have hle := hQle _ (hδA _ hfA) j
    rw [hqd] at hle
    rw [htj, Function.iterate_succ_apply]
    calc ((C.deltaDiffMult * q0 - qe : ℤ) : WithTop ℤ) ≤ ((C.deltaDiffMult * qd : ℤ) : WithTop ℤ) := WithTop.coe_le_coe.2 hkey
      _ = C.deltaDiffMult • (qd : WithTop ℤ) := (withTopInt_nsmul_coe _ _).symm
      _ ≤ C.deltaDiffMult • (d.μ ((⇑ch.δ)^[j] (ch.δ (algebraMap K L f))) + ((j * T.toNat : ℕ) : WithTop ℤ)) :=
        nsmul_le_nsmul_right hle _

  set F1 := tauBracketGenerators ch.δ d.tauRoot (fun i => algebraMap K L (d.firstGens i)) with hF1
  set F2 := tauBracketGenerators ch.δ d.tauRoot (fun i => algebraMap K L (d.secondGens i)) with hF2
  have hfL : ∀ i, algebraMap K L (d.firstGens i) ∈ ch.A' := fun i => hintK _ (d.firstGens_generate.1 ⟨i, rfl⟩)
  have hfL' : ∀ i, algebraMap K L (d.secondGens i) ∈ ch.A' := fun i => hintK _ (d.secondGens_generate.1 ⟨i, rfl⟩)
  have hfam : ∀ i, d.firstGens i ∈ C.blowupData.mergeCentre R₁ := fun i => by rw [hfa]; exact Submodule.subset_span ⟨i, rfl⟩
  have hfam' : ∀ i, d.secondGens i ∈ C.blowupData.twistedPowIdeal C.deltaDiffIdeal C.twistExp R₁ := fun i => by rw [hfa']; exact Submodule.subset_span ⟨i, rfl⟩
  have h1 : ∀ x ∈ F1, (qφ : WithTop ℤ) ≤ d.μ x := by
    rintro x ⟨j, i, rfl⟩
    rw [htj, ← hqφ]
    exact le_trans (hQφle i) (hQle _ (hfL i) j)
  have h1a : ∃ x ∈ F1, d.μ x = qφ := by
    obtain ⟨j, hj⟩ := hQeq _ (hfL i₁)
    refine ⟨_, mem_tauBracketGenerators ch.δ d.tauRoot _ j i₁, ?_⟩
    rw [htj, ← hj, ← hqφ, ← hQφeq]; rfl
  have h2 : ∀ x ∈ F2, (qφ' : WithTop ℤ) ≤ d.μ x := by
    rintro x ⟨j, i, rfl⟩
    rw [htj, ← hqφ']
    exact le_trans (hQφ'le i) (hQle _ (hfL' i) j)
  have h2a : ∃ x ∈ F2, d.μ x = qφ' := by
    obtain ⟨j, hj⟩ := hQeq _ (hfL' i'₁)
    refine ⟨_, mem_tauBracketGenerators ch.δ d.tauRoot _ j i'₁, ?_⟩
    rw [htj, ← hj, ← hqφ', ← hQφ'eq]; rfl
  have hG1 : ∀ g ∈ F1, ∃ c ∈ ch.A', ∃ w : L, d.tauRoot * ch.δ g = c * d.tauRoot * g + d.tauRoot * w ∧
      ((C.deltaDiffMult * qφ - (qφ' - C.twistExp * qφ) : ℤ) : WithTop ℤ) ≤ C.deltaDiffMult • d.μ w := by
    rintro g ⟨j, i, rfl⟩
    refine ⟨(j : L) * u, ch.A'.mul_mem (ch.A'.natCast_mem j) hu,
      d.tauRoot ^ j * (⇑ch.δ)^[j + 1] (algebraMap K L (d.firstGens i)), ?_, ?_⟩
    · rw [tDerivation_pow_mul ch.δ hδt j, Function.iterate_succ_apply']; ring
    · rw [show qφ' - C.twistExp * qφ = qe by omega]
      exact hKV (d.firstGens i) φ hφ0 (hfL i) (hz1 _ (hfam i)) qφ hqφ j
  have hG2 : ∀ g ∈ F2, ∃ c ∈ ch.A', ∃ w : L, d.tauRoot * ch.δ g = c * d.tauRoot * g + d.tauRoot * w ∧
      ((C.deltaDiffMult * qφ' - (qφ' - C.twistExp * qφ) : ℤ) : WithTop ℤ) ≤ C.deltaDiffMult • d.μ w := by
    rintro g ⟨j, i, rfl⟩
    refine ⟨(j : L) * u, ch.A'.mul_mem (ch.A'.natCast_mem j) hu,
      d.tauRoot ^ j * (⇑ch.δ)^[j + 1] (algebraMap K L (d.secondGens i)), ?_, ?_⟩
    · rw [tDerivation_pow_mul ch.δ hδt j, Function.iterate_succ_apply']; ring
    · rw [show qφ' - C.twistExp * qφ = qe by omega]
      exact hKV (d.secondGens i) (eh * φ ^ C.twistExp) hφ'0 (hfL' i) (hz2 _ (hfam' i)) qφ' hqφ' j

  have hs2 : 0 < T → ((C.tauMult * qφ : ℤ) : WithTop ℤ) ≤ d.μ T1L ∧
      ((C.tauMult * qφ' : ℤ) : WithTop ℤ) ≤ C.twistExp • d.μ T1L := by
    intro hTpos
    have hpos : 0 < Q (ch.T d.tauIndex) := by
      rw [show Q (ch.T d.tauIndex) = d.μ T0L from hQT0, ← htm, AddValuation.map_pow, hT, withTopInt_nsmul_coe]
      exact_mod_cast (mul_pos (by exact_mod_cast hmpos : (0 : ℤ) < ch.m) hTpos)
    obtain ⟨h1', h2'⟩ := valuation_bounds_at_centre_of_firstBlowup hX hF C hR₁χ hc' hd Q hQkK hQc' (d.hτ R₁ hR₁A) (d.boundaryIdeal_eq R₁ hR₁A) hφ heh hpos
    rw [show Q (ch.T d.boundaryIndex) = d.μ T1L from hQT1, hqφ, withTopInt_nsmul_coe] at h1'
    rw [show Q (ch.T d.boundaryIndex) = d.μ T1L from hQT1, hqφ', withTopInt_nsmul_coe] at h2'
    exact ⟨h1', h2'⟩
  have hH : 0 ≤ qφ' - C.twistExp * qφ := by omega
  exact tDerivationStrictBound_of_generatorBounds d.μ ch.δ ch.A' d.nonneg_on_integralClosure hδA d.tauRoot u htA hu hδt T hT T1L (ch.δ T1L / T1L) hT1LA hT1L0 hv hδT1
    C.tauMult C.deltaDiffMult C.twistExp hmC hN F1 F2 qφ qφ' h1 h1a h2 h2a hH hG1 hG2 hs2 e e' hM.1 hM.2.1
    hM.2.2.2.2.1 hM.2.2.2.2.2 Av Apv hAv hApv hlt

end main

theorem tDerivationStrictBoundOnIdeals : TDerivationStrictBoundOnIdeals.{u} := by
  intro k K _ _ _ _ D X W β hX hF G ν R R₀ _ _ _ L _ _ _ _ d e e' hM T Av Apv hT hAv hApv hlt
  exact tDerivationStrictBound_at hX hF G d e e' hM T Av Apv hT hAv hApv hlt

end Foliation.Curves.GlobalStep
