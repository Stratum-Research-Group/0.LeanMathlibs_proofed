import Foliation.Curves.GlobalStep.ThirdBlowupAndItsPoints
import Foliation.Curves.GlobalStep.BlowupAgreesWithOverlap

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section aux
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_union_spanIn (S : Subalgebra k K) (A B : Set K) :
    spanIn S (spanIn S A ∪ spanIn S B) = spanIn S (A ∪ B) := by
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_span, Submodule.span_span]

theorem spanIn_union_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A B : Set K) :
    spanIn S (spanIn R A ∪ spanIn R B) = spanIn S (A ∪ B) := by
  have e1 : Submodule.span S ((Submodule.span R A : Submodule R K) : Set K) = Submodule.span S A :=
    SetLike.coe_injective (Seeing.spanIn_spanIn_of_le h A)
  have e2 : Submodule.span S ((Submodule.span R B : Submodule R K) : Set K) = Submodule.span S B :=
    SetLike.coe_injective (Seeing.spanIn_spanIn_of_le h B)
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, e1, e2]

theorem spanIn_pair_eq_of_div_mem {S : Subalgebra k K} {x y : K} (hy : y ≠ 0) (hxy : x / y ∈ S) :
    spanIn S ({x} ∪ {y}) = spanIn S {y} := by
  apply Set.Subset.antisymm
  · unfold spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro z (hz | hz)
    · rw [Set.mem_singleton_iff.1 hz, SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨x / y, hxy⟩, by show x / y * y = x; field_simp⟩
    · rw [Set.mem_singleton_iff.1 hz]; exact Submodule.subset_span rfl
  · unfold spanIn
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono Set.subset_union_right

end aux

section ident
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem primeDivisor_mem_thirdBlowup (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingSecondBlowupData D X W β) {R R₀ R1 : Subalgebra k K}
    (hRS : R ∈ G.secondBlowupGlued) (hR₀ : R₀ ∈ G.pairData.chiNonnegPart₀ ∩ G.pairData.psiGePart 2) (hR1 : R1 ∈ G.mergeBlowup) (hd1 : Dominates R1 R₀)
    (hdR : Dominates R R1) {T e : K} (hT : G.divisorData.Iτ R₀ = spanIn R₀ {T}) (he : G.divisorData.deltaDiffIdeal R1 = spanIn R1 {e})
    (hin : T ^ G.divisorData.deltaDiffMult / e ^ G.divisorData.tauMult ∈ R) (hnot : e ^ G.divisorData.tauMult / T ^ G.divisorData.deltaDiffMult ∉ R) : R ∈ thirdBlowup G.divisorData := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  set C := G.divisorData with hCdef
  obtain ⟨hVχv, hV01v, hOv, hV01W, hV₀v, hVχW⟩ := overlap_isVariety_and_over hX hF C.blowupData hR1
  obtain ⟨hJI, hV3v, hO3, -, -, -⟩ := thirdBlowup_properties hX hF C hR1
  have hSig0 : G.secondBlowupGlued = normalizedBlowup G.centreBlowup G.secondBlowupCentre := GluingDivisorData.sig0_eq_nbl_secondBlowupCentre hX hF G.divisorData bracketPushforwardIntegralClosureBound G.secondMult
  have hR₀' : R₀ ∈ C.blowupData.pairData.chiOrPsiLeOnePart := Or.inl hR₀.1
  have hV₀'v : IsNormalVariety C.blowupData.pairData.chiOrPsiLeOnePart := GluingDivisorData.isVariety_V₀' hX hF C ⟨R₀, hR₀'⟩
  have hSv : IsNormalVariety C.centreBlowup := GluingDivisorData.isVariety_Sig' hX hF C ⟨R₀, hR₀'⟩
  have hc3I : IsCoherentIdeal C.centreBlowup (C.secondBlowupCentre G.secondMult) := GluingDivisorData.isCoherentIdeal_secondBlowupCentre hX hF C bracketPushforwardIntegralClosureBound G.secondMult
  have hS0v : IsNormalVariety (normalizedBlowup C.centreBlowup (C.secondBlowupCentre G.secondMult)) := ((ChartProperties.normalizedBlowupChartDescription k).var hSv hc3I).1
  have hRn : R ∈ normalizedBlowup C.centreBlowup (C.secondBlowupCentre G.secondMult) := (show G.secondBlowupGlued = normalizedBlowup C.centreBlowup (C.secondBlowupCentre G.secondMult) from hSig0) ▸ hRS
  have hRpt : IsPoint R := Seeing.isPoint_of_mem_isVariety hS0v hRn
  obtain ⟨hRl, hRnorm, -⟩ := hb.pt hRpt
  have hR1l : IsLocalSubalgebra R1 := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR1
  have hR₀V : R₀ ∈ C.blowupData.pairData.structureSpace₀ := GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR₀.1
  obtain ⟨hN, hIhI, -, -⟩ := C.isDeltaDiffIdeal
  have hm := GluingDivisorData.m_pos C
  have hT0 : T ≠ 0 := coherentIdeal_generator_ne_zero hV₀v (GluingDivisorData.isCoherentIdeal_Iτ C) hR₀V hT
  have he0 : e ≠ 0 := coherentIdeal_generator_ne_zero hV01v hIhI hR1 he
  have hTR₀ : T ∈ R₀ := ((ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV₀v) (GluingDivisorData.isCoherentIdeal_Iτ C) hR₀V).1
    (hT ▸ mem_spanIn_singleton_self R₀ T)

  have hJ3 : thirdBlowupCentre C R1 = spanIn R1 ({T ^ C.deltaDiffMult} ∪ {e ^ C.tauMult}) := by
    show spanIn R1 (pullback C.blowupData.pairData.chiNonnegPart₀ (powIdeal C.Iτ C.deltaDiffMult) R1 ∪ powIdeal C.deltaDiffIdeal C.tauMult R1) = _
    have h1 : pullback C.blowupData.pairData.chiNonnegPart₀ (powIdeal C.Iτ C.deltaDiffMult) R1 = spanIn R1 {T ^ C.deltaDiffMult} := by
      rw [pull_eq_spanIn hVχv _ hR₀.1 hR1l hd1, IdealExtension.powIdeal_eq_spanIn_pow hT C.deltaDiffMult, Seeing.spanIn_spanIn_of_le hd1.1]
    rw [h1, IdealExtension.powIdeal_eq_spanIn_pow he C.tauMult, spanIn_union_spanIn]
  have hJ3S : ∀ S : Subalgebra k K, R1 ≤ S → spanIn S (thirdBlowupCentre C R1) = spanIn S ({T ^ C.deltaDiffMult} ∪ {e ^ C.tauMult}) := by
    intro S hS; rw [hJ3, Seeing.spanIn_spanIn_of_le hS]

  obtain ⟨R3, hR3, hdR3⟩ := (ChartProperties.normalizedBlowupChartDescription k).up hV01v hJI hR1 hRl hRnorm hdR
    ⟨e ^ C.tauMult, by rw [hJ3S R hdR.1]; exact spanIn_pair_eq_of_div_mem (pow_ne_zero _ he0) hin⟩
  obtain ⟨R1', hR1', hd31'⟩ := hO3 R3 hR3
  have h11 : R1' = R1 := (ChartProperties.normalVarietyProperties k).dom_eq hV01v hR1' hR1 hRl (Seeing.dominates_trans hdR3 hd31') hdR
  subst h11
  have hR3pt : IsPoint R3 := Seeing.isPoint_of_mem_isVariety hV3v hR3
  obtain ⟨hR3l, hR3n, -⟩ := hb.pt hR3pt

  have hpr3 := ((ChartProperties.normalizedBlowupChartDescription k).var hV01v hJI).2.2.1 R3 hR3
  obtain ⟨g3, hg3⟩ := hpr3
  have hpJ3 : pullback C.blowupData.mergeBlowup (thirdBlowupCentre C) R3 = spanIn R3 ({T ^ C.deltaDiffMult} ∪ {e ^ C.tauMult}) := by
    rw [pull_eq_spanIn hV01v _ hR1' hR3l hd31', hJ3S R3 hd31'.1]
  have hg30 : g3 ≠ 0 := by
    rintro rfl
    have hx : e ^ C.tauMult ∈ spanIn R3 ({T ^ C.deltaDiffMult} ∪ {e ^ C.tauMult}) := Submodule.subset_span (Or.inr rfl)
    rw [← hpJ3, hg3] at hx
    unfold spanIn at hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
    obtain ⟨a, ha⟩ := hx
    rw [smul_zero] at ha
    exact pow_ne_zero _ he0 ha.symm
  obtain ⟨t3, ht3, -, ht3s⟩ := hb.gen_of_princ hR3l hg30 (hpJ3.symm.trans hg3)
  have heff3 : T ^ C.deltaDiffMult / e ^ C.tauMult ∈ R3 := by
    rcases ht3 with ht | ht
    · exfalso
      rw [Set.mem_singleton_iff.1 ht] at ht3s
      have hx : e ^ C.tauMult ∈ spanIn R3 ({T ^ C.deltaDiffMult} ∪ {e ^ C.tauMult}) := Submodule.subset_span (Or.inr rfl)
      rw [ht3s] at hx
      unfold spanIn at hx
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
      obtain ⟨a, ha⟩ := hx
      apply hnot
      have : e ^ C.tauMult / T ^ C.deltaDiffMult = (a : K) := by
        rw [← ha]; show (a : K) * T ^ C.deltaDiffMult / T ^ C.deltaDiffMult = a; field_simp
      rw [this]; exact hdR3.1 a.2
    · rw [Set.mem_singleton_iff.1 ht] at ht3s
      have hx : T ^ C.deltaDiffMult ∈ spanIn R3 ({T ^ C.deltaDiffMult} ∪ {e ^ C.tauMult}) := Submodule.subset_span (Or.inl rfl)
      rw [ht3s] at hx
      unfold spanIn at hx
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
      obtain ⟨a, ha⟩ := hx
      have : T ^ C.deltaDiffMult / e ^ C.tauMult = (a : K) := by
        rw [← ha]; show (a : K) * e ^ C.tauMult / e ^ C.tauMult = a; field_simp
      rw [this]; exact a.2
  have heffP : ∀ T' e' : K, C.Iτ R₀ = spanIn R₀ {T'} → C.deltaDiffIdeal R1' = spanIn R1' {e'} →
      T' ^ C.deltaDiffMult / e' ^ C.tauMult ∈ R3 := by
    intro T' e' hT' he'
    have hu1 : IsUnitIn R₀ (T' / T) := GluingBlowupData.isUnitIn_div_of_spanIn_eq hT0 (hT'.symm.trans hT)
    have hu2 : IsUnitIn R1' (e / e') := by
      have he'0 : e' ≠ 0 := coherentIdeal_generator_ne_zero hV01v hIhI hR1' he'
      exact GluingBlowupData.isUnitIn_div_of_spanIn_eq he'0 (he.symm.trans he')
    have hT'0 : T' ≠ 0 := by intro h; apply hu1.2.1; rw [h, zero_div]
    have he'0 : e' ≠ 0 := coherentIdeal_generator_ne_zero hV01v hIhI hR1' he'
    have : T' ^ C.deltaDiffMult / e' ^ C.tauMult = T ^ C.deltaDiffMult / e ^ C.tauMult * (T' / T) ^ C.deltaDiffMult * (e / e') ^ C.tauMult := by
      rw [div_pow, div_pow]; field_simp
    rw [this]
    exact R3.mul_mem (R3.mul_mem heff3 (R3.pow_mem ((Seeing.dominates_trans hd31' hd1).1 hu1.1) _))
      (R3.pow_mem (hd31'.1 hu2.1) _)
  obtain ⟨φ, hφ0, -, hall⟩ := idealsPrincipal_at_thirdBlowup_point hX hF C hR₀ hR1' hd1 hR3 hd31' heffP
  obtain ⟨-, hc₁, hc₂⟩ := hall e he
  have hd30 : Dominates R3 R₀ := Seeing.dominates_trans hd31' hd1
  have hdd : ∃ S ∈ C.blowupData.pairData.chiNonnegPart₀, Dominates R3 S := ⟨R₀, hR₀.1, hd30⟩

  have hPI := GluingDivisorData.isCoherentIdeal_mulIdeal_extendByUnitIdeal_firstCentreIdeal_secondCentreIdeal hX hF C
  have hext : ∀ c : IdealSheaf k K, extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ c R₀ = c R₀ := fun c => if_pos hR₀.1
  have hPR₀ : mulIdeal (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.firstCentreIdeal) (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.secondCentreIdeal) R₀ = mulIdeal C.firstCentreIdeal C.secondCentreIdeal R₀ := by
    unfold mulIdeal; rw [hext, hext]
  have hpP : spanIn R3 (mulIdeal C.firstCentreIdeal C.secondCentreIdeal R₀) = spanIn R3 {φ ^ C.tauMult * (e * φ ^ C.twistExp) ^ C.tauMult} := by
    rw [← pull_eq_spanIn hVχv _ hR₀.1 hR3l hd30, ((ChartProperties.idealSheafAxioms k).pull_ops (I := C.firstCentreIdeal) (J := C.secondCentreIdeal) hVχv hR3l hdd).1,
      mulIdeal_eq_spanIn_mul_of_principal hc₁ hc₂]
  obtain ⟨RS, hRS', hdRS⟩ := (ChartProperties.normalizedBlowupChartDescription k).up hV₀'v hPI hR₀' hR3l hR3n hd30
    ⟨_, by rw [hPR₀]; exact hpP⟩
  obtain ⟨R₀', hR₀'', hdS0⟩ := exists_dominated_of_mem_nbl hRS'
  have h00 : R₀' = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hV₀'v hR₀'' hR₀' hR3l (Seeing.dominates_trans hdRS hdS0) hd30
  subst h00
  have hRSl : IsLocalSubalgebra RS := Seeing.isLocalSubalgebra_of_mem_isVariety hSv hRS'

  have hgP : φ ^ C.tauMult * (e * φ ^ C.twistExp) ^ C.tauMult ≠ 0 := mul_ne_zero (pow_ne_zero _ hφ0)
    (pow_ne_zero _ (mul_ne_zero he0 (pow_ne_zero _ hφ0)))
  obtain ⟨gS, hgS⟩ := ((ChartProperties.normalizedBlowupChartDescription k).var hV₀'v hPI).2.2.1 RS hRS'
  have hgS0 : gS ≠ 0 := coherentIdeal_generator_ne_zero hSv ((ChartProperties.idealSheafAxioms k).pull_idl hV₀'v (isOpenIn_self hSv)
    ((ChartProperties.normalizedBlowupChartDescription k).var hV₀'v hPI).2.1.1 hPI).1 hRS' hgS
  have hpS : Submodule.span RS (mulIdeal (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.firstCentreIdeal) (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.secondCentreIdeal) R₀') =
      Submodule.span RS {gS} := by
    apply SetLike.coe_injective
    change spanIn RS _ = spanIn RS _
    rw [← pull_eq_spanIn hV₀'v _ hR₀'' hRSl hdS0]; exact hgS
  obtain ⟨⟨a₁, ha₁0, ha₁⟩, ⟨a₂, ha₂0, ha₂⟩⟩ := principal_factors_of_principal_mulIdeal hRSl hdS0.1 _ _ hgS0 hpS
  have hS1 : pullback C.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.firstCentreIdeal) RS = spanIn RS {a₁} := by
    rw [pull_eq_spanIn hV₀'v _ hR₀'' hRSl hdS0]; exact congrArg (fun P : Submodule RS K => (P : Set K)) ha₁
  have hS2 : pullback C.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ C.secondCentreIdeal) RS = spanIn RS {a₂} := by
    rw [pull_eq_spanIn hV₀'v _ hR₀'' hRSl hdS0]; exact congrArg (fun P : Submodule RS K => (P : Set K)) ha₂

  have hto3 : ∀ (c : IdealSheaf k K) (a g : K), pullback C.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ c) RS = spanIn RS {a} →
      pullback C.blowupData.pairData.chiNonnegPart₀ c R3 = spanIn R3 {g} → spanIn R3 {a} = spanIn R3 {g} := by
    intro c a g ha hg
    rw [← Seeing.spanIn_spanIn_of_le hdRS.1 {a}, ← ha, pull_eq_spanIn hV₀'v _ hR₀'' hRSl hdS0, Seeing.spanIn_spanIn_of_le hdRS.1, hext,
      ← pull_eq_spanIn hVχv _ hR₀.1 hR3l hd30, hg]
  have hu1 : IsUnitIn R3 (a₁ / φ ^ C.tauMult) := GluingBlowupData.isUnitIn_div_of_spanIn_eq (pow_ne_zero _ hφ0) (hto3 _ _ _ hS1 hc₁)
  have hu2 : IsUnitIn R3 (a₂ / (e * φ ^ C.twistExp) ^ C.tauMult) :=
    GluingBlowupData.isUnitIn_div_of_spanIn_eq (pow_ne_zero _ (mul_ne_zero he0 (pow_ne_zero _ hφ0))) (hto3 _ _ _ hS2 hc₂)

  obtain ⟨hm'0, q, hq⟩ := G.isSecondBlowupMultiple
  have hq1 : G.secondMult / (C.tauMult * C.deltaDiffMult) = q := by rw [hq, Nat.mul_div_cancel_left _ (Nat.mul_pos hm hN)]
  have hq3 : G.secondMult / C.tauMult = C.deltaDiffMult * q := by rw [hq, mul_assoc, Nat.mul_div_cancel_left _ hm]
  have hOmH : C.defectIdeal G.secondMult RS = spanIn RS {(a₂ / a₁ ^ C.twistExp) ^ q} := by
    rw [GluingDivisorData.defectIdeal_eq_spanIn C G.secondMult ha₁0 hS1 hS2, hq1]
  have hOτ : C.tauPowIdeal G.secondMult RS = spanIn RS {T ^ (C.deltaDiffMult * q)} := by
    show pullback C.blowupData.pairData.structureSpace₀ (powIdeal C.Iτ (G.secondMult / C.tauMult)) RS = _
    rw [pull_eq_spanIn hV₀v _ hR₀V hRSl hdS0, IdealExtension.powIdeal_eq_spanIn_pow hT, Seeing.spanIn_spanIn_of_le hdS0.1, hq3]
  have hkey : (a₂ / a₁ ^ C.twistExp) ^ q = (e ^ C.tauMult) ^ q *
      ((a₂ / (e * φ ^ C.twistExp) ^ C.tauMult) * ((a₁ / φ ^ C.tauMult)⁻¹) ^ C.twistExp) ^ q := by
    have hφm : (φ ^ C.tauMult) ^ C.twistExp = (φ ^ C.twistExp) ^ C.tauMult := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [← mul_pow]; congr 1
    rw [inv_div, div_pow (φ ^ C.tauMult), hφm, mul_pow]
    field_simp
  have hunit : IsUnitIn R3 ((a₂ / (e * φ ^ C.twistExp) ^ C.tauMult) * ((a₁ / φ ^ C.tauMult)⁻¹) ^ C.twistExp) :=
    GluingBlowupData.isUnitIn_mul hu2 (GluingBlowupData.isUnitIn_pow (GluingBlowupData.isUnitIn_inv hu1) C.twistExp)
  have hc3R3 : spanIn R3 (C.secondBlowupCentre G.secondMult RS) = spanIn R3 {(e ^ C.tauMult) ^ q} := by
    show spanIn R3 (spanIn RS (C.tauPowIdeal G.secondMult RS ∪ C.defectIdeal G.secondMult RS)) = _
    rw [Seeing.spanIn_spanIn_of_le hdRS.1, hOτ, hOmH, spanIn_union_spanIn_of_le hdRS.1]
    apply Set.Subset.antisymm
    · unfold spanIn
      rw [SetLike.coe_subset_coe, Submodule.span_le]
      rintro z (hz | hz)
      · rw [Set.mem_singleton_iff.1 hz, SetLike.mem_coe, Submodule.mem_span_singleton]
        refine ⟨⟨(T ^ C.deltaDiffMult / e ^ C.tauMult) ^ q, R3.pow_mem heff3 q⟩, ?_⟩
        show (T ^ C.deltaDiffMult / e ^ C.tauMult) ^ q * (e ^ C.tauMult) ^ q = T ^ (C.deltaDiffMult * q)
        rw [← mul_pow, div_mul_cancel₀ _ (pow_ne_zero _ he0), pow_mul]
      · rw [Set.mem_singleton_iff.1 hz, SetLike.mem_coe, Submodule.mem_span_singleton, hkey]
        exact ⟨⟨_, R3.pow_mem hunit.1 q⟩, by show _ * _ = _; ring⟩
    · unfold spanIn
      rw [SetLike.coe_subset_coe, Submodule.span_le]
      rintro z hz
      rw [Set.mem_singleton_iff.1 hz, SetLike.mem_coe]
      have hmem : (a₂ / a₁ ^ C.twistExp) ^ q ∈ Submodule.span R3 ({T ^ (C.deltaDiffMult * q)} ∪ {(a₂ / a₁ ^ C.twistExp) ^ q}) :=
        Submodule.subset_span (Or.inr rfl)
      have hinv : ((a₂ / (e * φ ^ C.twistExp) ^ C.tauMult) * ((a₁ / φ ^ C.tauMult)⁻¹) ^ C.twistExp)⁻¹ ^ q ∈ R3 := R3.pow_mem hunit.2.2 q
      have hmem2 := Submodule.smul_mem _ (⟨_, hinv⟩ : R3) hmem
      rw [Subalgebra.smul_def] at hmem2
      have heq : ((a₂ / (e * φ ^ C.twistExp) ^ C.tauMult) * ((a₁ / φ ^ C.tauMult)⁻¹) ^ C.twistExp)⁻¹ ^ q * (a₂ / a₁ ^ C.twistExp) ^ q =
          (e ^ C.tauMult) ^ q := by
        rw [hkey, ← mul_assoc, mul_comm _ ((e ^ C.tauMult) ^ q), mul_assoc, ← mul_pow, inv_mul_cancel₀ hunit.2.1,
          one_pow, mul_one]
      rw [← heq]; exact hmem2

  obtain ⟨RR, hRR, hdRR⟩ := (ChartProperties.normalizedBlowupChartDescription k).up hSv hc3I hRS' hR3l hR3n hdRS ⟨_, hc3R3⟩
  have hRRe : RR = R := (ChartProperties.normalVarietyProperties k).dom_eq hS0v hRR hRn hRl (Seeing.dominates_trans hdR3 hdRR) (Seeing.dominates_refl R)
  subst hRRe
  have hEq : R3 = RR := le_antisymm hdR3.1 hdRR.1
  rw [← hEq]; exact hR3

end ident

end Foliation.Curves.GlobalStep
