import Foliation.Curves.GlobalStep.PrimeDivisorIsPointOfThirdBlowup
import Foliation.Curves.GlobalStep.LeastValueBoundsOfTauIdeals
import Foliation.Curves.GlobalStep.PhiUnderFiniteExtension
import Foliation.Curves.GlobalStep.DivisorialValuationTranscendenceData
import Foliation.Curves.GlobalStep.DivisorialOrdersAndGenerators
import Foliation.Curves.GlobalStep.KummerStepLemmas
import Foliation.Curves.GlobalStep.SeeingFunctions

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section helpers
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem withTopInt_nsmul_coe' (N : ℕ) (a : ℤ) : N • (a : WithTop ℤ) = ((N * a : ℤ) : WithTop ℤ) := by
  rw [← WithTop.coe_nsmul, nsmul_eq_mul]

theorem withTopInt_nsmul_top {N : ℕ} (h : 0 < N) : N • (⊤ : WithTop ℤ) = ⊤ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [succ_nsmul]; exact WithTop.add_top _

theorem valuation_div_eq_sub (ν : AddValuation K (WithTop ℤ)) {x y : K} (hy : y ≠ 0) {a b : ℤ} (ha : ν x = a) (hb : ν y = b) :
    ν (x / y) = ((a - b : ℤ) : WithTop ℤ) := by
  obtain ⟨n, hn, hi⟩ := addValuation_inv_eq_neg ν hy
  rw [hb] at hn
  have : n = b := (WithTop.coe_inj.1 hn).symm
  rw [div_eq_mul_inv, AddValuation.map_mul, ha, hi, this, ← WithTop.coe_add]
  congr 1

theorem valuation_mul_eq_add (ν : AddValuation K (WithTop ℤ)) {x y : K} {a b : ℤ} (ha : ν x = a) (hb : ν y = b) :
    ν (x * y) = ((a + b : ℤ) : WithTop ℤ) := by
  rw [AddValuation.map_mul, ha, hb, ← WithTop.coe_add]

theorem valuation_pow_eq_mul (ν : AddValuation K (WithTop ℤ)) {x : K} {a : ℤ} (ha : ν x = a) (n : ℕ) :
    ν (x ^ n) = ((n * a : ℤ) : WithTop ℤ) := by
  rw [AddValuation.map_pow, ha, withTopInt_nsmul_coe']

theorem valuation_eq_zero_of_isUnitIn' {ν : AddValuation K (WithTop ℤ)} {R : Subalgebra k K} (h : ValuationDominates ν (R : Set K)) {u : K}
    (hu : IsUnitIn R u) : ν u = 0 := by
  obtain ⟨hu1, hu0, hu2⟩ := hu
  have a := (h u hu1).1
  have b := (h _ hu2).1
  obtain ⟨n, hn, hi⟩ := addValuation_inv_eq_neg ν hu0
  rw [hn] at a; rw [hi] at b
  have h1 : (0 : ℤ) ≤ n := by exact_mod_cast a
  have h2 : (0 : ℤ) ≤ -n := by exact_mod_cast b
  have : n = 0 := by omega
  rw [hn, this]; rfl

theorem valuation_le_of_mem_spanIn_singleton' {ν : AddValuation K (WithTop ℤ)} {R : Subalgebra k K} (h : ValuationDominates ν (R : Set K)) {y x : K}
    (hx : x ∈ spanIn R {y}) : ν y ≤ ν x := by
  unfold spanIn at hx
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
  obtain ⟨a, rfl⟩ := hx
  show ν y ≤ ν ((a : K) * y)
  rw [AddValuation.map_mul]
  exact le_add_of_nonneg_left (h _ a.2).1

theorem exists_valuation_le_of_mem_spanIn' {ν : AddValuation K (WithTop ℤ)} {R : Subalgebra k K} (h : ValuationDominates ν (R : Set K)) {r : ℕ}
    (f : Fin r → K) {x : K} (hx0 : x ≠ 0) (hx : x ∈ spanIn R (Set.range f)) : ∃ i, ν (f i) ≤ ν x := by
  by_contra hne
  push_neg at hne
  have hxt : ν x ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact hx0
  have key : ∀ y ∈ Submodule.span R (Set.range f), ν x < ν y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hne i
    | zero => rw [AddValuation.map_zero]; exact lt_top_iff_ne_top.2 hxt
    | add y z _ _ hy hz => exact lt_of_lt_of_le (lt_min hy hz) (AddValuation.map_add ν _ _)
    | smul a y _ hy =>
      show ν x < ν ((a : K) * y)
      rw [AddValuation.map_mul]
      exact lt_of_lt_of_le hy (le_add_of_nonneg_left (h _ a.2).1)
  exact lt_irrefl _ (key x hx)

theorem add_le_of_nsmul_add_le_nsmul {m₀ : ℕ} (hm : 0 < m₀) {x y : WithTop ℤ} (hx : x ≠ ⊤) (a : ℤ)
    (h : m₀ • x + ((m₀ * a : ℤ) : WithTop ℤ) ≤ m₀ • y) : x + (a : WithTop ℤ) ≤ y := by
  by_cases hy : y = ⊤
  · rw [hy]; exact le_top
  obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.1 hy
  rw [withTopInt_nsmul_coe', withTopInt_nsmul_coe', ← WithTop.coe_add, WithTop.coe_le_coe] at h
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  have hm' : (0 : ℤ) < m₀ := by exact_mod_cast hm
  have : (m₀ : ℤ) * (c + a) ≤ m₀ * b := by linarith
  exact le_of_mul_le_mul_left this hm'

end helpers

section fd
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem finiteDimensional_kummerChart (ch : KummerChart D X W V L) : FiniteDimensional K L := by
  have hint : ∀ x ∈ insert ch.g (Set.range ch.t), IsIntegral K x := by
    rintro x (rfl | ⟨i, rfl⟩)
    · exact IsIntegral.of_pow ch.m_pos (by rw [ch.g_pow]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow ch.m_pos (by rw [ch.t_pow i]; exact isIntegral_algebraMap)
  have hfin : (insert ch.g (Set.range ch.t)).Finite := (Set.finite_range _).insert _
  haveI := hfin.to_subtype
  have h := IntermediateField.finiteDimensional_adjoin (K := K) hint
  rw [ch.adjoin_eq_top] at h
  exact (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv.finiteDimensional

end fd

section vle
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem one_mem_tauIdeal_of_le_two (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β) {R : Subalgebra k K}
    (hR : R ∈ G.blowupData.pairData.psiLePart 2) : (1 : K) ∈ G.Iτ R := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨-, -, -, hIτ, -, hcτ, hwτ, -⟩ := G.isTauAndBIdeals
  refine GluingDivisorData.one_mem_of_negLogIdealNorm_eq_zero (GluingDivisorData.isVariety_base hX hF) hF.2.1 (GluingDivisorData.isFrameBlowupModel_normalizedBlowup₀ hX hF G.blowupData.pairData) (GluingDivisorData.isOpenIn_structureSpace₀ G.blowupData.pairData) hIτ hcτ
    (GluingDivisorData.vle_subset_structureSpace₀ G.blowupData.pairData 2 hR) (fun w hc => ?_)
  rw [hwτ w ⟨R, GluingDivisorData.vle_subset_structureSpace₀ G.blowupData.pairData 2 hR, hc⟩]
  have h := GluingDivisorData.ψ_le_of_centre_mem_Vle hX hF G.blowupData.pairData two_mem_psiThresholds hR w hc
  have h' : G.blowupData.pairData.ψ w ≤ 2 := by exact_mod_cast h
  rw [max_eq_left (by linarith), mul_zero, mul_zero]

end vle

section main

theorem derivationOrderLowerBoundAtPrimeDivisor' : DerivationOrderLowerBoundAtPrimeDivisor.{u} := by
  intro k K _ _ _ _ D X W β hX hF G ν R R₀ hcfg hE hν L _ _ _ _ d e e' hMins T Av Apv hT hAv hApv hlt hstrict
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  classical
  obtain ⟨hRS, -, hRZ, hR₀χ, hdR0⟩ := hcfg

  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  obtain ⟨hW₀v, -⟩ := isFrameBlowupModel_isVariety_modif hWv (⟨_, G.divisorData.blowupData.pairData.isFrameSupportedIdeal_isStructure₀.1, rfl⟩ : IsFrameBlowupModel W β G.divisorData.blowupData.pairData.normalizedBlowup₀)
  have hW₀M : IsPrincipalizingBlowupModel D X G.divisorData.blowupData.pairData.normalizedBlowup₀ := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ G.divisorData.blowupData.pairData.isFrameSupportedIdeal_isStructure₀.1).1.1
  have hVχo : IsOpenSubspace G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.blowupData.pairData.normalizedBlowup₀ := GluingDivisorData.isOpenIn_chiNonnegPart₀ hX hF G.divisorData.blowupData.pairData
  have hVχv : IsNormalVariety G.divisorData.blowupData.pairData.chiNonnegPart₀ := (ChartProperties.normalVarietyProperties k).openVar K _ _ hW₀v hVχo ⟨R₀, hR₀χ⟩
  have hR₀V : R₀ ∈ G.divisorData.blowupData.pairData.structureSpace₀ := GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR₀χ
  have hV₀v : IsNormalVariety G.divisorData.blowupData.pairData.structureSpace₀ := (ChartProperties.normalVarietyProperties k).openVar K _ _ hW₀v (GluingDivisorData.isOpenIn_structureSpace₀ G.divisorData.blowupData.pairData) ⟨R₀, hR₀V⟩
  have hSig0 : G.secondBlowupGlued = normalizedBlowup G.centreBlowup G.secondBlowupCentre := GluingDivisorData.sig0_eq_nbl_secondBlowupCentre hX hF G.divisorData bracketPushforwardIntegralClosureBound G.secondMult
  have hSv : IsNormalVariety G.divisorData.centreBlowup := GluingDivisorData.isVariety_Sig' hX hF G.divisorData ⟨R₀, Or.inl hR₀χ⟩
  have hc3I : IsCoherentIdeal G.divisorData.centreBlowup (G.divisorData.secondBlowupCentre G.secondMult) := GluingDivisorData.isCoherentIdeal_secondBlowupCentre hX hF G.divisorData bracketPushforwardIntegralClosureBound G.secondMult
  have hS0v : IsNormalVariety (normalizedBlowup G.divisorData.centreBlowup (G.divisorData.secondBlowupCentre G.secondMult)) := ((ChartProperties.normalizedBlowupChartDescription k).var hSv hc3I).1
  have hRn : R ∈ normalizedBlowup G.divisorData.centreBlowup (G.divisorData.secondBlowupCentre G.secondMult) := (show G.secondBlowupGlued = normalizedBlowup G.divisorData.centreBlowup (G.divisorData.secondBlowupCentre G.secondMult) from hSig0) ▸ hRS
  obtain ⟨hRl, -, -⟩ := hb.pt (Seeing.isPoint_of_mem_isVariety hS0v hRn)

  have hWJ : IsNormalVariety (normalizedBlowup W G.secondModelIdeal) := Seeing.isVariety_of_isPrincipalizingBlowupModel hX (isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal hX hF G.secondBlowupOpenInModel.1)
  have hdivν : IsDivisorial k ν := isDivisorial_normalisedVal_of_isPrimeDivisorPoint hWJ hE hν
  have hk : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0 := hdivν.1
  have hmemR : ∀ x : K, x ∈ R ↔ 0 ≤ ν x := fun x => by
    rw [← SetLike.mem_coe, ← hν.1]; rfl

  obtain ⟨haI, hacos, hanbl, -⟩ := G.divisorData.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart
  have hV01eq : G.divisorData.blowupData.mergeBlowup = normalizedBlowup G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.blowupData.mergeCentre := hanbl.symm
  have hnv := (ChartProperties.normalizedBlowupChartDescription k).var hVχv haI
  have hOeq : nonnegSubalgebraOfAddValuation ν hk = R := by
    ext x; exact (hmemR x).symm
  obtain ⟨R1, hR1n, hdO⟩ := hnv.2.1.2 (nonnegSubalgebraOfAddValuation ν hk) (mem_or_inv_mem_nonnegSubalgebraOfAddValuation ν hk)
    ⟨R₀, hR₀χ, nonnegSubalgebraOfAddValuation_dominates ν hk (valuationDominates_of_dominates'' hν hdR0)⟩
  rw [hOeq] at hdO
  have hR1 : R1 ∈ G.divisorData.blowupData.mergeBlowup := hV01eq ▸ hR1n
  obtain ⟨R₀', hR₀', hd1'⟩ := hnv.2.1.1 R1 hR1n
  have h00 : R₀' = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hVχv hR₀' hR₀χ hRl (Seeing.dominates_trans hdO hd1') hdR0
  have hd1 : Dominates R1 R₀ := h00 ▸ hd1'
  have hνR1 : ValuationDominates ν (R1 : Set K) := valuationDominates_of_dominates'' hν hdO
  have hνR₀ : ValuationDominates ν (R₀ : Set K) := valuationDominates_of_dominates'' hν hdR0
  obtain ⟨-, hV01v, -, -, -, -⟩ := overlap_isVariety_and_over hX hF G.divisorData.blowupData hR1

  obtain ⟨φa, hφa⟩ := hnv.2.2.1 R1 hR1n
  have hpaI := ((ChartProperties.idealSheafAxioms k).pull_idl hVχv (isOpenIn_self hV01v) (fun S hS => by
    have := hS; rw [hV01eq] at this; exact hnv.2.1.1 S this) haI).1
  have hφa0 : φa ≠ 0 := coherentIdeal_generator_ne_zero hV01v hpaI hR1 hφa
  obtain ⟨hN, hIhI, -, hD3pt⟩ := G.divisorData.isDeltaDiffIdeal
  obtain ⟨e₁, he₁, hunit⟩ := hD3pt R1 hR1
  have he₁0 : e₁ ≠ 0 := coherentIdeal_generator_ne_zero hV01v hIhI hR1 he₁
  have he₁R : e₁ ∈ R1 := ((ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV01v) hIhI hR1).1 (he₁ ▸ mem_spanIn_singleton_self R1 e₁)
  have hR₀A := d.mem_spec_chart
  have hτA : G.divisorData.Iτ R₀ = spanIn R₀ {d.chart.T d.tauIndex} := d.hτ R₀ hR₀A
  have hbA : G.divisorData.bIdeal R₀ = spanIn R₀ {d.chart.T d.boundaryIndex} := d.boundaryIdeal_eq R₀ hR₀A
  have hTτ0 : d.chart.T d.tauIndex ≠ 0 := d.chart.T_ne_zero d.tauIndex
  have hTb0 : d.chart.T d.boundaryIndex ≠ 0 := d.chart.T_ne_zero d.boundaryIndex
  have hTτA : d.chart.T d.tauIndex ∈ d.chart.A := by
    refine hb.mem_local.2 (fun R' hR' => ?_)
    have hR'V : R' ∈ G.divisorData.blowupData.pairData.structureSpace₀ := GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ (d.chart.spec_subset hR')
    have h1 := ((ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV₀v) (GluingDivisorData.isCoherentIdeal_Iτ G.divisorData) hR'V).1
    exact h1 (by rw [d.hτ R' hR']; exact mem_spanIn_singleton_self R' _)

  obtain ⟨Φ, hΦ⟩ := exists_int_val_eq_of_ne_zero ν hφa0
  obtain ⟨E1, hE1⟩ := exists_int_val_eq_of_ne_zero ν he₁0
  obtain ⟨τ0, hτ0⟩ := exists_int_val_eq_of_ne_zero ν hTτ0
  obtain ⟨Yb, hYb⟩ := exists_int_val_eq_of_ne_zero ν hTb0
  have hE1pos : 0 ≤ E1 := by
    have := (hνR1 e₁ he₁R).1; rw [hE1] at this; exact_mod_cast this
  have hn : (0 : ℤ) < d.ramificationIndex := by exact_mod_cast d.ramificationIndex_pos
  have hm : 0 < G.divisorData.tauMult := GluingDivisorData.m_pos G.divisorData

  have htA' : d.tauRoot ∈ d.chart.A' := by
    have : d.tauRoot ∈ (d.chart.A' : Set L) := by
      rw [d.chart.A'_eq]
      exact IsIntegral.of_pow d.chart.m_pos (by
        show IsIntegral d.chart.A (d.chart.t d.tauIndex ^ d.chart.m)
        rw [d.chart.t_pow d.tauIndex]; exact isIntegral_algebraMap_of_mem hTτA)
    exact this
  have hT0 : 0 ≤ T := by
    have := d.nonneg_on_integralClosure _ htA'; rw [hT] at this; exact_mod_cast this
  have hmT : (G.divisorData.tauMult : ℤ) * T = d.ramificationIndex * τ0 := by
    have h1 : d.μ (d.tauRoot ^ d.chart.m) = d.μ (algebraMap K L (d.chart.T d.tauIndex)) := by
      rw [show d.tauRoot ^ d.chart.m = _ from d.chart.t_pow d.tauIndex]
    rw [AddValuation.map_pow, hT, d.restrict_eq_nsmul, hτ0, withTopInt_nsmul_coe', withTopInt_nsmul_coe', d.chart_index_eq] at h1
    exact_mod_cast h1

  have hAm : ∀ x ∈ d.chart.A', 0 ≤ d.μ x := d.nonneg_on_integralClosure
  have hfR1 : pullback G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.blowupData.mergeCentre R1 = spanIn R1 (Set.range d.firstGens) := by
    rw [pull_eq_spanIn hVχv _ hR₀χ (Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR1) hd1, d.firstGens_generate.2 R₀ hR₀A, Seeing.spanIn_spanIn_of_le hd1.1]
  obtain ⟨i₀, hi₀⟩ := exists_valuation_le_of_mem_spanIn' hνR1 d.firstGens hφa0 (by rw [← hfR1, hφa]; exact mem_spanIn_singleton_self R1 φa)
  have hAv1 : Av ≤ G.divisorData.tauMult * (d.ramificationIndex * Φ) := by
    have h1 := hMins.2.2.2.2.1 _ (gen_pow_mem_firstTauIdeal d i₀)
    rw [AddValuation.map_pow, d.restrict_eq_nsmul, hAv] at h1
    have hfi0 : d.firstGens i₀ ≠ 0 := by
      intro h; rw [h, AddValuation.map_zero, hΦ] at hi₀; exact (not_le.2 (WithTop.coe_lt_top Φ)) hi₀
    obtain ⟨c, hc⟩ := exists_int_val_eq_of_ne_zero ν hfi0
    rw [hc, withTopInt_nsmul_coe', withTopInt_nsmul_coe'] at h1
    rw [hc, hΦ] at hi₀
    have h2 : Av ≤ G.divisorData.tauMult * (d.ramificationIndex * c) := by exact_mod_cast h1
    have h3 : c ≤ Φ := by exact_mod_cast hi₀
    have h4 : (G.divisorData.tauMult : ℤ) * (d.ramificationIndex * c) ≤ G.divisorData.tauMult * (d.ramificationIndex * Φ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hn.le) (by positivity)
    linarith
  have hAv2 : Av ≤ d.ramificationIndex * Yb := by
    have h1 := hMins.2.2.2.2.1 _ (boundaryEquation_mem_firstTauIdeal d)
    rw [d.restrict_eq_nsmul, hAv, hYb, withTopInt_nsmul_coe'] at h1
    exact_mod_cast h1
  obtain ⟨hM0, haPI, haPpull, -, -⟩ := G.divisorData.twistedPowIdeal_spec
  have hpa' : pullback G.divisorData.blowupData.pairData.chiNonnegPart₀ (G.divisorData.blowupData.twistedPowIdeal G.divisorData.deltaDiffIdeal G.divisorData.twistExp) R1 = spanIn R1 {e₁ * φa ^ G.divisorData.twistExp} := by
    rw [haPpull R1 hR1]
    exact mulIdeal_eq_spanIn_mul_of_principal he₁ (IdealExtension.powIdeal_eq_spanIn_pow hφa G.divisorData.twistExp)
  have hB : ∀ i, (((d.ramificationIndex * (E1 + G.divisorData.twistExp * Φ)) : ℤ) : WithTop ℤ) ≤ d.μ (algebraMap K L (d.secondGens i)) := by
    intro i
    have hmem : d.secondGens i ∈ pullback G.divisorData.blowupData.pairData.chiNonnegPart₀ (G.divisorData.blowupData.twistedPowIdeal G.divisorData.deltaDiffIdeal G.divisorData.twistExp) R1 :=
      Submodule.subset_span ⟨R₀, hR₀χ, hd1, by rw [d.secondGens_generate.2 R₀ hR₀A]; exact Submodule.subset_span ⟨i, rfl⟩⟩
    rw [hpa'] at hmem
    have h1 := valuation_le_of_mem_spanIn_singleton' hνR1 hmem
    rw [AddValuation.map_mul, AddValuation.map_pow, hE1, hΦ, withTopInt_nsmul_coe', ← WithTop.coe_add] at h1
    rw [d.restrict_eq_nsmul]
    by_cases h0 : d.secondGens i = 0
    · rw [h0, AddValuation.map_zero, withTopInt_nsmul_top d.ramificationIndex_pos]; exact le_top
    obtain ⟨c, hc⟩ := exists_int_val_eq_of_ne_zero ν h0
    rw [hc] at h1 ⊢
    rw [withTopInt_nsmul_coe', WithTop.coe_le_coe]
    have h2 : E1 + G.divisorData.twistExp * Φ ≤ c := by exact_mod_cast h1
    exact mul_le_mul_of_nonneg_left h2 hn.le
  have hApv1 := min_le_valuation_of_mem_secondTauIdeal d hAm T hT hstrict _ hB e' hMins.2.1
  rw [hApv, d.restrict_eq_nsmul, hYb, withTopInt_nsmul_coe', withTopInt_nsmul_coe', withTopInt_nsmul_coe'] at hApv1
  have hApv2 : min (G.divisorData.tauMult * (d.ramificationIndex * (E1 + G.divisorData.twistExp * Φ))) (G.divisorData.twistExp * (d.ramificationIndex * Yb)) ≤ Apv := by
    rw [← WithTop.coe_min] at hApv1; exact_mod_cast hApv1

  have hMn : (0 : ℤ) ≤ G.divisorData.twistExp := Nat.cast_nonneg _
  have hmn : (0 : ℤ) < G.divisorData.tauMult := by exact_mod_cast hm
  have hHn0 : 0 ≤ Apv - G.divisorData.twistExp * Av := by
    rcases le_total (G.divisorData.tauMult * (d.ramificationIndex * (E1 + G.divisorData.twistExp * Φ))) (G.divisorData.twistExp * (d.ramificationIndex * Yb)) with h | h
    · rw [min_eq_left h] at hApv2
      have h5 : (G.divisorData.twistExp : ℤ) * Av ≤ G.divisorData.twistExp * (G.divisorData.tauMult * (d.ramificationIndex * Φ)) := mul_le_mul_of_nonneg_left hAv1 hMn
      have h6 : (0 : ℤ) ≤ G.divisorData.tauMult * (d.ramificationIndex * E1) := by positivity
      nlinarith
    · rw [min_eq_right h] at hApv2
      have h5 : (G.divisorData.twistExp : ℤ) * Av ≤ G.divisorData.twistExp * (d.ramificationIndex * Yb) := mul_le_mul_of_nonneg_left hAv2 hMn
      linarith

  have hTpos : 0 < T := by
    by_contra h
    have : T = 0 := by omega
    rw [this] at hlt; push_cast at hlt; linarith
  have hge : R₀ ∈ G.divisorData.blowupData.pairData.psiGePart 2 := by
    have hcov := (strongSeeingSplitsBySign k K D X W β hX hF G.divisorData.blowupData.pairData.normalizedBlowup₀ G.divisorData.blowupData.pairData.structureSpace₀ ⟨_, G.divisorData.blowupData.pairData.isFrameSupportedIdeal_isStructure₀.1, rfl⟩
      (GluingDivisorData.isOpenIn_structureSpace₀ G.divisorData.blowupData.pairData) (G.divisorData.blowupData.pairData.pψ 2) (G.divisorData.blowupData.pairData.pψm 2) (G.divisorData.blowupData.pairData.seeψ₀ 2 two_mem_psiThresholds)).2.1
    have hR₀c := hR₀V
    rw [hcov] at hR₀c
    rcases hR₀c with h | h
    · exact h
    · exfalso
      have h1 := one_mem_tauIdeal_of_le_two hX hF G.divisorData h
      rw [hτA] at h1
      have hTR : d.chart.T d.tauIndex ∈ R₀ := ((ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV₀v) (GluingDivisorData.isCoherentIdeal_Iτ G.divisorData) hR₀V).1
        (hτA ▸ mem_spanIn_singleton_self R₀ _)
      have hu := isUnitIn_of_one_mem_spanIn hTR h1
      have h0 := valuation_eq_zero_of_isUnitIn' hνR₀ hu
      rw [hτ0] at h0
      have : τ0 = 0 := by exact_mod_cast h0
      rw [this, mul_zero] at hmT
      have : T = 0 := by
        rcases mul_eq_zero.1 hmT with h | h
        · exact absurd h hmn.ne'
        · exact h
      omega

  obtain ⟨-, hs2⟩ := div_pow_mem_at_firstBlowup_point hX hF G.divisorData ⟨hR₀χ, hge⟩ hR1 hd1 hφa he₁ hbA
  have hY : G.divisorData.tauMult * (E1 + G.divisorData.twistExp * Φ) ≤ G.divisorData.twistExp * Yb := by
    have h1 := (hνR1 _ hs2).1
    rw [valuation_div_eq_sub ν (pow_ne_zero _ (mul_ne_zero he₁0 (pow_ne_zero _ hφa0))) (valuation_pow_eq_mul ν hYb _)
      (valuation_pow_eq_mul ν (valuation_mul_eq_add ν hE1 (valuation_pow_eq_mul ν hΦ _)) _)] at h1
    have h2 : (0 : ℤ) ≤ G.divisorData.twistExp * Yb - G.divisorData.tauMult * (E1 + G.divisorData.twistExp * Φ) := by exact_mod_cast h1
    linarith
  have hHn : G.divisorData.tauMult * (d.ramificationIndex * E1) ≤ Apv - G.divisorData.twistExp * Av := by
    have h7 : G.divisorData.tauMult * (d.ramificationIndex * (E1 + G.divisorData.twistExp * Φ)) ≤ G.divisorData.twistExp * (d.ramificationIndex * Yb) := by
      have := mul_le_mul_of_nonneg_left hY hn.le
      nlinarith
    rw [min_eq_left h7] at hApv2
    have h5 : (G.divisorData.twistExp : ℤ) * Av ≤ G.divisorData.twistExp * (G.divisorData.tauMult * (d.ramificationIndex * Φ)) := mul_le_mul_of_nonneg_left hAv1 hMn
    nlinarith

  have hNτ : G.divisorData.tauMult * E1 < G.divisorData.deltaDiffMult * τ0 := by
    have h1 : (G.divisorData.deltaDiffMult : ℤ) * (G.divisorData.tauMult * T) = G.divisorData.deltaDiffMult * (d.ramificationIndex * τ0) := by rw [hmT]
    have h2 : Apv - G.divisorData.twistExp * Av < (G.divisorData.tauMult : ℤ) * G.divisorData.deltaDiffMult * T := by push_cast at hlt; exact hlt
    have h3 : (d.ramificationIndex : ℤ) * (G.divisorData.tauMult * E1) < d.ramificationIndex * (G.divisorData.deltaDiffMult * τ0) := by nlinarith
    exact lt_of_mul_lt_mul_left h3 hn.le
  have hvq : ν (d.chart.T d.tauIndex ^ G.divisorData.deltaDiffMult / e₁ ^ G.divisorData.tauMult) = ((G.divisorData.deltaDiffMult * τ0 - G.divisorData.tauMult * E1 : ℤ) : WithTop ℤ) := by
    rw [valuation_div_eq_sub ν (pow_ne_zero _ he₁0) (valuation_pow_eq_mul ν hτ0 _) (valuation_pow_eq_mul ν hE1 _)]
  have hin : d.chart.T d.tauIndex ^ G.divisorData.deltaDiffMult / e₁ ^ G.divisorData.tauMult ∈ R := by
    rw [hmemR, hvq]; exact_mod_cast (by linarith : (0 : ℤ) ≤ G.divisorData.deltaDiffMult * τ0 - G.divisorData.tauMult * E1)
  have hnot : e₁ ^ G.divisorData.tauMult / d.chart.T d.tauIndex ^ G.divisorData.deltaDiffMult ∉ R := by
    rw [hmemR]
    have : e₁ ^ G.divisorData.tauMult / d.chart.T d.tauIndex ^ G.divisorData.deltaDiffMult = (d.chart.T d.tauIndex ^ G.divisorData.deltaDiffMult / e₁ ^ G.divisorData.tauMult)⁻¹ := by rw [inv_div]
    rw [valuation_div_eq_sub ν (pow_ne_zero _ hTτ0) (valuation_pow_eq_mul ν hE1 _) (valuation_pow_eq_mul ν hτ0 _)]
    intro h
    have : (0 : ℤ) ≤ G.divisorData.tauMult * E1 - G.divisorData.deltaDiffMult * τ0 := by exact_mod_cast h
    linarith

  have hRV3 : R ∈ thirdBlowup G.divisorData := primeDivisor_mem_thirdBlowup hX hF G hRS ⟨hR₀χ, hge⟩ hR1 hd1 hdO hτA he₁ hin hnot
  obtain ⟨-, -, -, -, hV3pg, hpull⟩ := thirdBlowup_properties hX hF G.divisorData hR1
  obtain ⟨g₀₁, hg01⟩ := exists_deltaLocalEquation_on_overlap G.divisorData.blowupData hR1
  have hΔ3 := hpull R hRV3 R1 hR1 hdO g₀₁ hg01
  have hPD : IsPrimeDivisorPoint (thirdBlowupModel G.divisorData) R := ⟨hV3pg.1.1 hRV3, hE.2⟩
  obtain ⟨-, OX, hOX, hdOX, hnlc⟩ := hRZ
  have hνOX := valuationDominates_of_dominates'' hν hdOX
  obtain ⟨OX', hOX', hd0X⟩ := over_of_isPrincipalizingBlowupModel hW₀M R₀ (hVχo.1 hR₀χ)
  have hXX : OX' = OX := (ChartProperties.normalVarietyProperties k).dom_eq hX.1 hOX' hOX hRl (Seeing.dominates_trans hdR0 hd0X) hdOX
  have hgen : IsLocalGeneratorAt k D OX d.chart.l := hXX ▸ d.chart.isGeneratorAt R₀ hR₀A OX' hOX' hd0X
  have hPhi := (hΔ3.2 R hPD le_rfl ν hν OX hOX hνOX).2 hnlc d.chart.l hgen
  obtain ⟨q01, hq01⟩ := exists_int_val_eq_of_ne_zero ν hg01.1
  rw [hq01] at hPhi
  have hm₀ : 0 < G.divisorData.blowupData.cartierMult := G.divisorData.blowupData.isDeltaCartierMultiple.1
  obtain ⟨f0, hf00, hf0⟩ := hPhi.2
  beta_reduce at hf0
  obtain ⟨c0, hc0⟩ := exists_int_val_eq_of_ne_zero ν hf00
  have hlf0 : d.chart.l * D f0 ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero, withTopInt_nsmul_top hm₀, hc0, withTopInt_nsmul_coe', ← WithTop.coe_add] at hf0
    exact WithTop.top_ne_coe hf0
  obtain ⟨b0, hb0⟩ := exists_int_val_eq_of_ne_zero ν hlf0
  rw [hb0, hc0, withTopInt_nsmul_coe', withTopInt_nsmul_coe', ← WithTop.coe_add, WithTop.coe_inj] at hf0
  set a0 := b0 - c0 with ha0
  have hqa : q01 = G.divisorData.blowupData.cartierMult * a0 := by rw [ha0]; linarith
  have hPhi1 : OrderOfDerivationEq ν ⇑(d.chart.l • D) 1 (a0 : WithTop ℤ) := by
    refine ⟨fun f hf => ?_, ⟨f0, hf00, ?_⟩⟩
    · have h1 := hPhi.1 f hf
      rw [one_nsmul, one_nsmul, Derivation.smul_apply, smul_eq_mul]
      refine add_le_of_nsmul_add_le_nsmul hm₀ (by rw [Ne, AddValuation.top_iff]; exact hf) a0 ?_
      rw [← hqa]; exact h1
    · rw [one_nsmul, one_nsmul, Derivation.smul_apply, smul_eq_mul, hb0, hc0, ← WithTop.coe_add]
      congr 1; rw [ha0]; ring

  haveI := finiteDimensional_kummerChart d.chart
  have hfg := fg_top_of_isDivisorial ν hdivν
  obtain ⟨n', bb, hbb, s, hs, y, hy⟩ := divisorialValuationHasCoordinates k K ν hdivν
  obtain ⟨s'', hs''⟩ := d.isDivisorial.2.1 1
  have hG0 : d.chart.G ≠ 0 := kummerChart_localEquation_ne_zero d.chart
  have hg0 : d.chart.g ≠ 0 := by
    intro h; have := d.chart.g_pow; rw [h, zero_pow d.chart.m_pos.ne'] at this
    exact hG0 ((map_eq_zero_iff _ (algebraMap K L).injective).1 this.symm)
  have hθ : ∀ f : K, (d.chart.g • d.chart.δ) (algebraMap K L f) = algebraMap K L ((d.chart.l • D) f) := by
    intro f
    rw [Derivation.smul_apply, d.chart.δ_eq, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hg0, one_mul]
  have hPhiL := derivationOrderMulRamificationIndex k K L hfg n' bb hbb ν hk s hs y hy d.μ d.ramificationIndex d.ramificationIndex_pos d.restrict_eq_nsmul s'' hs'' (d.chart.l • D)
    (d.chart.g • d.chart.δ) hθ a0 hPhi1

  have hG : IsDeltaLocalEquation D X G.divisorData.blowupData.pairData.normalizedBlowup₀ G.divisorData.tauMult R₀ d.chart.G := d.chart_index_eq ▸ d.chart.isDeltaLocalEquation R₀ hR₀A
  obtain ⟨g₀, hg₀⟩ := G.divisorData.blowupData.isDeltaCartierMultiple.2.1 R₀ hR₀V
  obtain ⟨kk, hkk⟩ := G.divisorData.isTauAndBIdeals.2.1
  have hg₀k : IsDeltaLocalEquation D X G.divisorData.blowupData.pairData.normalizedBlowup₀ G.divisorData.tauMult R₀ (g₀ ^ kk) := by
    have := isDeltaLocalEquation_pow (n := kk) hg₀
    rwa [mul_comm, ← hkk] at this
  obtain ⟨hu1, hu2⟩ := isDeltaLocalEquation_ratio_isUnit hX hW₀M hm (hVχo.1 hR₀χ) hG hg₀k
  obtain ⟨γ0, hγ0⟩ := exists_int_val_eq_of_ne_zero ν hg₀.1
  obtain ⟨Γ, hΓ⟩ := exists_int_val_eq_of_ne_zero ν hG0
  have hΓγ : Γ = kk * γ0 := by
    have a1 := (hνR₀ _ hu1).1
    have a2 := (hνR₀ _ hu2).1
    rw [valuation_div_eq_sub ν (pow_ne_zero _ hg₀.1) hΓ (valuation_pow_eq_mul ν hγ0 _)] at a1
    rw [valuation_div_eq_sub ν hG0 (valuation_pow_eq_mul ν hγ0 _) hΓ] at a2
    have b1 : (0 : ℤ) ≤ Γ - kk * γ0 := by exact_mod_cast a1
    have b2 : (0 : ℤ) ≤ kk * γ0 - Γ := by exact_mod_cast a2
    linarith
  have hU := valuation_eq_zero_of_isUnitIn' hνR1 (hunit R₀ hR₀V hd1 g₀ g₀₁ hg₀ hg01)
  rw [valuation_div_eq_sub ν (pow_ne_zero _ hg₀.1) (valuation_mul_eq_add ν (valuation_pow_eq_mul ν hE1 _) (valuation_pow_eq_mul ν hq01 _)) (valuation_pow_eq_mul ν hγ0 _)] at hU
  have hU' : G.divisorData.blowupData.cartierMult * E1 + G.divisorData.deltaDiffMult * q01 - G.divisorData.deltaDiffMult * γ0 = 0 := by exact_mod_cast hU
  obtain ⟨γ, hγ⟩ := exists_int_val_eq_of_ne_zero d.μ hg0
  have hmγ : (d.chart.m : ℤ) * γ = d.ramificationIndex * Γ := by
    have h1 : d.μ (d.chart.g ^ d.chart.m) = d.μ (algebraMap K L d.chart.G) := by rw [d.chart.g_pow]
    rw [AddValuation.map_pow, hγ, d.restrict_eq_nsmul, hΓ, withTopInt_nsmul_coe', withTopInt_nsmul_coe'] at h1
    exact_mod_cast h1
  rw [d.chart_index_eq] at hmγ

  intro x hx
  have h1 := hPhiL.1 x hx
  rw [one_nsmul, one_nsmul, Derivation.smul_apply, smul_eq_mul, AddValuation.map_mul, hγ] at h1
  by_cases hδx : d.chart.δ x = 0
  · rw [hδx, AddValuation.map_zero, withTopInt_nsmul_top (Nat.mul_pos hm hN), WithTop.top_add]; exact le_top
  obtain ⟨X0, hX0⟩ := exists_int_val_eq_of_ne_zero d.μ hx
  obtain ⟨D0, hD0⟩ := exists_int_val_eq_of_ne_zero d.μ hδx
  rw [hX0, hD0, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at h1
  rw [hX0, hD0, withTopInt_nsmul_coe', withTopInt_nsmul_coe', ← WithTop.coe_add, WithTop.coe_le_coe]
  push_cast
  have hkk' : (G.divisorData.tauMult : ℤ) = G.divisorData.blowupData.cartierMult * kk := by exact_mod_cast hkk
  have hm₀z : (0 : ℤ) < G.divisorData.blowupData.cartierMult := by exact_mod_cast hm₀
  have E : (G.divisorData.blowupData.cartierMult : ℤ) * G.divisorData.tauMult * G.divisorData.deltaDiffMult * (γ + D0) - G.divisorData.blowupData.cartierMult * G.divisorData.tauMult * G.divisorData.deltaDiffMult * (d.ramificationIndex * a0) =
      G.divisorData.blowupData.cartierMult * (G.divisorData.tauMult * G.divisorData.deltaDiffMult * D0 + G.divisorData.tauMult * (d.ramificationIndex * E1)) := by
    have e1 : (G.divisorData.tauMult : ℤ) * γ = d.ramificationIndex * (kk * γ0) := by rw [hmγ, hΓγ]
    linear_combination ((G.divisorData.blowupData.cartierMult : ℤ) * G.divisorData.deltaDiffMult) * e1 - ((G.divisorData.tauMult : ℤ) * G.divisorData.deltaDiffMult * d.ramificationIndex) * hqa.symm +
      (-((G.divisorData.tauMult : ℤ) * d.ramificationIndex)) * hU' - ((G.divisorData.deltaDiffMult : ℤ) * d.ramificationIndex * γ0) * hkk'
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ G.divisorData.blowupData.cartierMult * G.divisorData.tauMult * G.divisorData.deltaDiffMult by positivity)
  have h3 : (G.divisorData.blowupData.cartierMult : ℤ) * (G.divisorData.tauMult * G.divisorData.deltaDiffMult * X0) ≤
      G.divisorData.blowupData.cartierMult * (G.divisorData.tauMult * G.divisorData.deltaDiffMult * D0 + G.divisorData.tauMult * (d.ramificationIndex * E1)) := by
    rw [← E]; nlinarith [h2]
  have h4 := le_of_mul_le_mul_left h3 hm₀z
  linarith

end main

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep

universe u

theorem derivationOrderLowerBoundAtPrimeDivisor : DerivationOrderLowerBoundAtPrimeDivisor.{u} := derivationOrderLowerBoundAtPrimeDivisor'

end Foliation.Curves.GlobalStep
