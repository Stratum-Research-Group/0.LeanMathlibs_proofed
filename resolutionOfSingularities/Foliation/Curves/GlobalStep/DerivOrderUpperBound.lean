import Foliation.Curves.GlobalStep.DerivOrderUpperBoundArithmetic

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem valuation_eq_of_valuation_div_eq_zero {ν : AddValuation K (WithTop ℤ)} {x y : K} (hy : y ≠ 0) (h : ν (x / y) = 0) : ν x = ν y := by
  have : x = x / y * y := by field_simp
  rw [this, AddValuation.map_mul, h, zero_add]

theorem spanIn_spanIn_subset [Desingularization.PerfectBaseField k] {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R' (spanIn R S) ⊆ spanIn R' S := by
  unfold spanIn
  exact Submodule.span_le.2 (FrameOfVariety.spanIn_mono h)

end

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

theorem derivationOrderUpperBoundAtDivisorial : DerivationOrderUpperBoundAtDivisorial.{u} := by
  intro k K _ _ _ _ D X W β hX hF G ν hνd R R₀ hcfg L _ _ _ _ d e e' hmins T Av Apv hT hAv hApv hstrict
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨-, hνR, hRZ, hR₀χ, hdRR₀⟩ := hcfg
  have hk := hνd.1
  have hs := hνd.2.1
  have hνR₀ : ValuationDominates ν (R₀ : Set K) := valuationDominates_of_dominates''' hνR hdRR₀
  obtain ⟨R', hR', hνR', hdR'R₀⟩ := exists_centre_on_firstBlowup hX hF G.divisorData.blowupData hk hs hR₀χ hνR₀

  obtain ⟨hVχv, hV01v, hOv, -, -, -⟩ := overlap_isVariety_and_over hX hF G.divisorData.blowupData hR'
  have hJ₀ := G.pairData.isFrameSupportedIdeal_isStructure₀.1
  have hW₀M : IsPrincipalizingBlowupModel D X G.pairData.normalizedBlowup₀ := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ₀).1.1
  obtain ⟨hB01, hO01, hpg01, -⟩ := G.divisorData.blowupData.mergeBlowupPreGoodInModel
  obtain ⟨J01, hJ01, hW01eq⟩ := id hB01
  have hW01M : IsPrincipalizingBlowupModel D X G.divisorData.blowupData.mergeModel := hW01eq ▸ (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ01).1.1
  have hR₀V₀ : R₀ ∈ G.pairData.structureSpace₀ := GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR₀χ
  have hR₀W₀ : R₀ ∈ G.pairData.normalizedBlowup₀ := (GluingDivisorData.isOpenIn_structureSpace₀ G.pairData).1 hR₀V₀
  have hR'W01 : R' ∈ G.divisorData.blowupData.mergeModel := hO01.1 hR'

  obtain ⟨-, RX, hRX, hdRRX, hRXZ⟩ := hRZ
  obtain ⟨RX0, hRX0, hdR₀RX0⟩ := exists_centre_of_isPrincipalizingBlowupModel hW₀M hR₀W₀
  obtain ⟨RX1, hRX1, hdR'RX1⟩ := exists_centre_of_isPrincipalizingBlowupModel hW01M hR'W01
  have e0 : RX0 = RX := centre_unique_on_variety hX.1 hk hνR₀ hνR hRX0 hRX hdR₀RX0 hdRRX
  have e1 : RX1 = RX := centre_unique_on_variety hX.1 hk hνR' hνR hRX1 hRX hdR'RX1 hdRRX
  have hνRX : ValuationDominates ν (RX : Set K) := valuationDominates_of_dominates''' hνR hdRRX
  have hR'Z : R' ∈ preimageNonGoodLocus D X G.divisorData.blowupData.mergeModel := ⟨hR'W01, RX, hRX, e1 ▸ hdR'RX1, hRXZ⟩
  have hgen : IsLocalGeneratorAt k D RX d.chart.l := d.chart.isGeneratorAt R₀ d.mem_spec_chart RX hRX (e0 ▸ hdR₀RX0)

  obtain ⟨-, m01, hm01, heqs01, hL01⟩ := hpg01
  obtain ⟨g01, hg01⟩ := heqs01 R' hR'
  obtain ⟨f, hf0, hfle⟩ := hL01 ν hνd R' hR' hνR' hR'Z RX hRX hνRX d.chart.l hgen g01 hg01

  have hm₀ : 0 < G.divisorData.blowupData.cartierMult := G.divisorData.blowupData.isDeltaCartierMultiple.1
  obtain ⟨g01', hg01'⟩ := exists_deltaLocalEquation_on_overlap G.divisorData.blowupData hR'
  have hu1 := localEquationsDifferByUnit k K D X G.divisorData.blowupData.mergeModel hX hW01M R' hR'W01 m01 G.divisorData.blowupData.cartierMult g01 g01' hm01 hm₀ hg01 hg01'
  obtain ⟨hN, hIhI, -, hD3⟩ := G.divisorData.isDeltaDiffIdeal
  obtain ⟨eh, heh, hD3u⟩ := hD3 R' hR'
  obtain ⟨g0, hg0⟩ := G.divisorData.blowupData.isDeltaCartierMultiple.2.1 R₀ hR₀V₀
  have hu2 := hD3u R₀ hR₀V₀ hdR'R₀ g0 g01' hg0 hg01'
  have hGeq := d.chart.isDeltaLocalEquation R₀ d.mem_spec_chart
  have hu3 := localEquationsDifferByUnit k K D X G.pairData.normalizedBlowup₀ hX hW₀M R₀ hR₀W₀ d.chart.m G.divisorData.blowupData.cartierMult d.chart.G g0 d.chart.m_pos hm₀ hGeq hg0
  have v1 := valuation_eq_of_valuation_div_eq_zero (pow_ne_zero _ hg01'.1) (valuation_eq_zero_of_isUnitIn hνR' hu1)
  have v2 := valuation_eq_of_valuation_div_eq_zero (pow_ne_zero _ hg0.1) (valuation_eq_zero_of_isUnitIn hνR' hu2)
  have v3 := valuation_eq_of_valuation_div_eq_zero (pow_ne_zero _ hg0.1) (valuation_eq_zero_of_isUnitIn hνR₀ hu3)

  obtain ⟨haI, -, hanbl, -⟩ := G.divisorData.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart
  have hR'n : R' ∈ normalizedBlowup G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.blowupData.mergeCentre := by rw [hanbl]; exact hR'
  obtain ⟨φ, hφ⟩ := ((ChartProperties.normalizedBlowupChartDescription k).var hVχv haI).2.2.1 R' hR'n
  have hPa := (ChartProperties.idealSheafAxioms k).pull_idl hVχv (isOpenIn_self hV01v) hOv haI
  have hφ0 : φ ≠ 0 := coherentIdeal_generator_ne_zero hV01v hPa.1 hR' hφ
  have hR'l : IsLocalSubalgebra R' := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR'
  have hpullA := pull_eq_spanIn hVχv G.divisorData.blowupData.mergeCentre hR₀χ hR'l hdR'R₀
  have hfφ : ∀ i, ν φ ≤ ν (d.firstGens i) := by
    intro i
    apply valuation_le_of_mem_spanIn_singleton hνR'
    rw [← hφ, hpullA]
    have : d.firstGens i ∈ G.divisorData.blowupData.mergeCentre R₀ := by rw [d.firstGens_generate.2 R₀ d.mem_spec_chart]; exact Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.subset_span this

  obtain ⟨hM0, -, haPpull, -, -⟩ := G.divisorData.twistedPowIdeal_spec
  have hpaP : pullback G.divisorData.blowupData.pairData.chiNonnegPart₀ (G.divisorData.blowupData.twistedPowIdeal G.divisorData.deltaDiffIdeal G.divisorData.twistExp) R' = spanIn R' {eh * φ ^ G.divisorData.twistExp} := by
    rw [haPpull R' hR']; exact mulIdeal_eq_spanIn_mul_of_principal heh (IdealExtension.powIdeal_eq_spanIn_pow hφ G.divisorData.twistExp)
  have heh0 : eh ≠ 0 := coherentIdeal_generator_ne_zero hV01v hIhI hR' heh
  have hehR : eh ∈ R' :=
    ((ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV01v) hIhI hR').1 (heh ▸ mem_spanIn_singleton_self R' eh)
  have hx0 : eh * φ ^ G.divisorData.twistExp ≠ 0 := mul_ne_zero heh0 (pow_ne_zero _ hφ0)
  obtain ⟨i', hi'⟩ : ∃ i, ν (d.secondGens i) ≤ ν (eh * φ ^ G.divisorData.twistExp) := by
    apply exists_valuation_le_of_mem_spanIn hνR' d.secondGens hx0
    have h1 : eh * φ ^ G.divisorData.twistExp ∈ pullback G.divisorData.blowupData.pairData.chiNonnegPart₀ (G.divisorData.blowupData.twistedPowIdeal G.divisorData.deltaDiffIdeal G.divisorData.twistExp) R' := by
      rw [hpaP]; exact mem_spanIn_singleton_self R' _
    rw [pull_eq_spanIn hVχv _ hR₀χ hR'l hdR'R₀, d.secondGens_generate.2 R₀ d.mem_spec_chart] at h1
    exact spanIn_spanIn_subset hdR'R₀.1 _ h1

  have hb : ∀ i, (d.ramificationIndex • ν φ) ≤ d.μ (algebraMap K L (d.firstGens i)) := fun i => by
    rw [d.restrict_eq_nsmul]; exact nsmul_le_nsmul_right (hfφ i) _
  have hAvb := min_le_valuation_of_mem_firstTauIdeal d hT hstrict _ hb e hmins.1
  have hA1 := hmins.2.2.2.2.2 _ (gen_pow_mem_secondTauIdeal d i')
  have hA2 := hmins.2.2.2.2.2 _ (boundaryEquation_pow_mem_secondTauIdeal d)

  obtain ⟨aφ, haφ⟩ := exists_int_val_eq_of_ne_zero ν hφ0
  obtain ⟨aeh, haeh⟩ := exists_int_val_eq_of_ne_zero ν heh0
  obtain ⟨aT1, haT1⟩ := exists_int_val_eq_of_ne_zero ν (d.chart.T_ne_zero d.boundaryIndex)
  have hf'0 : d.secondGens i' ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero, top_le_iff, AddValuation.top_iff] at hi'
    exact hx0 hi'
  obtain ⟨af', haf'⟩ := exists_int_val_eq_of_ne_zero ν hf'0
  rw [d.restrict_eq_nsmul, haφ, haT1, hAv, withTopInt_nsmul_coe'', withTopInt_nsmul_coe'', withTopInt_nsmul_coe'', ← WithTop.coe_min,
    WithTop.coe_le_coe] at hAvb
  rw [hApv, AddValuation.map_pow, d.restrict_eq_nsmul, haf', withTopInt_nsmul_coe'', withTopInt_nsmul_coe'', WithTop.coe_le_coe] at hA1
  rw [hApv, AddValuation.map_pow, d.restrict_eq_nsmul, haT1, withTopInt_nsmul_coe'', withTopInt_nsmul_coe'', WithTop.coe_le_coe] at hA2
  rw [AddValuation.map_mul, AddValuation.map_pow, haf', haeh, haφ, withTopInt_nsmul_coe'', ← WithTop.coe_add,
    WithTop.coe_le_coe] at hi'
  have haeh0 : 0 ≤ aeh := by
    have := (hνR' eh hehR).1; rw [haeh] at this; exact_mod_cast this
  have F6 := height_le_of_least_value_bounds haeh0 hAvb hA1 hi' hA2

  obtain ⟨ag01, hag01⟩ := exists_int_val_eq_of_ne_zero ν hg01.1
  obtain ⟨ag01', hag01'⟩ := exists_int_val_eq_of_ne_zero ν hg01'.1
  obtain ⟨ag0, hag0⟩ := exists_int_val_eq_of_ne_zero ν hg0.1
  obtain ⟨aG, haG⟩ := exists_int_val_eq_of_ne_zero ν hGeq.1
  obtain ⟨af, haf⟩ := exists_int_val_eq_of_ne_zero ν hf0
  rw [AddValuation.map_pow, AddValuation.map_pow, hag01, hag01', withTopInt_nsmul_coe'', withTopInt_nsmul_coe'',
    WithTop.coe_inj] at v1
  rw [AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, AddValuation.map_pow, haeh, hag01', hag0,
    withTopInt_nsmul_coe'', withTopInt_nsmul_coe'', withTopInt_nsmul_coe'', ← WithTop.coe_add, WithTop.coe_inj] at v2
  rw [AddValuation.map_pow, AddValuation.map_pow, haG, hag0, withTopInt_nsmul_coe'', withTopInt_nsmul_coe'', WithTop.coe_inj,
    d.chart_index_eq] at v3
  beta_reduce at hfle
  have hlD0 : d.chart.l * D f ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero, haf, hag01, withTopInt_nsmul_coe'', ← WithTop.coe_add] at hfle
    obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hm01.ne'
    rw [hp, succ_nsmul, WithTop.add_top, top_le_iff] at hfle
    exact WithTop.coe_ne_top hfle
  obtain ⟨alDf, halDf⟩ := exists_int_val_eq_of_ne_zero ν hlD0
  rw [halDf, haf, hag01, withTopInt_nsmul_coe'', withTopInt_nsmul_coe'', ← WithTop.coe_add, WithTop.coe_le_coe] at hfle

  have hgch0 : d.chart.g ≠ 0 := by
    intro h
    have := d.chart.g_pow
    rw [h, zero_pow d.chart.m_pos.ne'] at this
    exact hGeq.1 ((map_eq_zero_iff _ (algebraMap K L).injective).1 this.symm)
  obtain ⟨ag, hag, hginv⟩ := addValuation_inv_eq_neg d.μ hgch0
  have F5 : (G.divisorData.tauMult : ℤ) * ag = d.ramificationIndex * aG := by
    have := congrArg d.μ d.chart.g_pow
    rw [AddValuation.map_pow, d.restrict_eq_nsmul, hag, haG, withTopInt_nsmul_coe'', withTopInt_nsmul_coe'', WithTop.coe_inj, d.chart_index_eq] at this
    exact this

  refine ⟨algebraMap K L f, (map_ne_zero _).2 hf0, ?_⟩
  rw [d.chart.δ_eq, AddValuation.map_mul, d.restrict_eq_nsmul, d.restrict_eq_nsmul, halDf, haf, hginv]
  simp only [withTopInt_nsmul_coe'', ← WithTop.coe_add, WithTop.coe_le_coe]
  have := upper_bound_int_inequality (m := G.divisorData.tauMult) (N := G.divisorData.deltaDiffMult) (M := G.divisorData.twistExp) (n := d.ramificationIndex) hm₀ hm01 hfle v1 v2 v3 F5 F6
  linarith

end Foliation.Curves.GlobalStep
