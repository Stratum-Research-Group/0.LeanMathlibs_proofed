import Foliation.Curves.GlobalStep.BlowupInequalityAtDivisor

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_val_eq_of_isUnitIn_quotient {ν : AddValuation K (WithTop ℤ)} {E R1 : Subalgebra k K} (hν : IsNormalizedValuationOf ν (E : Set K))
    (hRE : R1 ≤ E) {G H : K} (hH : H ≠ 0) {M m : ℕ} (hU : IsUnitIn R1 (G ^ M / H ^ m)) {q d : ℤ}
    (hq : ν G = q) (hd : ν H = d) : (M : ℤ) * q = m * d := by
  obtain ⟨hx, -, hxi⟩ := hU
  have h1 := (mem_iff_val_nonneg hν _).1 (hRE hx)
  have h2 := (mem_iff_val_nonneg hν _).1 (hRE hxi)
  have hHm : ν (H ^ m) = (((m : ℤ) * d : ℤ) : WithTop ℤ) := by rw [AddValuation.map_pow, hd, nsmul_intCast_eq_mul]
  have hv : ν (G ^ M / H ^ m) = (((M : ℤ) * q + -((m : ℤ) * d) : ℤ) : WithTop ℤ) := by
    rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_pow, hq, nsmul_intCast_eq_mul, val_inv_eq_neg_intCast ν hHm,
      ← WithTop.coe_add]
  rw [hv] at h1
  rw [val_inv_eq_neg_intCast ν hv] at h2
  have h1' : (0 : ℤ) ≤ (M : ℤ) * q + -((m : ℤ) * d) := by exact_mod_cast h1
  have h2' : (0 : ℤ) ≤ -((M : ℤ) * q + -((m : ℤ) * d)) := by exact_mod_cast h2
  linarith

end

theorem isDeltaLocalEquation_pullback_nbl (hCE : ChartIdealCentreExtends.{u}) (hL1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hLU : LocalEquationsDifferByUnit.{u})
    {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}
    (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {c : IdealSheaf k K} (hc : IsCosupportedInNonGoodLocus D X V c)
    (hinv : IsInvariantIdeal D X W V c) {m : ℕ} (hm : 0 < m) {R'' : Subalgebra k K} (hR'' : R'' ∈ normalizedBlowup V c)
    {R : Subalgebra k K} (hR : R ∈ V) (hdom : Dominates R'' R) {G : K} (hG : IsDeltaLocalEquation D X W m R G) :
    IsDeltaLocalEquation D X (normalizedBlowup W (extendByClosure V c)) m R'' G := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hcI, hceq, -, hW''m, -, hopen⟩ := closureIdealBlowupIsModel k K D X W V hX hW hV.1 c hc
  have hXv := hX.1
  have hWv : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hXv hW
  have hW''v : IsNormalVariety (normalizedBlowup W (extendByClosure V c)) := isVariety_of_isPrincipalizingBlowupModel hXv hW''m
  obtain ⟨hVopen, m0, hm0, hEq0, hLV⟩ := hV
  refine ⟨hG.1, ?_⟩
  intro E hE hR''E ν hν OX hOX hνOX
  have hEloc : IsLocalSubalgebra E := by
    obtain ⟨A, -, hEA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hW''v hE.1
    exact ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hEA).1
  have hRE : R ≤ E := le_trans hdom.1 hR''E
  obtain ⟨R1, ⟨hR1spec, hER1⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hEloc hRE
  obtain ⟨hR1W, hRR1⟩ := ((ChartProperties.normalVarietyProperties k).gen hWv (hVopen.1 hR)).1 hR1spec
  have hR1V : R1 ∈ V := mem_open_of_generisation hWv hVopen hR hR1W hRR1
  have hG1 : IsDeltaLocalEquation D X W m R1 G := ⟨hG.1, fun E' hE' hR1E' => hG.2 E' hE' (le_trans hRR1 hR1E')⟩
  by_cases hEW : E ∈ W
  · exact hG.2 E ⟨hEW, hE.2⟩ hRE ν hν OX hOX hνOX

  have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hVopen.2 R hR⟩
  obtain ⟨hcsub, hcspan, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hVV hc.1 hR1V
  have h1 : (1 : K) ∉ c R1 := by
    intro h
    have hcR : c R1 = spanIn R1 {1} := by
      rw [spanIn_one]
      refine Set.Subset.antisymm hcsub (fun x hx => ?_)
      rw [← hcspan]
      have e1 : x = (⟨x, hx⟩ : R1) • (1 : K) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
      rw [e1]; exact Submodule.smul_mem _ _ (Submodule.subset_span h)
    have hR1'' : R1 ∈ normalizedBlowup W (extendByClosure V c) :=
      ((ChartProperties.normalizedBlowupChartDescription k).of_princ hWv hcI hR1W).2 ⟨1, by rw [hceq R1 hR1V]; exact hcR⟩
    have hEs : E ∈ spec R1 := ((ChartProperties.normalVarietyProperties k).gen hW''v hR1'').2 ⟨hE.1, hER1.1⟩
    exact hEW (((ChartProperties.normalVarietyProperties k).gen hWv hR1W).1 hEs).1
  obtain ⟨R0, hR0, hR1R0⟩ := exists_centre_of_isPrincipalizingBlowupModel hW hR1W
  have hOXR0 : OX = R0 :=
    (ChartProperties.normalVarietyProperties k).dom_eq hXv hOX hR0 hEloc (dominates_of_valuationDominates hν hνOX) (dominates_trans' hER1 hR1R0)
  subst hOXR0
  have hZ : ¬ InLogCanonicalLocus k D OX := by
    intro hlc
    have hπ : (1 : K) ∈ nonGoodLocusIdeal D X OX := by
      by_contra hn; exact ((hX.2.2.1 OX hOX).2 hn) hlc
    have hpw : (1 : K) ∈ nonGoodIdealPullback D X R1 := Submodule.subset_span ⟨OX, hOX, hR1R0, hπ⟩
    obtain ⟨-, n, hn⟩ := hc.2 R1 hR1V hpw
    rw [one_pow, hcspan] at hn
    exact h1 hn
  refine ⟨fun hlc => absurd hlc hZ, fun _ l hl => ?_⟩

  obtain ⟨L, _, _, _, _, ch, hR1A, c', hst, hsame⟩ := (isInvariant_iff_isInvariantIdealExponentOne k K D X W V c).1 hinv R1 hR1V
  have hEV : E ∈ normalizedBlowup V c := mem_open_of_generisation hW''v hopen hR'' hE.1 hR''E
  have hkey := chart_phi_inequality_at_blowupDivisor hCE hL1 hX hW ⟨hVopen, m0, hm0, hEq0, hLV⟩ hc ch c' hst hsame hE hEV hR1A hER1 h1 hν

  obtain ⟨a, haOX, hla⟩ := (ch.isGeneratorAt R1 hR1A OX hOX hR1R0).2 l hl.1
  have hνa : 0 ≤ ν a := (mem_iff_val_nonneg hν a).1 (hER1.1 (hR1R0.1 haOX))

  obtain ⟨G0, hG0⟩ := hEq0 R1 hR1V
  have hGn := hG.1
  have hchG : ch.G ≠ 0 := (ch.isDeltaLocalEquation R1 hR1A).1
  obtain ⟨q, hq⟩ := exists_int_val_eq_of_ne_zero ν hGn
  obtain ⟨dch, hdch⟩ := exists_int_val_eq_of_ne_zero ν hchG
  obtain ⟨d0, hd0⟩ := exists_int_val_eq_of_ne_zero ν hG0.1
  have hrel1 := mul_val_eq_of_isUnitIn_quotient hν hER1.1 hchG
    (hLU k K D X W hX hW R1 hR1W m ch.m G ch.G hm ch.m_pos hG1 (ch.isDeltaLocalEquation R1 hR1A)) hq hdch
  have hrel0 := mul_val_eq_of_isUnitIn_quotient hν hER1.1 hG0.1
    (hLU k K D X W hX hW R1 hR1W m m0 G G0 hm hm0 hG1 hG0) hq hd0

  have hR1Z : R1 ∈ preimageNonGoodLocus D X W := ⟨hR1W, OX, hOX, hR1R0, hZ⟩
  have hPL := hLV ν (isDivisorial_normalisedVal_of_isPrimeDivisorPoint hW''v hE hν) R1 hR1V (valuationDominates_of_dominates'' hν hER1) hR1Z OX hOX hνOX l hl G0 hG0
  rw [hd0] at hPL
  obtain ⟨f0, hf0, c0, e0, hc0, he0, hle0⟩ := orderOfDerivationLE_exists_int_witness hm0 hPL
  have hmch := ch.m_pos
  have hall : ∀ f : K, f ≠ 0 → ∀ c1 d1 : ℤ, ν f = c1 → ν ((fun x => l * D x) f) = d1 →
      (m : ℤ) * c1 + q ≤ m * d1 := by
    intro f hf c1 d1 hc1 hd1
    have hk := hkey f hf
    have hDf : ch.l * D f ≠ 0 := by
      intro h0
      have : l * D f = 0 := by rw [hla, mul_assoc, h0, mul_zero]
      simp only at hd1
      rw [this, AddValuation.map_zero] at hd1
      exact WithTop.top_ne_coe hd1
    obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν hDf
    obtain ⟨aa, haa⟩ := exists_int_val_eq_of_ne_zero ν (show a ≠ 0 by rintro rfl; simp at hla; simp only [hla, zero_mul] at hd1; rw [AddValuation.map_zero] at hd1; exact WithTop.top_ne_coe hd1)
    have hd1' : d1 = aa + b := by
      simp only at hd1
      rw [hla, mul_assoc, AddValuation.map_mul, haa, hb, ← WithTop.coe_add, WithTop.coe_inj] at hd1
      exact hd1.symm
    rw [haa] at hνa
    have haa0 : (0 : ℤ) ≤ aa := by exact_mod_cast hνa
    rw [hc1, hdch, hb, nsmul_intCast_add_intCast, nsmul_intCast_eq_mul, WithTop.coe_le_coe] at hk
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    have hmch' : (0 : ℤ) < ch.m := by exact_mod_cast hmch
    have i1 := mul_le_mul_of_nonneg_left hk hm'.le
    have i2 := mul_nonneg (mul_nonneg hmch'.le hm'.le) haa0
    have h3 : (ch.m : ℤ) * (m * c1 + q) ≤ ch.m * (m * d1) := by rw [hd1']; nlinarith
    exact le_of_mul_le_mul_left h3 hmch'
  have hphi : OrderOfDerivationEq ν (fun x => l * D x) m (q : WithTop ℤ) := by
    refine orderOfDerivationEq_of_int_witness hall hf0 hc0 he0 ?_
    have hge := hall f0 hf0 c0 e0 hc0 he0
    have hm0' : (0 : ℤ) < m0 := by exact_mod_cast hm0
    have hm' : (0 : ℤ) ≤ m := by positivity
    have i1 := mul_le_mul_of_nonneg_left hle0 hm'
    have h3 : (m0 : ℤ) * (m * e0) ≤ m0 * (m * c0 + q) := by nlinarith
    have h4 := le_of_mul_le_mul_left h3 hm0'
    linarith
  rw [hq]; exact hphi

end Foliation.Curves.GlobalStep
