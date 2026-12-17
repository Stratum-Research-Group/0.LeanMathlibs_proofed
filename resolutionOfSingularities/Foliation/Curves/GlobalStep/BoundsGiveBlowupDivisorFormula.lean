import Foliation.Curves.GlobalStep.ComparisonConsequences
import Foliation.Curves.GlobalStep.BlowupCentreAssembly
import Foliation.Curves.GlobalStep.InvertibleIdealsInvariant
import Foliation.Curves.GlobalStep.PreGoodOpenSets
import Foliation.Curves.GlobalStep.ColonIdeals
import Foliation.Curves.GlobalStep.SecondBlowupDeltaOverUnitLocus

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

def OrderLowerBoundAtPrimeDivisor : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β → BracketPushforwardIntegralClosureBound.{u} → ∀ G : GluingSecondBlowupData D X W β,
    ∀ E : Subalgebra k K, IsPrimeDivisorPoint (normalizedBlowup W G.secondModelIdeal) E → E ∈ G.secondBlowupGlued → E ∈ preimageNonGoodLocus D X (normalizedBlowup W G.secondModelIdeal) →
    ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) →
    ∀ OX ∈ X, ValuationDominates ν (OX : Set K) → ∀ l : K, IsLocalGeneratorAt k D OX l →
    ∀ e₃ : K, e₃ ≠ 0 → pullback G.centreBlowup G.secondBlowupCentre E = spanIn E {e₃} →
    ∀ R₀ ∈ G.pairData.structureSpace₀, Dominates E R₀ → ∀ g₀ : K, IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ G.divisorData.tauMult R₀ g₀ →
    ∀ f : K, f ≠ 0 → G.secondMult • ν f + ν (g₀ ^ (G.secondMult / G.divisorData.tauMult) / e₃) ≤ G.secondMult • ν (l * D f)

def OrderUpperBoundAtDivisorial : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β → BracketPushforwardIntegralClosureBound.{u} → ∀ G : GluingSecondBlowupData D X W β,
    ∀ μ : AddValuation K (WithTop ℤ), IsDivisorial k μ →
    ∀ R ∈ G.secondBlowupGlued, ValuationDominates μ (R : Set K) → R ∈ preimageNonGoodLocus D X (normalizedBlowup W G.secondModelIdeal) →
    ∀ OX ∈ X, ValuationDominates μ (OX : Set K) → ∀ l : K, IsLocalGeneratorAt k D OX l →
    ∀ e₃ : K, e₃ ≠ 0 → pullback G.centreBlowup G.secondBlowupCentre R = spanIn R {e₃} →
    ∀ R₀ ∈ G.pairData.structureSpace₀, Dominates R R₀ → ∀ g₀ : K, IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ G.divisorData.tauMult R₀ g₀ →
    OrderOfDerivationLE μ (fun a => l * D a) G.secondMult (μ (g₀ ^ (G.secondMult / G.divisorData.tauMult) / e₃))

section

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isDeltaLocalEquation_of_values_eq {D : Derivation k K K} {X W : Model k K} {m : ℕ} {R : Subalgebra k K} {g g' : K}
    (hg : IsDeltaLocalEquation D X W m R g) (hg' : g' ≠ 0)
    (hv : ∀ E, IsPrimeDivisorPoint W E → R ≤ E → ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) →
      ν g' = ν g) :
    IsDeltaLocalEquation D X W m R g' := by
  refine ⟨hg', fun E hE hRE ν hν OX hOX hνOX => ?_⟩
  rw [hv E hE hRE ν hν]; exact hg.2 E hE hRE ν hν OX hOX hνOX

theorem valuation_eq_zero_of_mem_of_inv_mem {ν : AddValuation K (WithTop ℤ)} {E : Subalgebra k K} (hν : IsNormalizedValuationOf ν (E : Set K))
    {x : K} (hx0 : x ≠ 0) (h1 : x ∈ E) (h2 : x⁻¹ ∈ E) : ν x = 0 := by
  have a := (mem_iff_val_nonneg hν x).1 h1
  have b := (mem_iff_val_nonneg hν _).1 h2
  obtain ⟨c, hc⟩ := exists_int_val_eq_of_ne_zero ν hx0
  rw [val_inv_eq_neg_intCast ν hc] at b; rw [hc] at a ⊢
  have : (0 : ℤ) ≤ c := WithTop.coe_le_coe.1 a
  have : (0 : ℤ) ≤ -c := WithTop.coe_le_coe.1 b
  rw [show c = 0 by omega]; rfl

end

end

section

section main
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

def IsBlowupLocalEquationData (G : GluingSecondBlowupData D X W β) (R : Subalgebra k K) (e₃ : K) (R₀ : Subalgebra k K) (g₀ : K) : Prop :=
  e₃ ≠ 0 ∧ pullback G.centreBlowup G.secondBlowupCentre R = spanIn R {e₃} ∧ R₀ ∈ G.pairData.structureSpace₀ ∧ Dominates R R₀ ∧ IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ G.divisorData.tauMult R₀ g₀

variable (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (h4 : BracketPushforwardIntegralClosureBound.{u}) (G : GluingSecondBlowupData D X W β)
include hX hF h4

theorem sig0_eq_nbl : G.secondBlowupGlued = normalizedBlowup G.centreBlowup G.secondBlowupCentre :=
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  GluingDivisorData.sig0_eq_nbl_secondBlowupCentre hX hF G.divisorData h4 G.secondMult

theorem exists_isBlowupLocalEquationData : ∀ R ∈ G.secondBlowupGlued, ∃ e₃ : K, ∃ R₀ : Subalgebra k K, ∃ g₀ : K, IsBlowupLocalEquationData G R e₃ R₀ g₀ := by
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  intro R hR
  have hR' : R ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre := by rw [← sig0_eq_nbl hX hF h4 G]; exact hR
  obtain ⟨e, he⟩ := GluingDivisorData.principal_pull_secondBlowupCentre_of_mem_nbl hX hF G.divisorData G.secondMult hR'
  obtain ⟨R₁, hR₁, hd₁⟩ := over_nbl_self _ _ R hR'
  have hne := GluingDivisorData.v₀'_nonempty_of_mem_Sig' G.divisorData hR₁
  have he0 : e ≠ 0 := Seeing.pull_generator_ne_zero (GluingDivisorData.isVariety_Sig' hX hF G.divisorData hne) (GluingDivisorData.isCoherentIdeal_secondBlowupCentre hX hF G.divisorData h4 G.secondMult) hR₁ hd₁ he
  obtain ⟨R₀, hR₀, hd₀⟩ := GluingDivisorData.sig0_over_V₀' G.divisorData G.secondMult R hR
  have hR₀V : R₀ ∈ G.pairData.structureSpace₀ := GluingDivisorData.v₀'_subset_structureSpace₀ G.divisorData.blowupData.pairData hR₀
  obtain ⟨g, hg⟩ := G.divisorData.isTauAndBIdeals.2.2.1 R₀ hR₀V
  exact ⟨e, R₀, g, he0, he, hR₀V, hd₀, hg⟩

theorem isPrincipalizingBlowupModel_normalizedBlowup₀ : IsPrincipalizingBlowupModel D X G.pairData.normalizedBlowup₀ := isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal hX hF G.pairData.isFrameSupportedIdeal_isStructure₀.1

theorem isPrincipalizingBlowupModel_nbl_secondModelIdeal : IsPrincipalizingBlowupModel D X (normalizedBlowup W G.secondModelIdeal) := isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal hX hF G.secondBlowupOpenInModel.1

theorem isBlowupLocalEquationData_value_unique {R E : Subalgebra k K} (hR : R ∈ G.secondBlowupGlued) (hE : IsPrimeDivisorPoint (normalizedBlowup W G.secondModelIdeal) E) (hRE : R ≤ E)
    {e₃ g₀ e₃' g₀' : K} {R₀ R₀' : Subalgebra k K} (hv : IsBlowupLocalEquationData G R e₃ R₀ g₀) (hv' : IsBlowupLocalEquationData G E e₃' R₀' g₀')
    {ν : AddValuation K (WithTop ℤ)} (hν : IsNormalizedValuationOf ν (E : Set K)) :
    ν (g₀ ^ (G.secondMult / G.divisorData.tauMult) / e₃) = ν (g₀' ^ (G.secondMult / G.divisorData.tauMult) / e₃') := by
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨he0, he, hR₀, hd₀, hg⟩ := hv
  obtain ⟨he0', he', hR₀', hd₀', hg'⟩ := hv'
  have hW'' := Seeing.isVariety_of_isPrincipalizingBlowupModel hX (isPrincipalizingBlowupModel_nbl_secondModelIdeal hX hF h4 G)
  have hES : E ∈ G.secondBlowupGlued := mem_open_of_generisation hW'' G.secondBlowupOpenInModel.2.1 hR hE.1 hRE
  have hR'' : R ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre := by rw [← sig0_eq_nbl hX hF h4 G]; exact hR
  have hE'' : E ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre := by rw [← sig0_eq_nbl hX hF h4 G]; exact hES
  obtain ⟨R₁, hR₁, -⟩ := over_nbl_self _ _ R hR''
  have hne := GluingDivisorData.v₀'_nonempty_of_mem_Sig' G.divisorData hR₁
  have hS := GluingDivisorData.isVariety_Sig' hX hF G.divisorData hne
  have hc3 := GluingDivisorData.isCoherentIdeal_secondBlowupCentre hX hF G.divisorData h4 G.secondMult
  have hN := ((ChartProperties.normalizedBlowupChartDescription k).var hS hc3)
  have hEloc : IsLocalSubalgebra E := Seeing.isLocalSubalgebra_of_mem_isVariety hN.1 hE''

  have hpI : IsCoherentIdeal (normalizedBlowup G.centreBlowup G.secondBlowupCentre) (pullback G.centreBlowup G.secondBlowupCentre) :=
    ((ChartProperties.idealSheafAxioms k).pull_idl hS (Seeing.isOpenIn_self hN.1) hN.2.1.1 hc3).1
  have hgen := (ChartProperties.idealSheafAxioms k).gen hN.1 hpI hR'' hE'' hRE
  rw [he, he', Seeing.spanIn_spanIn_of_le hRE] at hgen
  have hu := GluingBlowupData.isUnitIn_div_of_spanIn_eq he0' hgen.symm
  have hνe : ν e₃ = ν e₃' := by
    have h0 := valuation_eq_zero_of_mem_of_inv_mem hν hu.2.1 hu.1 hu.2.2
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν he0; obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν he0'
    rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, ha, hb] at h0
    rw [ha, hb]
    have : a + -b = 0 := by exact_mod_cast h0
    rw [show a = b by omega]

  have hV₀ : IsNormalVariety G.pairData.structureSpace₀ :=
    (ChartProperties.normalVarietyProperties k).openVar K _ _ (GluingDivisorData.isVariety_normalizedBlowup₀ hX hF G.pairData) (GluingDivisorData.isOpenIn_structureSpace₀ G.pairData) ⟨R₀, hR₀⟩
  have hmono : R₀ ≤ R₀' := centre_mono_of_le hV₀ hRE hEloc hR₀ hR₀' hd₀ hd₀'
  have hg2 : IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ G.divisorData.tauMult R₀' g₀ :=
    ⟨hg.1, fun E' hE' hRE' ν' hν' OX hOX hνOX => hg.2 E' hE' (le_trans hmono hRE') ν' hν' OX hOX hνOX⟩
  have hm := G.divisorData.isTauAndBIdeals.1
  have hu2 := localEquationsDifferByUnit k K D X G.pairData.normalizedBlowup₀ hX (isPrincipalizingBlowupModel_normalizedBlowup₀ hX hF h4 G) R₀' ((GluingDivisorData.isOpenIn_structureSpace₀ G.pairData).1 hR₀')
    G.divisorData.tauMult G.divisorData.tauMult g₀ g₀' hm hm hg2 hg'
  have hνg : ν g₀ = ν g₀' := by
    have h0 := valuation_eq_zero_of_mem_of_inv_mem hν hu2.2.1 (hd₀'.1 hu2.1) (hd₀'.1 hu2.2.2)
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hg.1; obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν hg'.1
    rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, AddValuation.map_pow,
      ha, hb, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul] at h0
    rw [ha, hb]
    have h1 : (G.divisorData.tauMult : ℤ) * a + -((G.divisorData.tauMult : ℤ) * b) = 0 := by exact_mod_cast h0
    have h2 : (G.divisorData.tauMult : ℤ) * (a - b) = 0 := by linarith
    have h3 : a - b = 0 := (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hm.ne')
    rw [show a = b by omega]
  rw [div_eq_mul_inv, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_inv,
    AddValuation.map_inv, AddValuation.map_pow, AddValuation.map_pow, hνe, hνg]

end main

end

theorem secondBlowupPreGoodDeltaSubEta_of_orderLowerBound_of_orderUpperBound (h4 : BracketPushforwardIntegralClosureBound.{u}) (hRR : OrderLowerBoundAtPrimeDivisor.{u}) (hLL : OrderUpperBoundAtDivisorial.{u}) : SecondBlowupPreGoodDeltaSubEta.{u} := by
  intro k K _ _ _ _ D X W β hX hF G
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  classical
  have hW'' := isPrincipalizingBlowupModel_nbl_secondModelIdeal hX hF h4 G
  have hW''v := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hW''
  have hopen : IsOpenSubspace G.secondBlowupGlued (normalizedBlowup W G.secondModelIdeal) := G.secondBlowupOpenInModel.2.1
  have hm' : 0 < G.secondMult := G.isSecondBlowupMultiple.1
  set kk := G.secondMult / G.divisorData.tauMult with hkk
  have hdata := exists_isBlowupLocalEquationData hX hF h4 G
  let dat : Subalgebra k K → K × Subalgebra k K × K := fun R =>
    if h : R ∈ G.secondBlowupGlued then
      (Classical.choose (hdata R h), Classical.choose (Classical.choose_spec (hdata R h)),
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hdata R h))))
    else (1, ⊤, 1)
  have hdat : ∀ R ∈ G.secondBlowupGlued, IsBlowupLocalEquationData G R (dat R).1 (dat R).2.1 (dat R).2.2 := by
    intro R hR
    simp only [dat, dif_pos hR]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdata R hR)))
  let t : Subalgebra k K → K := fun R => (dat R).2.2 ^ kk / (dat R).1
  have ht0 : ∀ R ∈ G.secondBlowupGlued, t R ≠ 0 := fun R hR =>
    div_ne_zero (pow_ne_zero _ (hdat R hR).2.2.2.2.1) (hdat R hR).1

  let cE : Subalgebra k K → ℤ := fun E =>
    if h : ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) then
      WithTop.untopD 0 ((Classical.choose h) (t E)) else 0
  have hcE : ∀ E ∈ G.secondBlowupGlued, ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) →
      ν (t E) = (cE E : WithTop ℤ) := by
    intro E hE ν hν
    have hex : ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) := ⟨ν, hν⟩
    simp only [cE, dif_pos hex]
    rw [isNormalizedValuationOf_unique hν (Classical.choose_spec hex)]
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero (Classical.choose hex) (ht0 E hE)
    rw [ha, WithTop.untopD_coe]

  have htv : ∀ R ∈ G.secondBlowupGlued, ∀ E, IsPrimeDivisorPoint (normalizedBlowup W G.secondModelIdeal) E → R ≤ E → ∀ ν : AddValuation K (WithTop ℤ),
      IsNormalizedValuationOf ν (E : Set K) → ∀ e₃ R₀ g₀, IsBlowupLocalEquationData G R e₃ R₀ g₀ → ν (g₀ ^ kk / e₃) = ν (t E) := by
    intro R hR E hE hRE ν hν e₃ R₀ g₀ hv
    have hES : E ∈ G.secondBlowupGlued := mem_open_of_generisation hW''v hopen hR hE.1 hRE
    exact isBlowupLocalEquationData_value_unique hX hF h4 G hR hE hRE hv (hdat E hES) hν
  have hL2 := preGoodOfOrderBoundsOnDivisor k K D X (normalizedBlowup W G.secondModelIdeal) G.secondBlowupGlued hX.1 hW'' hopen G.secondMult hm' cE t ?_ ?_ ?_ ?_
  · refine ⟨hL2.1, ?_, isDeltaLocalEquation_nbl_of_mem_Vle_one k K D X W β hX hF G⟩
    intro R hR e₃ he₃0 he₃ R₀ hR₀ hd g₀ hg
    have hRS : R ∈ G.secondBlowupGlued := by rw [sig0_eq_nbl hX hF h4 G]; exact hR
    have hv : IsBlowupLocalEquationData G R e₃ R₀ g₀ := ⟨he₃0, he₃, hR₀, hd, hg⟩
    refine isDeltaLocalEquation_of_values_eq (hL2.2 R hRS) (div_ne_zero (pow_ne_zero _ hg.1) he₃0) ?_
    intro E hE hRE ν hν
    rw [htv R hRS E hE hRE ν hν e₃ R₀ g₀ hv]
    exact (htv R hRS E hE hRE ν hν _ _ _ (hdat R hRS)).symm
  ·
    intro E hE hES hnZ
    by_cases hex : ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K)
    swap
    · simp only [cE, dif_neg hex]
    obtain ⟨ν, hν⟩ := hex
    obtain ⟨he0, he, hR₀, hd₀, hg⟩ := hdat E hES

    have hR₀W₀ : (dat E).2.1 ∈ G.pairData.normalizedBlowup₀ := (GluingDivisorData.isOpenIn_structureSpace₀ G.pairData).1 hR₀
    have hnZ₀ : (dat E).2.1 ∉ preimageNonGoodLocus D X G.pairData.normalizedBlowup₀ := by
      rintro ⟨-, OX, hOX, hdX, hn⟩
      exact hnZ ⟨hE.1, OX, hOX, Seeing.dominates_trans hd₀ hdX, hn⟩
    obtain ⟨hg1, hg2⟩ := isDeltaLocalEquation_unit_of_not_mem_preimageNonGoodLocus hX (isPrincipalizingBlowupModel_normalizedBlowup₀ hX hF h4 G) hR₀W₀ hnZ₀ hg
    have hνg : ν (dat E).2.2 = 0 := valuation_eq_zero_of_mem_of_inv_mem hν hg.1 (hd₀.1 hg1) (hd₀.1 hg2)

    have hE'' : E ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre := by rw [← sig0_eq_nbl hX hF h4 G]; exact hES
    obtain ⟨R₁, hR₁, hd₁⟩ := over_nbl_self _ _ E hE''
    have hne := GluingDivisorData.v₀'_nonempty_of_mem_Sig' G.divisorData hR₁
    have hS := GluingDivisorData.isVariety_Sig' hX hF G.divisorData hne
    have hWv := GluingDivisorData.isVariety_base hX hF
    have hoverS : LiesOver G.centreBlowup W := by
      intro R hR
      obtain ⟨R₀', hR₀', hd'⟩ := GluingDivisorData.sig'_over_structureSpace₀ hX hF G.divisorData R hR
      obtain ⟨Rw, hRw, hdw⟩ := GluingDivisorData.normalizedBlowup₀_over_base hX hF G.pairData R₀' ((GluingDivisorData.isOpenIn_structureSpace₀ G.pairData).1 hR₀')
      exact ⟨Rw, hRw, Seeing.dominates_trans hd' hdw⟩
    have hβS : IsCoherentIdeal G.centreBlowup (pullback W β) :=
      ((ChartProperties.idealSheafAxioms k).pull_idl hWv (Seeing.isOpenIn_self hS) hoverS hF.2.1).1
    obtain ⟨Rw, hRw, hdw⟩ := hoverS R₁ hR₁
    obtain ⟨OX, hOX, hdX⟩ := exists_centre_of_isPrincipalizingBlowupModel hF.1 hRw
    have hlc : InLogCanonicalLocus k D OX := by
      by_contra hn
      exact hnZ ⟨hE.1, OX, hOX, Seeing.dominates_trans (Seeing.dominates_trans hd₁ hdw) hdX, hn⟩
    have hπ : (1 : K) ∈ nonGoodLocusIdeal D X OX := by
      by_contra hn; exact ((hX.2.2.1 OX hOX).2 hn) hlc
    have hpw : (1 : K) ∈ nonGoodIdealPullback D X Rw := Submodule.subset_span ⟨OX, hOX, hdX, hπ⟩
    obtain ⟨-, n, hn⟩ := hF.2.2.1 Rw hRw hpw
    rw [one_pow, Seeing.spanIn_isCoherentIdeal_eq hWv hF.2.1 hRw] at hn
    have h1S : (1 : K) ∈ pullback G.centreBlowup (pullback W β) E :=
      Submodule.subset_span ⟨R₁, hR₁, hd₁, Submodule.subset_span ⟨Rw, hRw, hdw, hn⟩⟩
    have hu := Seeing.pull_generator_isUnitIn_of_one_mem_pull hS hβS (GluingDivisorData.isCoherentIdeal_secondBlowupCentre hX hF G.divisorData h4 G.secondMult) (GluingDivisorData.isCosupportedIn_secondBlowupCentre hX hF G.divisorData G.secondMult) hR₁
      (Seeing.isLocalSubalgebra_of_mem_isVariety ((ChartProperties.normalizedBlowupChartDescription k).var hS (GluingDivisorData.isCoherentIdeal_secondBlowupCentre hX hF G.divisorData h4 G.secondMult)).1 hE'') hd₁ h1S he
    have hνe : ν (dat E).1 = 0 := valuation_eq_zero_of_mem_of_inv_mem hν he0 hu.1 hu.2.2
    have := hcE E hES ν hν
    simp only [t, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, hνg, hνe]
      at this
    simp only [nsmul_zero, neg_zero, add_zero] at this
    exact_mod_cast this.symm
  · intro R hR
    refine ⟨ht0 R hR, fun E hE hRE ν hν => ?_⟩
    have hES : E ∈ G.secondBlowupGlued := mem_open_of_generisation hW''v hopen hR hE.1 hRE
    rw [← hcE E hES ν hν]; exact htv R hR E hE hRE ν hν _ _ _ (hdat R hR)
  ·
    intro E hE hES hEZ ν hν OX hOX hνOX l hl f hf
    obtain ⟨he0, he, hR₀, hd₀, hg⟩ := hdat E hES
    rw [← hcE E hES ν hν]
    exact hRR k K D X W β hX hF h4 G E hE hES hEZ ν hν OX hOX hνOX l hl _ he0 he _ hR₀ hd₀ _ hg f hf
  ·
    intro μ hμ R hR hμR hRZ OX hOX hμOX l hl
    obtain ⟨he0, he, hR₀, hd₀, hg⟩ := hdat R hR
    exact hLL k K D X W β hX hF h4 G μ hμ R hR hμR hRZ OX hOX hμOX l hl _ he0 he _ hR₀ hd₀ _ hg

end Foliation.Curves.GlobalStep
