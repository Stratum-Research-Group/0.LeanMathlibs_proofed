import Foliation.Curves.GlobalStep.KummerChartStatements
import Foliation.Curves.GlobalStep.DivisorialOrdersAndGenerators
import Foliation.Curves.GlobalStep.LocalStructureBadIdeal
import Foliation.Compat.Algebra.KrullDomain

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels GlobalStep IsLocalRing

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def DeltaEqCondAtPrimeDivisor (D : Derivation k K K) (X : Model k K) (m : ℕ) (E : Subalgebra k K) (g : K) : Prop :=
  ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) →
    ∀ OX ∈ X, ValuationDominates ν (OX : Set K) →
      (InLogCanonicalLocus k D OX → ν g = 0) ∧
      (¬ InLogCanonicalLocus k D OX → ∀ l : K, IsLocalGeneratorAt k D OX l → OrderOfDerivationEq ν (fun a => l * D a) m (ν g))

theorem isDeltaLocalEquation_iff_deltaEqCondAtPrimeDivisor (D : Derivation k K K) (X W : Model k K) (m : ℕ) (R : Subalgebra k K) (g : K) :
    IsDeltaLocalEquation D X W m R g ↔ g ≠ 0 ∧ ∀ E, IsPrimeDivisorPoint W E → R ≤ E → DeltaEqCondAtPrimeDivisor D X m E g := Iff.rfl

theorem isDiscreteValuationRing_of_chart_point_dim_one [Desingularization.PerfectBaseField k] {A E : Subalgebra k K} (hA : IsAffineChart A) (hEA : E ∈ spec A)
    (h1 : ringKrullDim E = 1) : IsDiscreteValuationRing E := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hpt : IsPoint E := ⟨A, hA, hEA⟩
  have : IsLocalRing E := hb.loc_iff.1 (hb.spec_iff.1 hEA).1
  have hh : (maximalIdeal E).height = 1 := by
    have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := E)
    rw [h1] at this; exact_mod_cast this
  have h0 : maximalIdeal E ≠ ⊥ := by
    intro h; rw [h, Ideal.height_bot] at hh; exact zero_ne_one hh
  have := ValuativeCriterion.isDiscreteValuationRing_localization_of_height_le_one hpt (maximalIdeal E) hh.le h0
  rwa [ValuativeCriterion.localization_maximalIdeal_eq_self] at this

theorem valuation_eq_zero_of_isUnitIn_of_normalised {ν : AddValuation K (WithTop ℤ)} {E : Subalgebra k K} (hν : IsNormalizedValuationOf ν (E : Set K))
    {x : K} (hx : IsUnitIn E x) : ν x = 0 := by
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hx.2.1
  have h1 := (mem_iff_val_nonneg hν x).1 hx.1
  have h2 := (mem_iff_val_nonneg hν x⁻¹).1 hx.2.2
  rw [val_inv_eq_neg_intCast ν ha] at h2
  rw [ha] at h1 ⊢
  have h1' : (0 : ℤ) ≤ a := by exact_mod_cast h1
  have h2' : (0 : ℤ) ≤ -a := by exact_mod_cast h2
  have : a = 0 := by omega
  rw [this]; rfl

theorem deltaEqCondAtPrimeDivisor_of_isUnitIn {D : Derivation k K K} {X W : Model k K} {m : ℕ} {E : Subalgebra k K} (hEW : E ∈ W)
    (hEZ : E ∉ preimageNonGoodLocus D X W) {g : K} (hg : IsUnitIn E g) : DeltaEqCondAtPrimeDivisor D X m E g := by
  intro ν hν OX hOX hd
  have hdom := dominates_of_valuationDominates hν hd
  have hlc : InLogCanonicalLocus k D OX := by
    by_contra h; exact hEZ ⟨hEW, OX, hOX, hdom, h⟩
  exact ⟨fun _ => valuation_eq_zero_of_isUnitIn_of_normalised hν hg, fun h => absurd hlc h⟩

theorem mem_nonUnits_of_mem_preimageNonGoodLocus [Desingularization.PerfectBaseField k] {D : Derivation k K K} {X W : Model k K} (hX : IsNormalVariety X) {E : Subalgebra k K}
    (hEloc : IsLocalSubalgebra E) (hEZ : E ∈ preimageNonGoodLocus D X W) {x : K} (hx : x ∈ pullback X (nonGoodLocusIdeal D X) E) : x ∈ nonUnits E := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨-, R₁, hR₁, hd₁, hnlc⟩ := hEZ
  have hsub : {f | ∃ R₀ ∈ X, Dominates E R₀ ∧ f ∈ nonGoodLocusIdeal D X R₀} ⊆ nonUnits E := by
    rintro f ⟨R₀, hR₀, hd₀, hf⟩
    have e : R₀ = R₁ := (ChartProperties.normalVarietyProperties k).dom_eq hX hR₀ hR₁ hEloc hd₀ hd₁
    subst e
    exact hd₀.2 (hf.2 R₀ hR₀ le_rfl hnlc)
  have h1 : x ∈ spanIn E (nonUnits E) := Submodule.span_mono hsub hx
  rwa [hb.nonU_add hEloc] at h1

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (b : ι → K) (h : ∀ i ∈ s, IsUnitIn R (b i)) :
    IsUnitIn R (∏ i ∈ s, b i) := by
  refine ⟨Subalgebra.prod_mem _ fun i hi => (h i hi).1, Finset.prod_ne_zero_iff.2 fun i hi => (h i hi).2.1, ?_⟩
  rw [← Finset.prod_inv_distrib]; exact Subalgebra.prod_mem _ fun i hi => (h i hi).2.2

theorem isDeltaLocalEquation_spread_to_basicOpen [CharZero k] {D : Derivation k K K} {X W : Model k K} (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W)
    {A R : Subalgebra k K} (hA : IsAffineChart A) (hAW : spec A ⊆ W) (hRA : R ∈ spec A) {m : ℕ} {G : K}
    (hG : IsDeltaLocalEquation D X W m R G) :
    ∃ f ∈ A, IsUnitIn R f ∧ ∀ R' ∈ spec (away A f), IsDeltaLocalEquation D X W m R' G := by
  classical
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hWv : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hW
  have hWX : LiesOver W X := over_of_isPrincipalizingBlowupModel' hX.1 hW
  have hP : IsCoherentIdeal W (pullback X (nonGoodLocusIdeal D X)) :=
    ((ChartProperties.idealSheafAxioms k).pull_idl hX.1 ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hWv hR⟩ hWX hX.2.1).1
  obtain ⟨S, -, hSA, ⟨s, hsS, hs0⟩, hSgen⟩ := hP A hA hAW
  have hsA : s ∈ A := hSA hsS
  obtain ⟨a, haA, b, hbA, hb0, hab⟩ := hA.2.1 G
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_div] at hab; exact hG.1 hab
  have hN : IsNoetherianRing A := (hb.chart hA).1

  let Bad : Set (Subalgebra k K) := {E | IsPrimeDivisorPoint W E ∧ E ∈ spec A ∧ ¬ DeltaEqCondAtPrimeDivisor D X m E G}
  have hBadsub : Bad ⊆ {ξ | ξ ∈ spec A ∧ IsDiscreteValuationRing ξ ∧ ¬ IsUnitIn ξ a} ∪
      {ξ | ξ ∈ spec A ∧ IsDiscreteValuationRing ξ ∧ ¬ IsUnitIn ξ b} ∪
      {ξ | ξ ∈ spec A ∧ IsDiscreteValuationRing ξ ∧ ¬ IsUnitIn ξ s} := by
    rintro E ⟨hE, hEA, hc⟩
    have hdvr := isDiscreteValuationRing_of_chart_point_dim_one hA hEA hE.2
    have hAE : A ≤ E := (hb.spec_iff.1 hEA).2.1
    have hEloc : IsLocalSubalgebra E := (hb.spec_iff.1 hEA).1
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hno
    obtain ⟨⟨h1, h2⟩, h3⟩ := hno
    have ua := h1 hEA hdvr
    have ub := h2 hEA hdvr
    have us := h3 hEA hdvr
    have hEZ : E ∉ preimageNonGoodLocus D X W := by
      intro hZ
      have hsE : s ∈ pullback X (nonGoodLocusIdeal D X) E := by
        rw [hSgen E hEA]; exact Submodule.subset_span hsS
      exact (mem_nonUnits_of_mem_preimageNonGoodLocus hX.1 hEloc hZ hsE).2 us
    apply hc
    refine deltaEqCondAtPrimeDivisor_of_isUnitIn hE.1 hEZ ⟨?_, hG.1, ?_⟩
    · rw [hab, div_eq_mul_inv]; exact E.mul_mem ua.1 ub.2.2
    · rw [hab, inv_div, div_eq_mul_inv]; exact E.mul_mem ub.1 ua.2.2
  have hBadfin : Bad.Finite :=
    (((ValuativeCriterion.finite_setOf_dvr_not_isUnit hN haA ha0).union (ValuativeCriterion.finite_setOf_dvr_not_isUnit hN hbA hb0)).union
      (ValuativeCriterion.finite_setOf_dvr_not_isUnit hN hsA hs0)).subset hBadsub

  have hsep : ∀ E ∈ Bad, ∃ c ∈ A, IsUnitIn R c ∧ ¬ IsUnitIn E c := by
    rintro E ⟨hE, hEA, hc⟩
    have hRE : ¬ R ≤ E := fun h => hc (hG.2 E hE h)
    obtain ⟨x, hxR, hxE⟩ := Set.not_subset.1 hRE
    obtain ⟨a', ha', b', hb', hbu, hx⟩ := (hb.spec_iff.1 hRA).2.2 x hxR
    refine ⟨b', hb', hbu, fun hbE => hxE ?_⟩
    have hAE : A ≤ E := (hb.spec_iff.1 hEA).2.1
    rw [hx, div_eq_mul_inv]; exact E.mul_mem (hAE ha') hbE.2.2
  choose! c hcA hcR hcE using hsep
  set T := hBadfin.toFinset with hT
  set f := ∏ E ∈ T, c E with hf
  have hfA : f ∈ A := Subalgebra.prod_mem _ fun E hE => hcA E (hBadfin.mem_toFinset.1 hE)
  have hfR : IsUnitIn R f := isUnitIn_prod T c fun E hE => hcR E (hBadfin.mem_toFinset.1 hE)
  have hf0 : f ≠ 0 := hfR.2.1
  have hfE : ∀ E ∈ Bad, ¬ IsUnitIn E f := by
    intro E hE hu
    have hET : E ∈ T := hBadfin.mem_toFinset.2 hE
    have hAE : A ≤ E := (hb.spec_iff.1 hE.2.1).2.1
    have hsplit : c E * ∏ E' ∈ T.erase E, c E' = f := by rw [hf, Finset.mul_prod_erase _ _ hET]
    have hrest : ∏ E' ∈ T.erase E, c E' ∈ E :=
      Subalgebra.prod_mem _ fun E' hE' => hAE (hcA E' (hBadfin.mem_toFinset.1 (Finset.mem_of_mem_erase hE')))
    have hc0 : c E ≠ 0 := (hcR E hE).2.1
    apply hcE E hE
    refine ⟨hAE (hcA E hE), hc0, ?_⟩
    have : (c E)⁻¹ = (∏ E' ∈ T.erase E, c E') * f⁻¹ := by
      have hr0 : ∏ E' ∈ T.erase E, c E' ≠ 0 := right_ne_zero_of_mul (hsplit ▸ hf0)
      rw [← hsplit]; field_simp
    rw [this]; exact E.mul_mem hrest hu.2.2
  refine ⟨f, hfA, hfR, fun R' hR' => ?_⟩
  rw [(hb.away_chart hA hfA hf0).2] at hR'
  obtain ⟨hR'A, hfu⟩ := hR'
  refine ⟨hG.1, fun E hE hRE => ?_⟩
  by_contra hc
  have hAR' : A ≤ R' := (hb.spec_iff.1 hR'A).2.1
  have hEA : E ∈ spec A := (ChartProperties.normalVarietyProperties k).chart_mem hWv hAW hE.1 (hAR'.trans hRE)
  exact hfE E ⟨hE, hEA, hc⟩ ⟨hRE hfu.1, hf0, hRE hfu.2.2⟩

end

theorem chartsWithGeneratorCover : ChartsWithGeneratorCover.{u} := by
  intro k K _ _ _ _ D X W V hX hW hV m hm hEq R hR
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hWv : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hW
  have hWX : LiesOver W X := over_of_isPrincipalizingBlowupModel' hX.1 hW
  have hRW : R ∈ W := hV.1.1 hR

  obtain ⟨R₀, hR₀, hd₀⟩ := exists_centre_of_isPrincipalizingBlowupModel hW hRW
  obtain ⟨A₀, hA₀, hR₀A₀, hA₀X, l, hl⟩ := hX.2.2.2 R₀ hR₀
  have o0 : IsOpenSubspace (spec A₀) X := ⟨hA₀X, fun _ h => ⟨A₀, hA₀, h, subset_rfl⟩⟩
  have p0 := ((ChartProperties.normalVarietyProperties k).preim hWv hX.1 hWX o0).1
  have hU := (ChartProperties.normalVarietyProperties k).inter hV.1 p0
  have hRU : R ∈ V ∩ {R' ∈ W | ∃ R'' ∈ spec A₀, Dominates R' R''} := ⟨hR, hRW, R₀, hR₀A₀, hd₀⟩
  obtain ⟨A₁, hA₁, hRA₁, hA₁U⟩ := hU.2 R hRU
  have hA₁V : spec A₁ ⊆ V := fun R' h => (hA₁U h).1

  obtain ⟨G, hG⟩ := hEq R hR
  obtain ⟨f, hfA, hfR, hGf⟩ := isDeltaLocalEquation_spread_to_basicOpen hX hW hA₁ (hA₁V.trans hV.1.1) hRA₁ hG
  obtain ⟨hAc, hspec⟩ := hb.away_chart hA₁ hfA hfR.2.1
  have hsub : spec (away A₁ f) ⊆ spec A₁ := by rw [hspec]; exact fun _ h => h.1
  refine ⟨away A₁ f, hAc, by rw [hspec]; exact ⟨hRA₁, hfR⟩, hsub.trans hA₁V, ⟨l, ?_⟩, G, hGf⟩
  intro R' hR' R₀' hR₀' hd'
  obtain ⟨-, R'', hR'', hd''⟩ := (hA₁U (hsub hR')).2
  have hR'loc : IsLocalSubalgebra R' := (hb.spec_iff.1 hR').1
  have e : R₀' = R'' := (ChartProperties.normalVarietyProperties k).dom_eq hX.1 hR₀' (hA₀X hR'') hR'loc hd' hd''
  rw [e]; exact hl R'' hR''

end Foliation.Curves.GlobalStep
