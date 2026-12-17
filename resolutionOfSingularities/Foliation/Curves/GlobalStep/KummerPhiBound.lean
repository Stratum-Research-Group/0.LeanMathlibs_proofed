import Foliation.Curves.GlobalStep.KummerMonomialDeltaEquation

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_normalisation_of_isIntegral {R : Subalgebra k K} {L : Type u} [Field L] [Algebra K L] [Algebra k L]
    (Ot : Subalgebra k L)
    (hOt : (Ot : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ R) ∧ p.eval₂ (algebraMap K L) x = 0})
    {z : L} (hz : IsIntegral R z) : z ∈ Ot := by
  have : z ∈ (Ot : Set L) := by
    rw [hOt]
    obtain ⟨p, hp, hx⟩ := hz
    exact ⟨p.map (R.val : R →+* K), hp.map _, fun j => by rw [Polynomial.coeff_map]; exact (p.coeff j).2,
      by rw [Polynomial.eval₂_map]; exact hx⟩
  exact this

theorem localizationAt_normalisation_isFractionField [Desingularization.PerfectBaseField k] {R : Subalgebra k K} (hR : IsPoint R) (L : Type u) [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L] (Ot : Subalgebra k L)
    (hOt : (Ot : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ R) ∧ p.eval₂ (algebraMap K L) x = 0})
    (M : Ideal Ot) : ∀ x : L, ∃ a ∈ localizationAt Ot M, ∃ b ∈ localizationAt Ot M, b ≠ 0 ∧ x = a / b := by
  intro x
  haveI : IsFractionRing R K := ((ChartProperties.subalgebraSpectrumProperties k).pt hR).2.2.2.2.1
  have hxK : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
  have hxR : IsAlgebraic R x := (IsFractionRing.isAlgebraic_iff R K L).2 hxK
  obtain ⟨d, hd0, hdint⟩ := hxR.exists_integral_multiple
  have hdK : (d : K) ≠ 0 := fun h => hd0 (Subtype.ext h)
  have hb0 : algebraMap K L d ≠ 0 := (map_ne_zero _).2 hdK
  have hsm : d • x = algebraMap K L d * x := by rw [Algebra.smul_def]; rfl
  have haO : d • x ∈ Ot := mem_normalisation_of_isIntegral Ot hOt hdint
  have hbO : algebraMap K L d ∈ Ot := mem_normalisation_of_isIntegral Ot hOt (isIntegral_algebraMap (x := d))
  refine ⟨d • x, le_localizationAt Ot M haO, _, le_localizationAt Ot M hbO, hb0, ?_⟩
  rw [hsm]; field_simp

theorem valuationDominates_of_dominates' {E R₀ : Subalgebra k K} {ν : AddValuation K (WithTop ℤ)}
    (hν : IsNormalizedValuationOf ν (E : Set K)) (hd : Dominates E R₀) : ValuationDominates ν (R₀ : Set K) := by
  have hνE := valuationDominates_self_of_isNormalizedValuationOf_subalgebra hν
  intro x hx
  have hxE : x ∈ E := hd.1 hx
  refine ⟨(hνE x hxE).1, fun hpos => ?_, fun hn => ?_⟩
  · rcases (hνE x hxE).2.1 hpos with h | h
    · exact Or.inl h
    · right; intro hi; exact h (hd.1 hi)
  · by_cases hx0 : x = 0
    · rw [hx0, AddValuation.map_zero]; exact WithTop.coe_lt_top 0
    have hN : x ∈ nonUnits R₀ := (isNonunitIn_iff_mem_nonUnits hx).1 hn
    exact (hνE x hxE).2.2 ((isNonunitIn_iff_mem_nonUnits hxE).2 (hd.2 hN))

end

theorem val_eq_of_isDeltaLocalEquation_of_isDeltaLocalEquation {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K}
    (hD : D ≠ 0) {sX : ℕ} {AX : Fin sX → Subalgebra k K} (hXc : IsCompleteModel k AX) (hXs : IsSmoothModel k AX)
    {W : Model k K} (hW : IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W) {m : ℕ} (hm : 0 < m) {R : Subalgebra k K} {g g' : K}
    (hg : IsDeltaLocalEquation D (spaceOfAffineCharts AX) W m R g) (hg' : IsDeltaLocalEquation D (spaceOfAffineCharts AX) W m R g')
    {E : Subalgebra k K} (hE : IsPrimeDivisorPoint W E) (hRE : R ≤ E) {ν : AddValuation K (WithTop ℤ)}
    (hν : IsNormalizedValuationOf ν (E : Set K)) : ν g = ν g' := by
  have := perfectBaseField_of_charZero' k
  obtain ⟨hXv, -, -, hgen⟩ := singularLocusClosedByIdeal k K D hD sX AX hXc hXs
  obtain ⟨J, hJ, -, hWJ, -⟩ := hW
  have hOver : LiesOver W (spaceOfAffineCharts AX) := by rw [hWJ]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hXv hJ).2.1.1
  obtain ⟨R₀, hR₀, hdE⟩ := hOver E hE.1
  have hvd := valuationDominates_of_dominates' hν hdE
  by_cases hlc : InLogCanonicalLocus k D R₀
  · rw [(hg.2 E hE hRE ν hν R₀ hR₀ hvd).1 hlc, (hg'.2 E hE hRE ν hν R₀ hR₀ hvd).1 hlc]
  · obtain ⟨A, -, hRA, -, l₀, hl₀⟩ := hgen R₀ hR₀
    have h1 := (hg.2 E hE hRE ν hν R₀ hR₀ hvd).2 hlc l₀ (hl₀ R₀ hRA)
    have h2 := (hg'.2 E hE hRE ν hν R₀ hR₀ hvd).2 hlc l₀ (hl₀ R₀ hRA)
    obtain ⟨a, ha⟩ := val_eq_intCast_of_ne_zero ν hg.1
    obtain ⟨b, hb⟩ := val_eq_intCast_of_ne_zero ν hg'.1
    rw [ha] at h1 ⊢; rw [hb] at h2 ⊢
    have := orderOfDerivationEq_index_mul_unique (m' := m) (n := 1) hm one_pos (by rw [one_mul]; exact h1) h2
    rw [this]; simp

theorem kummerDerivationOrderBoundOnOpen_of_standardFacts (hVE : DivisorialValuationExtends.{u}) (hDD : DivisorialValuationHasCoordinates.{u}) (hPG : DerivationOrderNonposAtGoodRegularPoint.{u}) (hNF : NormalisationLocalisationsEssFiniteType.{u})
    (hKr : MemOfNonnegAtPrimeDivisors.{u}) : KummerDerivationOrderBoundOnOpen.{u} := by
  intro k K _ _ _ _ D hD sX AX hXc hXs W hW l fπ r' m G hr hm hfπ L _ _ _ _ n ζ hn hζ hadj a c0 ha V hV hVK
    μ hμ R hR hcR hZR OX hOX hdOX l' hl' g hg
  have := perfectBaseField_of_charZero' k
  obtain ⟨hXv, -, -, -⟩ := singularLocusClosedByIdeal k K D hD sX AX hXc hXs
  have hWv := isVariety_of_isPrincipalizingBlowupModel hXv hW
  haveI : FiniteDimensional K L := finiteDimensional_of_adjoin_kummerRoots hm L G n ζ hn hζ hadj
  obtain ⟨hnz, hGz⟩ := kummerRoots_ne_zero_of_isKummerGoodAt D l fπ hfπ L hn a ha c0 R (hVK R hR).2
  have hgK : laurentMonomial G c0 ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => zpow_ne_zero _ (hGz i))
  have hgKeq : IsDeltaLocalEquation D (spaceOfAffineCharts AX) W m R (laurentMonomial G c0) :=
    kummerMonomialIsDeltaEquation_of_extension hVE hDD k K D hD sX AX hXc hXs W hW l fπ r' m G hr hm hfπ L n ζ hn hζ hadj a c0 ha V hV hVK R hR
  obtain ⟨⟨-, -, R₀, hR₀, hdR, hlR₀⟩, hKR⟩ := hVK R hR
  have hk := hμ.1
  have hR₀eq : R₀ = OX := hXv.2 R₀ hR₀ OX hOX (nonnegSubalgebraOfAddValuation μ hk) (mem_or_inv_mem_nonnegSubalgebraOfAddValuation μ hk)
      (Localizations.dominates_trans (nonnegSubalgebraOfAddValuation_dominates μ hk hcR) hdR) (nonnegSubalgebraOfAddValuation_dominates μ hk hdOX)
  subst hR₀eq
  have hRpt : IsPoint R := by
    obtain ⟨A, hA, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hWv (hV.1 hR)
    exact ⟨A, hA, hRA⟩

  have hμg : μ g = μ (laurentMonomial G c0) := by
    have hq : ∀ {x y : K}, IsDeltaLocalEquation D (spaceOfAffineCharts AX) W m R x → IsDeltaLocalEquation D (spaceOfAffineCharts AX) W m R y →
        x * y⁻¹ ∈ R := by
      intro x y hx hy
      refine hKr k K W hWv R (hV.1 hR) _ (fun E hE hRE ν hν => ?_)
      have he := val_eq_of_isDeltaLocalEquation_of_isDeltaLocalEquation hD hXc hXs hW hm hx hy hE hRE hν
      obtain ⟨c, hc⟩ := val_eq_intCast_of_ne_zero ν hy.1
      rw [AddValuation.map_mul, he, hc, val_inv_eq_neg_of_val_eq ν hc hy.1, ← WithTop.coe_add]
      exact_mod_cast (by omega : (0 : ℤ) ≤ c + -c)
    have h1 := (hcR _ (hq hg hgKeq)).1
    have h2 := (hcR _ (hq hgKeq hg)).1
    obtain ⟨x, hx⟩ := val_eq_intCast_of_ne_zero μ hg.1
    obtain ⟨y, hy⟩ := val_eq_intCast_of_ne_zero μ hgK
    rw [AddValuation.map_mul, hx, val_inv_eq_neg_of_val_eq μ hy hgK, ← WithTop.coe_add] at h1
    rw [AddValuation.map_mul, hy, val_inv_eq_neg_of_val_eq μ hx hg.1, ← WithTop.coe_add] at h2
    have : (0 : ℤ) ≤ x + -y := by exact_mod_cast h1
    have : (0 : ℤ) ≤ y + -x := by exact_mod_cast h2
    rw [hx, hy]; congr 1; omega
  obtain ⟨e, μt, he, hμtdiv, hext, hcen⟩ := hVE k K L μ hμ
  obtain ⟨Ot, hOt⟩ := exists_normalisation_subalgebra R L
  obtain ⟨M, hMmax, hdomS, -⟩ := hcen R hcR Ot hOt
  obtain ⟨-, hKM⟩ := hKR Ot hOt
  obtain ⟨hreg, -, hv4⟩ := hKM M hMmax
  obtain ⟨δ, hδ⟩ := exists_derivation_extension_finite D l L
  obtain ⟨hθS, -, hgood⟩ := hv4 δ hδ
  set S := localizationAt Ot M with hSdef
  set gL : L := ∏ i, n i ^ c0 i with hgLdef
  have hgL0 : gL ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => zpow_ne_zero _ (hnz i))
  let θD : Derivation k L L := gL⁻¹ • δ
  have hθD : ∀ x, θD x = gL⁻¹ * δ x := fun x => by simp [θD, smul_eq_mul]
  have hθS' : ∀ s ∈ S, θD s ∈ S := fun s hs => by rw [hθD]; exact hθS s hs
  have hgood' : IsLogCanonicalAt k S ⇑θD := by
    have : (⇑θD) = fun x => gL⁻¹ * δ x := funext hθD
    rw [this]; exact hgood
  have hess := hNF k K L R hRpt Ot hOt M hMmax
  have hfrac := localizationAt_normalisation_isFractionField hRpt L Ot hOt M
  obtain ⟨ft, hft0, hft⟩ := hPG k L S hreg hess hfrac μt hμtdiv hdomS θD hθS' hgood'
  obtain ⟨n', b, hb, s, hs, y, hy⟩ := hDD k K μ hμ
  have hfg := fg_top_of_isDivisorial μ hμ
  have hl0 : l ≠ 0 := generator_ne_zero_of_isKummerGoodAt D l fπ L n a c0 R hKR
  have hlD : l • D ≠ 0 := smul_ne_zero hl0 hD
  obtain ⟨a0, -, -, hphiK⟩ := derivationOrderEqMinCoefficientValuation k K hfg n' b hb μ hk s hs y hy (l • D) hlD
  obtain ⟨s'', hs''⟩ := hμtdiv.2.1 1
  have hphiL2 := orderOfDerivationEq_of_projectiveCoordinates (derivationOrderMulRamificationIndex k K L hfg n' b hb μ hk s hs y hy μt e he hext s'' hs'' (l • D) δ
      (fun f => by rw [hδ, Derivation.smul_apply, smul_eq_mul]) a0 hphiK)
  obtain ⟨g1, hg1⟩ := val_eq_intCast_of_ne_zero μt hgL0
  obtain ⟨z1, hz1⟩ := val_eq_intCast_of_ne_zero μt hft0
  have hδft : δ ft = gL * θD ft := by rw [hθD, ← mul_assoc, mul_inv_cancel₀ hgL0, one_mul]
  have hθft0 : θD ft ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero, hz1] at hft; exact (WithTop.coe_lt_top z1).not_ge hft
  obtain ⟨z2, hz2⟩ := val_eq_intCast_of_ne_zero μt hθft0
  have h1 := hphiL2.1 ft hft0
  rw [one_nsmul, one_nsmul, hδft, AddValuation.map_mul, hg1, hz1, hz2, ← WithTop.coe_add,
    ← WithTop.coe_add] at h1
  rw [hz1, hz2] at hft
  have hi1 : z1 + e * a0 ≤ g1 + z2 := by exact_mod_cast h1
  have hi2 : z2 ≤ z1 := by exact_mod_cast hft
  have hea : (e : ℤ) * a0 ≤ g1 := by linarith
  obtain ⟨q, hq⟩ := val_eq_intCast_of_ne_zero μ hgK
  have hmg : ((m * g1 : ℤ) : WithTop ℤ) = (((e : ℤ) * q : ℤ) : WithTop ℤ) := by
    have := congrArg μt (prod_zpow_pow_eq_laurentMonomial G n hn c0)
    rw [AddValuation.map_pow, hg1, hext, hq, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, nsmul_eq_mul,
      nsmul_eq_mul] at this
    exact this
  have hmg' : (m : ℤ) * g1 = e * q := by exact_mod_cast hmg
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hmq : (m : ℤ) * a0 ≤ q := by
    have : (e : ℤ) * (m * a0) ≤ e * q := by
      rw [← hmg']
      have := mul_le_mul_of_nonneg_left hea hm'.le
      linarith
    exact le_of_mul_le_mul_left this he'
  obtain ⟨-, f0, hf00, hf0eq⟩ := hphiK
  obtain ⟨cu, hcu0, hcu, hcui, hl'eq⟩ := isLocalGeneratorAt_eq_unit_mul hlR₀ hl' hl0
  have hμc : μ cu = ((0 : ℤ) : WithTop ℤ) := val_eq_zero_of_nonneg_of_inv_nonneg hcu0 ((hdOX cu hcu).1) ((hdOX _ hcui).1)
  refine ⟨f0, hf00, ?_⟩
  have hf0' : μ (l * D f0) = μ f0 + (a0 : WithTop ℤ) := by
    simpa [Derivation.smul_apply, smul_eq_mul] using hf0eq
  show m • μ (l' * D f0) ≤ m • μ f0 + μ g
  rw [hμg, hq, hl'eq, mul_assoc, AddValuation.map_mul μ cu (l * D f0), hμc, hf0']
  obtain ⟨w, hw⟩ := val_eq_intCast_of_ne_zero μ hf00
  rw [hw, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add]
  refine WithTop.coe_le_coe.2 ?_
  rw [nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  linarith

end Foliation.Curves.GlobalStep
