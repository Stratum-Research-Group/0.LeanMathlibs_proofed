import Foliation.AllRanks.Local.TerminalCase.IntegralityOverPolynomialLift
import Foliation.AllRanks.Local.TerminalCase.Saturation

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open IsLocalRing Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists Statement TowerCharts TerminalCase Slicing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}

theorem isAlgebraic_over_chartVariables (hS : S.IsStandardRings) (hc : c.IsTowerChart) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (z : E) :
    ∃ f : Polynomial (MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S)), f ≠ 0 ∧
      f.eval₂ (CodimOne.CurvesInputs.chartVariablesAeval S c M).toRingHom z = 0 := by
  have hP := hasSettingValuationFacts_of_toIsStandardRings hS
  have hind := CodimOne.CurvesInputs.algebraicIndependent_chartVariables_transcendentalCoordLifts_of_isStdRg hS hP.c1L1 hP.c1L7 regularSystemOfParametersAlgebraicIndependent hc hM
  have htb : IsTranscendenceBasis k (Sum.elim (CodimOne.CurvesInputs.chartVariables S c M) (CodimOne.CurvesInputs.transcendentalCoordLifts S)) := by
    refine hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
    refine (Cardinal.lift_le.2 (CodimOne.CurvesInputs.trdeg_E_le_e_add_card_Idx_of_coefficientFieldLifts_of_isStdRg hS hP.b2L1)).trans (le_of_eq ?_)
    rw [Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast]
    congr 1
    have h1 := CodimOne.CurvesInputs.natCard_chartVariableIndex S
    rw [Nat.card_eq_fintype_card] at h1
    simp only [Fintype.card_sum, Fintype.card_fin] at h1 ⊢
    omega
  have hle : Algebra.adjoin k (Set.range (Sum.elim (CodimOne.CurvesInputs.chartVariables S c M) (CodimOne.CurvesInputs.transcendentalCoordLifts S))) ≤ CodimOne.CurvesInputs.chartVariablesAlgebra S c M := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨v | j, rfl⟩
    · exact ⟨MvPolynomial.X v, MvPolynomial.aeval_X _ _⟩
    · exact CodimOne.CurvesInputs.mem_chartVariablesAlgebra_of_mem_liftedRationalFunctionField c M (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
  obtain ⟨g, hg0, hgz⟩ := (htb.isAlgebraic.isAlgebraic z).tower_top_of_subalgebra_le hle
  have hsurj : Function.Surjective (CodimOne.CurvesInputs.chartVariablesAevalToAlgebra S c M) := by
    rintro ⟨_, p, rfl⟩; exact ⟨p, rfl⟩
  obtain ⟨f, rfl⟩ := Polynomial.map_surjective _ hsurj g
  refine ⟨f, fun h => hg0 (by rw [h, Polynomial.map_zero]), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hgz
  exact hgz

noncomputable def chartPolynomialHom (hS : S.IsStandardRings) (hc : c.IsTowerChart) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S) →+* S.chartScaledHenselization c M :=
  (Subalgebra.inclusion ((le_of_eq (CodimOne.CurvesInputs.chartPolynomialLocalization_eq_ClW_chartVariablesAlgebra_of_isStdRg hS (hasSettingValuationFacts_of_toIsStandardRings hS).c1L7 hc hM).symm).trans
    (CodimOne.CurvesInputs.chartPolynomialLocalization_le_R hS (hasSettingValuationFacts_of_toIsStandardRings hS).c1L7 hc hM))).toRingHom.comp (CodimOne.CurvesInputs.chartVariablesAevalToClW hS (hasSettingValuationFacts_of_toIsStandardRings hS).c1L7 hc hM)

theorem chartPolynomialHom_flat (hS : S.IsStandardRings) (hc : c.IsTowerChart) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : (chartPolynomialHom hS hc hM).Flat := by
  have hP := hasSettingValuationFacts_of_toIsStandardRings hS
  have hind := CodimOne.CurvesInputs.R_localIndEtale_over_chartPolynomialLocalization hS hP.c1L1 hP.c1L7 regularSystemOfParametersAlgebraicIndependent Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds hc hM
    (CodimOne.CurvesInputs.chartPolynomialLocalization_le_R hS hP.c1L7 hc hM)
  obtain ⟨-, -, hreg, -⟩ := CodimOne.CurvesInputs.chartPolynomialLocalization_isRegularLocalDomain_of_isStdRg hS hP.c1L1 hP.c1L7 regularSystemOfParametersAlgebraicIndependent hc hM
  have h2 : (Subalgebra.inclusion (CodimOne.CurvesInputs.chartPolynomialLocalization_le_R hS hP.c1L7 hc hM)).toRingHom.Flat := by
    letI := (Subalgebra.inclusion (CodimOne.CurvesInputs.chartPolynomialLocalization_le_R hS hP.c1L7 hc hM)).toRingHom.toAlgebra
    have := faithfullyFlat_of_localIndEtale hind
    exact (inferInstance : Module.Flat (S.chartPolynomialLocalization c M) (S.chartScaledHenselization c M))
  have h1 : (CodimOne.CurvesInputs.chartVariablesAevalToClW hS hP.c1L7 hc hM).Flat := by
    letI := (CodimOne.CurvesInputs.chartVariablesAevalToClW hS hP.c1L7 hc hM).toAlgebra
    haveI := CodimOne.CurvesInputs.isLocalization_atPrime_ker_constantCoeff_ClW_of_isStdRg hS hP.c1L1 hP.c1L7 regularSystemOfParametersAlgebraicIndependent hc hM
    exact IsLocalization.flat _ (RingHom.ker (MvPolynomial.constantCoeff :
      MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S) →+* CodimOne.CurvesInputs.liftedRationalFunctionField S)).primeCompl
  have h3 : (Subalgebra.equivOfEq _ _ (CodimOne.CurvesInputs.chartPolynomialLocalization_eq_ClW_chartVariablesAlgebra_of_isStdRg hS hP.c1L7 hc hM).symm).toRingEquiv.toRingHom.Flat :=
    RingHom.Flat.of_bijective (Subalgebra.equivOfEq _ _ (CodimOne.CurvesInputs.chartPolynomialLocalization_eq_ClW_chartVariablesAlgebra_of_isStdRg hS hP.c1L7 hc hM).symm).bijective
  exact (h1.comp h3).comp h2

theorem eq_comap_chartPolynomialHom_of_height_one (hS : S.IsStandardRings) (hc : c.IsTowerChart) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (P : Ideal (S.chartScaledHenselization c M)) [P.IsPrime]
    (hP1 : P.height = 1) (Q₁ : Ideal (MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S))) (hQ : Q₁.IsPrime) (h0 : Q₁ ≠ ⊥)
    (hle : Q₁ ≤ P.comap (chartPolynomialHom hS hc hM)) : Q₁ = P.comap (chartPolynomialHom hS hc hM) := by
  by_contra hne
  letI := (chartPolynomialHom hS hc hM).toAlgebra
  haveI : Module.Flat (MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S)) (S.chartScaledHenselization c M) := chartPolynomialHom_flat hS hc hM
  haveI : Algebra.HasGoingDown (MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S)) (S.chartScaledHenselization c M) := Algebra.HasGoingDown.of_flat
  haveI : P.LiesOver (P.comap (chartPolynomialHom hS hc hM)) := ⟨rfl⟩
  obtain ⟨P₁, hlt, hp, hl⟩ := Ideal.exists_ideal_lt_liesOver_of_lt (p := Q₁) (q := P.comap (chartPolynomialHom hS hc hM)) P
    (lt_of_le_of_ne hle hne)
  have hP10 : P₁ ≠ ⊥ := by
    intro hb
    apply h0
    rw [hl.over, hb]
    refine Ideal.comap_bot_of_injective _ fun a b h => ?_
    exact (CodimOne.CurvesInputs.algebraicIndependent_chartVariables_over_liftedRationalFunctionField_of_isStdRg hS (hasSettingValuationFacts_of_toIsStandardRings hS).c1L1 (hasSettingValuationFacts_of_toIsStandardRings hS).c1L7 regularSystemOfParametersAlgebraicIndependent hc hM :
      Function.Injective (CodimOne.CurvesInputs.chartVariablesAeval S c M)) (congrArg Subtype.val h)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.2 hP10)
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hP1] at h2
  have h3 : (1 : ℕ∞) ≤ P₁.height := le_trans le_add_self h1
  have h4 : (1 : ℕ∞) + 1 ≤ 1 := le_trans (add_le_add_left h3 1) h2
  exact absurd h4 (by decide)

theorem mem_logDerivations_of_tst_mem (hG : IsGradedStandard S) {t : Finset E} (ht : Algebra.adjoin k (t : Set E) = normalizationInParams S) {g : E}
    (hg : g ∈ normalizationInParams S) (Y : Derivation k E E) (h : ∀ q, testValues S t Y q ∈ normalizationInParams S) : Y ∈ logDerivations (adjoinInverse (normalizationInParams S) g) (boundaryParamSet S) := by
  have hXB : ∀ z ∈ normalizationInParams S, Y z ∈ adjoinInverse (normalizationInParams S) g := fun z hz =>
    derivation_mem_of_mem_adjoin _ _ (fun x hx => le_adjoinInverse _ _ (ht ▸ Algebra.subset_adjoin hx))
      (fun x hx => le_adjoinInverse _ _ (h (.inl ⟨x, hx⟩))) (ht ▸ hz)
  refine ⟨fun z hz => derivation_mem_of_mem_adjoin _ _ (fun x hx => Algebra.subset_adjoin hx) (fun x hx => ?_) hz, ?_⟩
  · rcases hx with hx | hx
    · exact hXB x hx
    · rw [Set.mem_singleton_iff.1 hx, Derivation.leibniz_inv, smul_eq_mul]
      exact (adjoinInverse (normalizationInParams S) g).mul_mem
        ((adjoinInverse (normalizationInParams S) g).neg_mem ((adjoinInverse (normalizationInParams S) g).pow_mem (inv_mem_adjoinInverse _ _) 2)) (hXB g hg)
  · rintro x ⟨i, hi, rfl⟩
    refine ⟨_, le_adjoinInverse _ _ (h (.inr ⟨i, hi⟩)), ?_⟩
    show Y (S.regularParams i) = S.regularParams i * (Y (S.regularParams i) / S.regularParams i)
    rw [mul_div_cancel₀ _ (param_ne_zero_of_isGradedStandard hG i hi)]

theorem derivation_eq_zero_of_tst_eq_zero (hS : S.IsStandardRings) {t : Finset E} (ht : Algebra.adjoin k (t : Set E) = normalizationInParams S)
    (Y : Derivation k E E) (h : ∀ q, testValues S t Y q = 0) : Y = 0 := by
  refine derivation_eq_zero_of_forall_mem_A hS _ fun a ha => ?_
  have hz : a ∈ Algebra.adjoin k (t : Set E) := ht ▸ A_le_Ash hS ha
  clear ha
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact h (.inl ⟨x, hx⟩)
  | algebraMap r => exact Derivation.map_algebraMap _ r
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem exists_common_denominator_outside_prime (A : Subalgebra k E) (q : Ideal A) (hq : q.IsPrime) {ι : Type*} [Fintype ι] (z : ι → E)
    (hz : ∀ i, z i ∈ Statement.RationalCharts.localizationAt A q) : ∃ s : A, s ∉ q ∧ ∀ i, (s : E) * z i ∈ A := by
  classical
  choose a b hb he using fun i => (mem_localizationAt_iff A q hq _).1 (hz i)
  haveI := hq
  refine ⟨∏ i, b i, q.primeCompl.prod_mem fun i _ => hb i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), he i]
  push_cast
  rw [mul_right_comm, mul_div_cancel₀ _ (Slicing.coe_ne_zero_of_not_mem_prime A q hq (hb i))]
  exact A.mul_mem (a i).2 (A.prod_mem fun j _ => (b j).2)

set_option maxHeartbeats 1000000 in

theorem coeff_mem_localization_at_height_one_off_boundary : CoeffsInLocalizationAtHeightOne (k := k) (Ω := Ω) (E := E) := by
  classical
  intro S Ξ _ _ TS hT CS hCS cc hY P hPp hP1 hxP
  have hG := hT.isStdG
  have hS := hG.toIsStandardRings
  have hPB := hasSettingValuationFacts_of_toIsStandardRings hS
  obtain ⟨hm, hDn, -⟩ := hCS.meetsRules
  have hc : CS.chart.IsTowerChart := hm.1
  have hM : ∀ i, TS.chartExponents CS.completionExponent i ∈ divisibleValueGroup S.residueField := fun i => RuleLists.mem_divisibleValueGroup_of_mem_Lat hc (hm.2.2.2.2.2.2.2.1 i).2.1.1
  obtain ⟨⟨hg, hPl, hh, hdet, hXL, hsat⟩, hgm⟩ := hCS.saturatingElement_spec
  obtain ⟨mp, hmp, -⟩ := hCS.exists_primitiveRoot
  have hL := hCS.ruleList_spec.1
  haveI := hPp
  set R : Subalgebra k E := S.chartScaledHenselization CS.chart (TS.chartExponents CS.completionExponent) with hR
  let P' : Ideal R := P
  haveI : P'.IsPrime := hPp
  set W : Subalgebra k E := Statement.RationalCharts.localizationAt R P' with hW
  have hRW : R ≤ W := Slicing.le_localizationAt R P' hPp
  haveI : IsLocalRing W := Slicing.isLocalRing_localizationAt R P' hPp
  have hWinv : ∀ r : R, r ∉ P' → (r : E)⁻¹ ∈ W := fun r hr =>
    (mem_localizationAt_iff R P' hPp _).2 ⟨1, r, hr, by simp⟩
  have hmaxR : ∀ r : R, Subalgebra.inclusion hRW r ∈ maximalIdeal W ↔ r ∈ P' := fun r => by
    letI := (Subalgebra.inclusion hRW).toRingHom.toAlgebra
    haveI := Slicing.isLocalization_localizationAt R P' hPp
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff W P' r
  have hunit : ∀ (w : W), (w : E) ≠ 0 → (w : E)⁻¹ ∈ W → w ∉ maximalIdeal W := fun w h0 hi hw =>
    hw (IsUnit.of_mul_eq_one (⟨_, hi⟩ : W) (Subtype.ext (mul_inv_cancel₀ h0)))
  have hxR : ∀ j, S.chartMonomialCoord CS.chart j ∈ R := fun j => chartMonomialCoord_mem_towerRing hS hPB.c1L7 hc j
  have hxW : ∀ j, (S.chartMonomialCoord CS.chart j)⁻¹ ∈ W := fun j => by
    have := hxP j
    rw [toSubalgebraOrZero_of_mem (H := CS.finalChart) (hxR j)] at this
    exact hWinv ⟨_, hxR j⟩ this
  have hxW1 : ∀ j, S.chartMonomialCoord CS.chart j ∈ W := fun j => hRW (hxR j)
  have hAR : normalizationInParams S ≤ R := ash_le_R_of_meetsRules hS hL hM hm
  have hAW : normalizationInParams S ≤ W := hAR.trans hRW
  let q : Ideal (normalizationInParams S) := (maximalIdeal W).comap (Subalgebra.inclusion hAW).toRingHom
  have hq : q.IsPrime := Ideal.comap_isPrime _ _
  set B : Subalgebra k E := Statement.RationalCharts.localizationAt (normalizationInParams S) q with hB
  have hAB : normalizationInParams S ≤ B := Slicing.le_localizationAt _ q hq
  have hWu : ∀ w : W, w ∉ maximalIdeal W → (w : E)⁻¹ ∈ W := fun w hw => by
    obtain ⟨v, hv⟩ := (not_not.1 hw : IsUnit w).exists_right_inv
    rw [← eq_inv_of_mul_eq_one_right (congrArg Subtype.val hv : (w : E) * v = 1)]; exact v.2
  have hBW : B ≤ W := fun z hz => by
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff _ q hq _).1 hz
    rw [div_eq_mul_inv]
    exact W.mul_mem (hAW a.2) (hWu ⟨b, hAW b.2⟩ hb)
  have hinv : ∀ z ∈ B, z⁻¹ ∈ W → z⁻¹ ∈ B := by
    intro z hz hi
    by_cases h0 : z = 0
    · rw [h0, inv_zero]; exact B.zero_mem
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff _ q hq _).1 hz
    have hb0 := Slicing.coe_ne_zero_of_not_mem_prime _ q hq hb
    have ha0 : (a : E) ≠ 0 := fun h => h0 (by rw [h, zero_div])
    refine (mem_localizationAt_iff _ q hq _).2 ⟨b, a, hunit ⟨a, hAW a.2⟩ ha0 ?_, by rw [inv_div]⟩
    have e : (a : E)⁻¹ = ((a : E) / b)⁻¹ * (b : E)⁻¹ := by field_simp
    show (a : E)⁻¹ ∈ W
    rw [e]; exact W.mul_mem hi (hWu ⟨b, hAW b.2⟩ hb)
  have hgA : CS.saturatingElement ∈ normalizationInParams S := A_le_Ash hS (memRingOutsidePrime_mem_A hg)
  have hgW : CS.saturatingElement⁻¹ ∈ W := by
    obtain ⟨v, -, -, hvi, b, he⟩ := exists_unit_mul_monomial_of_mem_monomialsPlus hS hPB hL hM hm hgm hg
    rw [he, mul_inv, ← Finset.prod_inv_distrib]
    exact W.mul_mem (hRW hvi) (W.prod_mem fun j _ => by rw [← inv_pow]; exact W.pow_mem (hxW j) _)
  have hA'B : adjoinInverse (normalizationInParams S) CS.saturatingElement ≤ B := Algebra.adjoin_le (by
    rintro x (hx | hx)
    · exact hAB hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hinv _ (hAB hgA) hgW)
  have hA0W : adjoinInverse S.affineRing CS.saturatingElement ≤ W := Algebra.adjoin_le (by
    rintro x (hx | hx)
    · exact hAW (A_le_Ash hS hx)
    · rw [Set.mem_singleton_iff.1 hx]; exact hgW)
  haveI : IsLocalRing B := Slicing.isLocalRing_localizationAt _ q hq
  haveI : IsNoetherianRing B := Slicing.isNoetherianRing_localizationAt _ q hq (Ash_fg hG)
  haveI : IsIntegrallyClosed B := Slicing.isIntegrallyClosed_localizationAt _ q hq (isIntegrallyClosed_Ash hS)
  have hmB : (maximalIdeal W).comap (Subalgebra.inclusion hBW).toRingHom = maximalIdeal B := by
    refine le_antisymm (le_maximalIdeal (Ideal.comap_isPrime _ _).ne_top) fun b hb => ?_
    by_contra hn
    have h0 : (b : E) ≠ 0 := fun h => hn (by
      rw [(Subtype.ext h : b = 0)]; exact Ideal.zero_mem _)
    exact hb (IsUnit.of_mul_eq_one (⟨_, hinv _ b.2 (hWu ⟨b, hBW b.2⟩ hn)⟩ : B) (Subtype.ext (mul_inv_cancel₀ h0)))
  let φ : MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S) →+* W := (Subalgebra.inclusion hRW).toRingHom.comp (chartPolynomialHom hS hc hM)
  have hcom : (maximalIdeal W).comap φ = P'.comap (chartPolynomialHom hS hc hM) := Ideal.ext fun a => hmaxR _
  have hpr : (maximalIdeal B).IsPrincipal :=
    maximalIdeal_isPrincipal_of_height_le_one B W hBW (maximalIdeal W) hmB φ
      (CodimOne.CurvesInputs.algebraicIndependent_chartVariables_over_liftedRationalFunctionField_of_isStdRg hS hPB.c1L1 hPB.c1L7 regularSystemOfParametersAlgebraicIndependent hc hM :
        Function.Injective (CodimOne.CurvesInputs.chartVariablesAeval S CS.chart (TS.chartExponents CS.completionExponent)))
      (fun a => chartVariables_isIntegral hS hM hm hDn hmp B W (hPl.trans hA'B) hRW hxW hinv a)
      (fun z => isAlgebraic_over_chartVariables hS hc hM z)
      (fun Q₁ h1 h2 h3 => by rw [hcom] at h3 ⊢; exact eq_comap_chartPolynomialHom_of_height_one hS hc hM P' hP1 Q₁ h1 h2 h3)

  obtain ⟨t, ht⟩ := Ash_fg hG
  have htA : ∀ a : t, (a : E) ∈ normalizationInParams S := fun a => ht ▸ Algebra.subset_adjoin a.2
  have hn0 : ∀ i : {i : Fin S.dim // (i : ℕ) < S.numRoots}, S.regularParams i ≠ 0 := fun i => param_ne_zero_of_isGradedStandard hG i.1 i.2
  have htst : ∀ l qq, testValues S t (TS.derivBasis l) qq ∈ B := by
    rintro l (a | i)
    · exact hA'B ((hXL l).1 _ (le_adjoinInverse _ _ (htA a)))
    · obtain ⟨w, hw, he⟩ := (hXL l).2 _ ⟨i.1, i.2, rfl⟩
      show TS.derivBasis l (S.regularParams i) / S.regularParams i ∈ _
      rw [he, mul_div_cancel_left₀ _ (hn0 i)]; exact hA'B hw
  let c' : Fin TS.ρ → E := fun l => ∑ j, cc j * S.liftedMonomial (TS.frame.frameExponent j) * TS.frameLift j l
  have hYe : (∑ j, cc j • TS.frameDeriv j) = ∑ l, c' l • TS.derivBasis l := by
    simp only [TerminalSettingData.frameDeriv, c', Finset.smul_sum, Finset.sum_smul, smul_smul, mul_assoc]
    exact Finset.sum_comm
  rw [hYe] at hY
  have hc' : ∀ l, c' l ∈ W := by
    refine mem_of_saturated_relations B W hBW hpr (fun l qq => (⟨_, htst l qq⟩ : B)) (fun d hd => ?_) (fun d hd => ?_) c' ?_
    · exact hT.derivBasis_linearIndependent d (derivation_eq_zero_of_tst_eq_zero hS ht _ fun qq => by rw [testValues_sum_smul]; exact hd qq)
    · obtain ⟨s, hs, hsd⟩ := exists_common_denominator_outside_prime (normalizationInParams S) q hq _ hd
      have h1 := hsat (fun j => s * d j) (mem_logDerivations_of_tst_mem hG ht hgA _ fun qq => by
        rw [testValues_sum_smul]
        have := hsd qq
        rw [Finset.mul_sum] at this
        simpa only [mul_assoc] using this)
      intro j
      have hs0 := Slicing.coe_ne_zero_of_not_mem_prime _ q hq hs
      have e : d j = (s : E)⁻¹ * (s * d j) := by rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
      rw [e]
      exact B.mul_mem ((mem_localizationAt_iff _ q hq _).2 ⟨1, s, hs, by simp⟩) (hA'B (h1 j))
    · intro qq
      show ∑ j, c' j * testValues S t (TS.derivBasis j) qq ∈ W
      rw [← testValues_sum_smul]
      rcases qq with a | i
      · exact hRW (hY.1 _ (hAR (htA a)))
      · obtain ⟨w, hw, he⟩ := hY.2 (S.scaledParam (TS.chartExponents CS.completionExponent) i) (Or.inr ⟨i.1, i.2, rfl⟩)
        have hMi := (hm.2.2.2.2.2.2.2.1 i.1).2.1
        have hXR : S.liftedMonomial (TS.chartExponents CS.completionExponent i) ∈ R := CodimOne.CurvesInputs.up_mem_R_of_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS hPB.c1L7 hc hPB.b2L1 (Nat.zero_le _) hMi.2 _
        have hX0 := RuleLists.X_ne_zero_of_mem_divisibleValueGroup hS hPB.b2L1 (hM i.1)
        have en : S.regularParams i = S.liftedMonomial (TS.chartExponents CS.completionExponent i) * S.scaledParam (TS.chartExponents CS.completionExponent) i := by
          unfold scaledParam; rw [mul_div_cancel₀ _ hX0]
        have ho0 : S.scaledParam (TS.chartExponents CS.completionExponent) i ≠ 0 := fun h => hn0 i (by rw [en, h, mul_zero])
        show (∑ l, c' l • TS.derivBasis l) (S.regularParams i) / S.regularParams i ∈ W
        have e : (∑ l, c' l • TS.derivBasis l) (S.regularParams i) / S.regularParams i =
            w + (S.liftedMonomial (TS.chartExponents CS.completionExponent i))⁻¹ * (∑ l, c' l • TS.derivBasis l) (S.liftedMonomial (TS.chartExponents CS.completionExponent i)) := by
          rw [en, Derivation.leibniz, smul_eq_mul, smul_eq_mul, he]
          field_simp
        rw [e]
        exact W.add_mem (hRW hw) (W.mul_mem (monomial_X_inv_mem_subalgebra hS hc W hxW1 hxW hMi.1) (hRW (hY.1 _ hXR)))
  intro j
  have hcj : cc j ∈ W := by
    have hd0 := hT.frameLift_det_inv_mem.1
    have hadj : ∀ l, TS.frameLift.adjugate l j ∈ W := fun l => by
      let hW' : Matrix (Fin TS.ρ) (Fin TS.ρ) W := fun a b => ⟨TS.frameLift a b, hA0W (hh a b)⟩
      have e1 : TS.frameLift = W.val.toRingHom.mapMatrix hW' := by ext a b; rfl
      rw [e1, ← RingHom.map_adjugate]
      exact (hW'.adjugate l j).2
    have hγ := hCS.exponents_mem_lattice.1 j
    have hX0 := RuleLists.X_ne_zero_of_mem_divisibleValueGroup hS hPB.b2L1 (RuleLists.mem_divisibleValueGroup_of_mem_Lat hc hγ)
    have e2 : ∑ l, c' l * TS.frameLift.adjugate l j = cc j * S.liftedMonomial (TS.frame.frameExponent j) * TS.frameLift.det := by
      simp only [c', Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ i, ∑ l, cc i * S.liftedMonomial (TS.frame.frameExponent i) * TS.frameLift i l * TS.frameLift.adjugate l j =
          cc i * S.liftedMonomial (TS.frame.frameExponent i) * (TS.frameLift * TS.frameLift.adjugate) i j := fun i => by
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
      simp only [this, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [if_neg hi]; simp) (fun h => absurd (Finset.mem_univ j) h)]
      simp
    have e3 : cc j = (∑ l, c' l * TS.frameLift.adjugate l j) * (TS.frameLift.det)⁻¹ * (S.liftedMonomial (TS.frame.frameExponent j))⁻¹ := by
      rw [e2]; field_simp
    rw [e3]
    exact W.mul_mem (W.mul_mem (W.sum_mem fun l _ => W.mul_mem (hc' l) (hadj l)) (hA0W hdet))
      (monomial_X_inv_mem_subalgebra hS hc W hxW1 hxW hγ)
  obtain ⟨a, b, hb, he⟩ := (mem_localizationAt_iff R P' hPp _).1 hcj
  exact ⟨b, hb, by rw [he, mul_div_cancel₀ _ (Slicing.coe_ne_zero_of_not_mem_prime R P' hPp hb)]; exact a.2⟩

end Foliation.AllRanks.Local.TerminalCase
