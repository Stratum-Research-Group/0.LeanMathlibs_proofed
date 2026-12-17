import Foliation.Curves.GlobalStep.BlowupCentreAssembly

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels

universe u

theorem addValuation_eq_of_ratio_mem {k K : Type u} [Field k] [Field K] [Algebra k K] {ν : AddValuation K (WithTop ℤ)}
    {E : Subalgebra k K} (hE : ∀ z ∈ E, 0 ≤ ν z) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : x / y ∈ E)
    (h2 : y / x ∈ E) : ν x = ν y :=
  le_antisymm (addValuation_le_of_eq_mul (hE _ h2) (by field_simp)) (addValuation_le_of_eq_mul (hE _ h1) (by field_simp))

theorem principalisationByDescentBlowup_of_rootScaledDerivationPreservesKummerNormalisation (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hEx : KummerChartExists.{u}) (hSp : ChartsWithGeneratorCover.{u}) (hCE : DivisorValuationExtendsToChart.{u}) :
    PrincipalisationByDescentBlowup.{u} := by
  intro k K _ _ _ _ D X W V hX hW hV m hm hG a ha aK hB k₀ hk0
  classical
  have := perfectBaseField_of_charZero' k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨hcZ, hcos, hnnI⟩ := isCosupportedInNonGoodLocus_bracketInvariantIdeal_isCosupportedIn hV ha hB k₀
  obtain ⟨-, -, -, hW'', -, hV''⟩ := closureIdealBlowupIsModel k K D X W V hX hW hV.1 (bracketInvariantIdeal aK k₀) hcZ
  have hWv := isVariety_of_isPrincipalizingBlowupModel hX.1 hW
  have hW''v := isVariety_of_isPrincipalizingBlowupModel hX.1 hW''

  have hex : ∀ R'' : Subalgebra k K, ∃ d : Subalgebra k K × K × (ℕ → K) × K, R'' ∈ normalizedBlowup V (bracketInvariantIdeal aK k₀) →
      d.1 ∈ V ∧ Dominates R'' d.1 ∧ IsLocalSubalgebra R'' ∧ IsDeltaLocalEquation D X W m d.1 d.2.1 ∧
      (∀ j ≤ k₀, d.2.2.1 j ≠ 0 ∧ spanIn R'' (aK j d.1) = spanIn R'' {d.2.2.1 j}) ∧
      d.2.2.2 ≠ 0 ∧ spanIn R'' (bracketSumProdErase aK k₀ d.1) = spanIn R'' {d.2.2.2} := by
    intro R''
    by_cases hR'' : R'' ∈ normalizedBlowup V (bracketInvariantIdeal aK k₀)
    · obtain ⟨R, hR, hdom, hpt, -, -, hprinc, n, hn0, hnn⟩ := nbl_bracketInvariantIdeal_pullback_principal hX hW hV ha hB k₀ hR''
      obtain ⟨G, hGe⟩ := hG R hR
      have he : ∀ j, ∃ ej : K, j ≤ k₀ → ej ≠ 0 ∧ spanIn R'' (aK j R) = spanIn R'' {ej} := by
        intro j
        by_cases hj : j ≤ k₀
        · obtain ⟨ej, hej0, hejs⟩ := hprinc j hj
          exact ⟨ej, fun _ => ⟨hej0, congrArg (fun M : Submodule R'' K => (M : Set K)) hejs⟩⟩
        · exact ⟨1, fun h => absurd h hj⟩
      choose e he using he
      exact ⟨(R, G, e, n), fun _ => ⟨hR, hdom, (hb.pt hpt).1, hGe, fun j hj => he j hj, hn0,
        congrArg (fun M : Submodule R'' K => (M : Set K)) hnn⟩⟩
    · exact ⟨(⊤, 1, fun _ => 1, 1), fun h => absurd h hR''⟩
  choose dat hdat using hex
  set tt : Subalgebra k K → K := fun R'' =>
    (dat R'').2.1 * (dat R'').2.2.2 / ∏ j ∈ Finset.range (k₀ + 1), (dat R'').2.2.1 j with htt
  have htt0 : ∀ R'' ∈ normalizedBlowup V (bracketInvariantIdeal aK k₀), tt R'' ≠ 0 := by
    intro R'' hR''
    obtain ⟨-, -, -, hGe, he, hn0, -⟩ := hdat R'' hR''
    refine div_ne_zero (mul_ne_zero hGe.1 hn0) (Finset.prod_ne_zero_iff.2 (fun j hj => ?_))
    exact (he j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).1
  set cc : Subalgebra k K → ℤ := fun E =>
    if h : ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) then
      WithTop.untopD 0 ((Classical.choose h) (tt E)) else 0 with hcc
  have hccν : ∀ E : Subalgebra k K, ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) → tt E ≠ 0 →
      ν (tt E) = (cc E : WithTop ℤ) := by
    intro E ν hν ht0
    have h : ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) := ⟨ν, hν⟩
    simp only [hcc, dif_pos h]
    rw [isNormalizedValuationOf_unique' hν (Classical.choose_spec h) (tt E)]
    obtain ⟨z, hz⟩ := exists_int_val_eq_of_ne_zero (Classical.choose h) ht0
    rw [hz]; rfl
  have hVvar : ∀ R ∈ V, IsNormalVariety V := fun R hR => (isVarietyOfIsOpen k) K V W hWv hV.1 ⟨R, hR⟩

  have hcmp : ∀ R'' ∈ normalizedBlowup V (bracketInvariantIdeal aK k₀), ∀ E ∈ normalizedBlowup V (bracketInvariantIdeal aK k₀), R'' ≤ E →
      ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) → ν (tt R'') = ν (tt E) := by
    intro R'' hR'' E hE hRE ν hν
    obtain ⟨hR, hdom, hloc, hGe, he, hn0, hn⟩ := hdat R'' hR''
    obtain ⟨hRE', hdomE, hlocE, hGeE, heE, hnE0, hnE⟩ := hdat E hE
    have hVv := hVvar _ hR
    have hmono : (dat R'').1 ≤ (dat E).1 := centre_mono_of_le hVv hRE hlocE hR hRE' hdom hdomE
    have hEpos : ∀ z ∈ E, 0 ≤ ν z := fun z hz => (mem_iff_val_nonneg hν z).1 hz
    have hspan : ∀ J : IdealSheaf k K, IsCoherentIdeal V J → spanIn E (spanIn R'' (J (dat R'').1)) = spanIn E (J (dat E).1) := by
      intro J hJ
      rw [(ChartProperties.idealSheafAxioms k).gen hVv hJ hR hRE' hmono, spanIn_over_larger_of_spanIn hRE, spanIn_over_larger_of_spanIn hdomE.1]
    have hej : ∀ j ≤ k₀, ν ((dat R'').2.2.1 j) = ν ((dat E).2.2.1 j) := by
      intro j hj
      apply addValuation_eq_of_spanIn_eq hEpos
      rw [← spanIn_over_larger_of_spanIn hRE {(dat R'').2.2.1 j}, ← (he j hj).2, hspan _ (hB j).1, (heE j hj).2]
    have hnn : ν (dat R'').2.2.2 = ν (dat E).2.2.2 := by
      apply addValuation_eq_of_spanIn_eq hEpos
      rw [← spanIn_over_larger_of_spanIn hRE {(dat R'').2.2.2}, ← hn, hspan _ hnnI, hnE]
    have hGG : ν (dat R'').2.1 = ν (dat E).2.1 := by
      obtain ⟨u1, u2⟩ := isDeltaLocalEquation_ratio_isUnit hX hW hm (hV.1.1 hRE') (isDeltaLocalEquation_mono hGe hmono) hGeE
      exact addValuation_eq_of_ratio_mem hEpos hGe.1 hGeE.1 (hdomE.1 u1) (hdomE.1 u2)
    exact addValuation_div_congr ν (by rw [AddValuation.map_mul, AddValuation.map_mul, hGG, hnn])
      (addValuation_prod_congr ν _ _ _ (fun j hj => hej j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))))

  have hL2 := preGoodOfOrderBoundsOnDivisor k K D X (normalizedBlowup W (extendByClosure V (bracketInvariantIdeal aK k₀))) (normalizedBlowup V (bracketInvariantIdeal aK k₀)) hX.1 hW'' hV'' m hm cc tt
    (fun E hE hEV hnZ => ?hoff)
    (fun R'' hR'' => ⟨htt0 R'' hR'', fun E hE hRE ν hν => by
      have hEV := mem_open_of_generisation hW''v hV'' hR'' hE.1 hRE
      rw [hcmp R'' hR'' E hEV hRE ν hν]; exact hccν E ν hν (htt0 E hEV)⟩)
    (fun E hE hEV hEZ ν hν OX hOX hd l hl f hf => by
      obtain ⟨hR, hdom, hloc, hGe, he, hn0, hn⟩ := hdat E hEV
      rw [← hccν E ν hν (htt0 E hEV)]
      exact addValuation_inequality_localEquation_nbl_bracketInvariantIdeal hCE h1 hEx hSp hX hW hV hm hG ha hB k₀ hk0 hE hEV hloc hEZ.2 hR hdom hGe _ _ he hn0 hn hν
        hOX hd hl f hf)
    (fun μ hμ R'' hR'' hcR hZ OX hOX hd l hl => by
      obtain ⟨hR, hdom, hloc, hGe, he, hn0, hn⟩ := hdat R'' hR''
      have hRZ : (dat R'').1 ∈ preimageNonGoodLocus D X W := by
        obtain ⟨-, R₀, hR₀, hd₀, hnlc⟩ := hZ
        obtain ⟨R₀', hR₀', hd₀'⟩ := exists_centre_of_isPrincipalizingBlowupModel hW (hV.1.1 hR)
        have : R₀' = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hX.1 hR₀' hR₀ hloc (dominates_trans' hdom hd₀') hd₀
        exact ⟨hV.1.1 hR, R₀', hR₀', hd₀', this ▸ hnlc⟩
      exact orderOfDerivationLE_localEquation_nbl_bracketInvariantIdeal hEx hSp hX hW hV hm hG ha hB k₀ hR hdom hGe _ _ he hn0 hn hμ hcR hRZ hOX hd hl)
  case hoff =>
    simp only [hcc]
    split_ifs with h
    · obtain ⟨hR, hdom, hloc, hGe, he, hn0, hn⟩ := hdat E hEV
      set RE := (dat E).1
      have hRnZ : RE ∉ preimageNonGoodLocus D X W := by
        rintro ⟨-, R₀, hR₀, hd₀, hnlc⟩
        exact hnZ ⟨hE.1, R₀, hR₀, dominates_trans' hdom hd₀, hnlc⟩
      obtain ⟨hGu, hGu'⟩ := isDeltaLocalEquation_unit_of_not_mem_preimageNonGoodLocus hX hW (hV.1.1 hR) hRnZ hGe
      have hν := Classical.choose_spec h
      set ν := Classical.choose h
      have hEpos : ∀ z ∈ E, 0 ≤ ν z := fun z hz => (mem_iff_val_nonneg hν z).1 hz

      obtain ⟨R00, hR00, hd00⟩ := exists_centre_of_isPrincipalizingBlowupModel hW (hV.1.1 hR)
      have hlc : InLogCanonicalLocus k D R00 := by by_contra hn'; exact hRnZ ⟨hV.1.1 hR, R00, hR00, hd00, hn'⟩
      have hπ : (1 : K) ∈ nonGoodLocusIdeal D X R00 := by by_contra hn'; exact ((hX.2.2.1 R00 hR00).2 hn') hlc
      have hpw : (1 : K) ∈ nonGoodIdealPullback D X RE := Submodule.subset_span ⟨R00, hR00, hd00, hπ⟩
      obtain ⟨-, nn, hnn1⟩ := ha.2 RE hR hpw
      rw [one_pow] at hnn1
      have h1aK : ∀ j, (1 : K) ∈ aK j RE := fun j => by
        have := (hB j).2.1 RE hR (Submodule.pow_mem_pow _ hnn1 m)
        rwa [one_pow] at this
      have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.1.2 R hR⟩
      have hunit : ∀ (J : IdealSheaf k K) (x : K), IsCoherentIdeal V J → (1 : K) ∈ J RE → x ≠ 0 → spanIn E (J RE) = spanIn E {x} →
          ν x = 0 := by
        intro J x hJ h1J hx0 hspan
        have hsub : spanIn E (J RE) ⊆ E := spanIn_subset_subalgebra_of_subset (fun y hy =>
          hdom.1 (((ChartProperties.idealSheafAxioms k).at_pt hVV hJ hR).1 hy))
        have hxE : x ∈ E := hsub (by rw [hspan]; exact Submodule.subset_span rfl)
        have h1x : (1 : K) ∈ spanIn E {x} := by rw [← hspan]; exact Submodule.subset_span h1J
        obtain ⟨ρ, hρ⟩ := Submodule.mem_span_singleton.1 h1x
        rw [Subalgebra.smul_def, smul_eq_mul] at hρ
        have h2 : x⁻¹ ∈ E := by rw [show x⁻¹ = ρ from (eq_inv_of_mul_eq_one_left hρ).symm]; exact ρ.2
        exact le_antisymm (by
            have := addValuation_le_of_eq_mul (hEpos _ h2) (show (1 : K) = x⁻¹ * x by field_simp)
            rwa [AddValuation.map_one] at this) (hEpos x hxE)
      have hne : ∀ j ≤ k₀, ν ((dat E).2.2.1 j) = 0 := fun j hj =>
        hunit _ _ (hB j).1 (h1aK j) (he j hj).1 (he j hj).2
      have h1nn : (1 : K) ∈ bracketSumProdErase aK k₀ RE := by
        have := mem_bracketSumProdErase aK k₀ (fun _ => 1) (fun j _ => h1aK j) (le_refl k₀)
        simpa using this
      have hnn0 : ν (dat E).2.2.2 = 0 := hunit _ _ hnnI h1nn hn0 hn
      have hGv : ν (dat E).2.1 = 0 := by
        have := addValuation_eq_of_ratio_mem hEpos hGe.1 one_ne_zero (by rw [div_one]; exact hdom.1 hGu)
          (by rw [one_div]; exact hdom.1 hGu')
        rwa [AddValuation.map_one] at this
      have hprod : ν (∏ j ∈ Finset.range (k₀ + 1), (dat E).2.2.1 j) = 0 := by
        have := addValuation_prod_congr ν (Finset.range (k₀ + 1)) (fun j => (dat E).2.2.1 j) (fun _ => 1)
          (fun j hj => by rw [hne j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), AddValuation.map_one])
        rwa [Finset.prod_const_one, AddValuation.map_one] at this
      have htE : ν (tt E) = 0 := by
        simp only [htt]
        rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_inv, hGv, hnn0, hprod]
        simp
      rw [htE]; rfl
    · rfl
  refine ⟨hcZ, hcos, hL2.1, fun R'' h => principal_pull_on_nbl_bracketInvariantIdeal hEx hSp hX hW hV hm hG ha hB k₀ h,
    fun R'' hR'' e n he hn0 hnn => ⟨prod_generators_div_mem_nbl_bracketInvariantIdeal hX hW hV ha hB k₀ hR'' e n he hn0 hnn, fun R hR hdom G hGe => ?_⟩⟩
  obtain ⟨hR0, hdom0, hloc, hGe0, he0, hn00, hn0'⟩ := hdat R'' hR''
  have hRR0 : R = (dat R'').1 := (ChartProperties.normalVarietyProperties k).dom_eq (hVvar _ hR) hR hR0 hloc hdom hdom0
  subst hRR0
  have hpull : ∀ J : IdealSheaf k K, IsCoherentIdeal V J → pullback V J R'' = spanIn R'' (J (dat R'').1) :=
    fun J _ => (ChartProperties.idealSheafAxioms k).pull_at (hVvar _ hR) hR hloc hdom
  have hej : ∀ j ≤ k₀, spanIn R'' {e j} = spanIn R'' {(dat R'').2.2.1 j} := by
    intro j hj; rw [← (he j hj).2, hpull _ (hB j).1, (he0 j hj).2]
  have hnn' : spanIn R'' {n} = spanIn R'' {(dat R'').2.2.2} := by rw [← hnn, hpull _ hnnI, hn0']
  obtain ⟨u1, u2⟩ := isDeltaLocalEquation_ratio_isUnit hX hW hm (hV.1.1 hR) hGe hGe0
  set U := (G / (dat R'').2.1) * (n / (dat R'').2.2.2) *
    ∏ j ∈ Finset.range (k₀ + 1), ((dat R'').2.2.1 j / e j) with hU
  have hjk : ∀ j ∈ Finset.range (k₀ + 1), j ≤ k₀ := fun j hj => Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hUmem : U ∈ R'' := by
    refine R''.mul_mem (R''.mul_mem (hdom.1 u1) (div_mem_of_spanIn_eq hn00 hnn')) (R''.prod_mem (fun j hj => ?_))
    exact div_mem_of_spanIn_eq (he j (hjk j hj)).1 (hej j (hjk j hj)).symm
  have hUinv : U⁻¹ ∈ R'' := by
    rw [hU, mul_inv, mul_inv, ← Finset.prod_inv_distrib]
    refine R''.mul_mem (R''.mul_mem ?_ ?_) (R''.prod_mem (fun j hj => ?_))
    · rw [inv_div]; exact hdom.1 u2
    · rw [inv_div]; exact div_mem_of_spanIn_eq hn0 hnn'.symm
    · rw [inv_div]; exact div_mem_of_spanIn_eq (he0 j (hjk j hj)).1 (hej j (hjk j hj))
  have hU0 : U ≠ 0 := by
    rw [hU]
    refine mul_ne_zero (mul_ne_zero (div_ne_zero hGe.1 hGe0.1) (div_ne_zero hn0 hn00))
      (Finset.prod_ne_zero_iff.2 (fun j hj => div_ne_zero (he0 j (hjk j hj)).1 (he j (hjk j hj)).1))
  have heq : G * n / ∏ j ∈ Finset.range (k₀ + 1), e j = U * tt R'' := by
    simp only [hU, htt]
    have hp1 : (∏ j ∈ Finset.range (k₀ + 1), e j) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun j hj => (he j (hjk j hj)).1)
    have hp2 : (∏ j ∈ Finset.range (k₀ + 1), (dat R'').2.2.1 j) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun j hj => (he0 j (hjk j hj)).1)
    rw [Finset.prod_div_distrib]
    field_simp [hGe0.1, hn00]
  rw [heq]
  exact isDeltaLocalEquation_unit_mul (hL2.2 R'' hR'') hU0 hUmem hUinv

end Foliation.Curves.GlobalStep
