import Foliation.Curves.GlobalStep.PhiZeroAtCodimOne
import Foliation.Curves.GlobalStep.PhiMinimumFormula
import Foliation.Curves.GlobalStep.PhiUnderFiniteExtension

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section Gen
variable {K : Type u} [Field K]

theorem addValuation_prod_eq_sum (μ : AddValuation K (WithTop ℤ)) {ι : Type*} (s : Finset ι) (f : ι → K) :
    μ (∏ i ∈ s, f i) = ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, AddValuation.map_mul, ih]

theorem addValuation_zpow_of_val_eq (μ : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) {a : ℤ} (ha : μ x = a) (c : ℤ) :
    μ (x ^ c) = ((c * a : ℤ) : WithTop ℤ) := by
  rcases Int.eq_nat_or_neg c with ⟨N, rfl | rfl⟩
  · rw [zpow_natCast, AddValuation.map_pow, ha, ← WithTop.coe_nsmul, nsmul_eq_mul]
  · have hN : μ (x ^ N) = ((N * a : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_pow, ha, ← WithTop.coe_nsmul, nsmul_eq_mul]
    rw [zpow_neg, zpow_natCast, val_inv_eq_neg_of_val_eq μ hN (pow_ne_zero _ hx)]
    congr 1; ring

theorem orderOfDerivationEq_of_projectiveCoordinates {μ : AddValuation K (WithTop ℤ)} {θ : K → K} {m : ℕ} {q : WithTop ℤ}
    (h : Statement.ProjectiveCoordinates.OrderOfDerivationEq μ θ m q) : OrderOfDerivationEq μ θ m q := h

theorem orderOfDerivationEq_congr_val {μ : AddValuation K (WithTop ℤ)} {θ₁ θ₂ : K → K} {m : ℕ} {q : WithTop ℤ}
    (h : ∀ f, μ (θ₁ f) = μ (θ₂ f)) (h1 : OrderOfDerivationEq μ θ₁ m q) : OrderOfDerivationEq μ θ₂ m q := by
  obtain ⟨hall, f, hf, hfe⟩ := h1
  exact ⟨fun g hg => by rw [← h]; exact hall g hg, f, hf, by rw [← h]; exact hfe⟩

theorem orderOfDerivationEq_const_mul {μ : AddValuation K (WithTop ℤ)} {θ : K → K} {a b : ℤ} {c : K}
    (hc : μ c = b) (h1 : OrderOfDerivationEq μ θ 1 (a : WithTop ℤ)) :
    OrderOfDerivationEq μ (fun x => c * θ x) 1 ((a + b : ℤ) : WithTop ℤ) := by
  unfold OrderOfDerivationEq at h1 ⊢
  obtain ⟨hall, f, hf, hfe⟩ := h1
  simp only [one_nsmul] at hall hfe ⊢
  refine ⟨fun g hg => ?_, f, hf, ?_⟩
  · rw [AddValuation.map_mul, hc, WithTop.coe_add, ← add_assoc, add_comm (b : WithTop ℤ)]
    exact add_le_add (hall g hg) le_rfl
  · rw [AddValuation.map_mul, hc, hfe, WithTop.coe_add]
    rw [add_comm (b : WithTop ℤ), add_assoc]

theorem orderOfDerivationEq_scale_index {μ : AddValuation K (WithTop ℤ)} {θ : K → K} {a : ℤ} (m : ℕ)
    (h1 : OrderOfDerivationEq μ θ 1 (a : WithTop ℤ)) : OrderOfDerivationEq μ θ m (((m : ℤ) * a : ℤ) : WithTop ℤ) := by
  obtain ⟨hall, f, hf, hfe⟩ := h1
  simp only [one_nsmul] at hall hfe
  have key : ∀ g : K, g ≠ 0 → (m • μ g + (((m : ℤ) * a : ℤ) : WithTop ℤ) = m • (μ g + (a : WithTop ℤ))) := by
    intro g _
    rw [nsmul_add, ← WithTop.coe_nsmul, nsmul_eq_mul]
  refine ⟨fun g hg => ?_, f, hf, ?_⟩
  · rw [key g hg]; exact nsmul_le_nsmul_right (hall g hg) m
  · rw [key f hf, hfe]

end Gen

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem valuationDominates_self_of_isNormalizedValuationOf_subalgebra {E : Subalgebra k K} {ν : AddValuation K (WithTop ℤ)}
    (hν : IsNormalizedValuationOf ν (E : Set K)) : ValuationDominates ν (E : Set K) := by
  intro x hx
  have hmem := mem_dvr_iff_val_nonneg E ν hν.1 (x := x)
  refine ⟨hmem.1 hx, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_cases hx0 : x = 0
    · exact Or.inl hx0
    right; intro hi
    have h2 := (mem_dvr_iff_val_nonneg E ν hν.1 (x := x⁻¹)).1 hi
    obtain ⟨a, ha⟩ := val_eq_intCast_of_ne_zero ν hx0
    rw [val_inv_eq_neg_of_val_eq ν ha hx0] at h2; rw [ha] at h
    have : (0 : ℤ) < a := by exact_mod_cast h
    have : (0 : ℤ) ≤ -a := by exact_mod_cast h2
    omega
  · by_cases hx0 : x = 0
    · rw [hx0, AddValuation.map_zero]; exact WithTop.coe_lt_top 0
    exact val_pos_of_isNonunitIn E ν hν.1 hx h hx0

theorem coeff_X_pow_sub_C_mem (E : Subalgebra k K) {g : K} (hg : g ∈ E) (m : ℕ) (j : ℕ) :
    (Polynomial.X ^ m - Polynomial.C g).coeff j ∈ E := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  split_ifs <;> simp [hg, E.one_mem, E.zero_mem, E.neg_mem, E.sub_mem]

theorem kummerRoot_mem_normalisation {r' m : ℕ} (hm : 0 < m) (L : Type u) [Field L] [Algebra K L] [Algebra k L] {G : Fin r' → K}
    {n : Fin r' → L} (hn : ∀ i, n i ^ m = algebraMap K L (G i)) (E : Subalgebra k K) (hG : ∀ i, G i ∈ E)
    (Ot : Subalgebra k L)
    (hOt : (Ot : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ E) ∧ p.eval₂ (algebraMap K L) x = 0})
    (i : Fin r') : n i ∈ Ot := by
  have : n i ∈ (Ot : Set L) := by
    rw [hOt]
    refine ⟨Polynomial.X ^ m - Polynomial.C (G i), Polynomial.monic_X_pow_sub_C _ hm.ne',
      coeff_X_pow_sub_C_mem E (hG i) m, ?_⟩
    simp [hn i]
  exact this

theorem kummerRoots_ne_zero_of_isKummerGoodAt (D : Derivation k K K) (l fπ : K) (hfπ : fπ ≠ 0) {r' m : ℕ} (L : Type u) [Field L]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] {G : Fin r' → K} {n : Fin r' → L}
    (hn : ∀ i, n i ^ m = algebraMap K L (G i)) (a : Fin r' → ℕ) (ha : ∀ i, 0 < a i) (c0 : Fin r' → ℤ)
    (y : Subalgebra k K) (h : IsKummerGoodAt D l fπ L n a c0 y) : (∀ i, n i ≠ 0) ∧ ∀ i, G i ≠ 0 := by
  obtain ⟨Ot, hOt⟩ := exists_normalisation_subalgebra y L
  obtain ⟨u, -, -, -, hfu⟩ := (h Ot hOt).1
  have hprod : ∏ i, n i ^ a i ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfu
    exact hfπ ((algebraMap K L).injective (by rw [hfu, map_zero]))
  have hni : ∀ i, n i ≠ 0 := by
    intro i h0
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, zero_pow (by have := ha i; omega)]))
  refine ⟨hni, fun i h0 => pow_ne_zero m (hni i) ?_⟩
  rw [hn i, h0, map_zero]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalGeneratorAt_eq_unit_mul {D : Derivation k K K} {OX : Subalgebra k K} {l l' : K} (hl : IsLocalGeneratorAt k D OX l)
    (hl' : IsLocalGeneratorAt k D OX l') (hl0 : l ≠ 0) : ∃ c : K, c ≠ 0 ∧ c ∈ OX ∧ c⁻¹ ∈ OX ∧ l' = c * l := by
  obtain ⟨c, hc, hc'⟩ := hl.2 l' hl'.1
  obtain ⟨d, hd, hd'⟩ := hl'.2 l hl.1
  have h1 : (d * c) * l = 1 * l := by rw [one_mul, mul_assoc, ← hc', ← hd']
  have hdc : d * c = 1 := mul_right_cancel₀ hl0 h1
  have : d = c⁻¹ := eq_inv_of_mul_eq_one_left hdc
  exact ⟨c, right_ne_zero_of_mul_eq_one hdc, hc, this ▸ hd, hc'⟩

theorem val_eq_zero_of_nonneg_of_inv_nonneg {μ : AddValuation K (WithTop ℤ)} {x : K} (hx0 : x ≠ 0) (h1 : 0 ≤ μ x) (h2 : 0 ≤ μ x⁻¹) :
    μ x = ((0 : ℤ) : WithTop ℤ) := by
  obtain ⟨a, ha⟩ := val_eq_intCast_of_ne_zero μ hx0
  rw [val_inv_eq_neg_of_val_eq μ ha hx0] at h2; rw [ha] at h1 ⊢
  have : (0 : ℤ) ≤ a := by exact_mod_cast h1
  have : (0 : ℤ) ≤ -a := by exact_mod_cast h2
  congr 1; omega

theorem prod_zpow_pow_eq_laurentMonomial {r' m : ℕ} {L : Type u} [Field L] [Algebra K L] (G : Fin r' → K) (n : Fin r' → L)
    (hn : ∀ i, n i ^ m = algebraMap K L (G i)) (c0 : Fin r' → ℤ) :
    (∏ i, n i ^ c0 i) ^ m = algebraMap K L (laurentMonomial G c0) := by
  rw [laurentMonomial, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_zpow₀, ← hn i, ← zpow_natCast, ← zpow_natCast (n i) m, ← zpow_mul, ← zpow_mul, mul_comm]

end

theorem kummerMonomialIsDeltaEquation_of_extension (hVE : DivisorialValuationExtends.{u}) (hDD : DivisorialValuationHasCoordinates.{u}) : KummerMonomialIsDeltaEquation.{u} := by
  intro k K _ _ _ _ D hD sX AX hXc hXs W hW l fπ r' m G hr hm hfπ L _ _ _ _ n ζ hn hζ hadj a c0 ha V hV hVK R hR
  have := perfectBaseField_of_charZero' k
  obtain ⟨hXv, -, hZ3, -⟩ := singularLocusClosedByIdeal k K D hD sX AX hXc hXs
  have hWv := isVariety_of_isPrincipalizingBlowupModel hXv hW
  haveI : FiniteDimensional K L := finiteDimensional_of_adjoin_kummerRoots hm L G n ζ hn hζ hadj
  obtain ⟨hnz, hGz⟩ := kummerRoots_ne_zero_of_isKummerGoodAt D l fπ hfπ L hn a ha c0 R (hVK R hR).2
  have hgK : laurentMonomial G c0 ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => zpow_ne_zero _ (hGz i))
  refine ⟨hgK, ?_⟩
  intro E hE hRE ν hν OX hOX hdOX
  have hEV := mem_open_of_generisation hWv hV hR hE.1 hRE
  obtain ⟨⟨hGE, hpullE, R₀, hR₀, hdE, hlR₀⟩, hKE⟩ := hVK E hEV
  have hνdiv := isDivisorial_of_isPrimeDivisorPoint hWv hE hν
  have hk := hνdiv.1
  have hνE := valuationDominates_self_of_isNormalizedValuationOf_subalgebra hν
  have hR₀eq : R₀ = OX := hXv.2 R₀ hR₀ OX hOX (nonnegSubalgebraOfAddValuation ν hk) (mem_or_inv_mem_nonnegSubalgebraOfAddValuation ν hk)
      (Localizations.dominates_trans (nonnegSubalgebraOfAddValuation_dominates ν hk hνE) hdE) (nonnegSubalgebraOfAddValuation_dominates ν hk hdOX)
  subst hR₀eq
  have hlocE : IsLocalSubalgebra E := by
    obtain ⟨A, hA, hEA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hWv hE.1
    exact ((ChartProperties.subalgebraSpectrumProperties k).pt ⟨A, hA, hEA⟩).1
  have hpa : pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) E = spanIn E (nonGoodLocusIdeal D (spaceOfAffineCharts AX) R₀) :=
    (ChartProperties.idealSheafAxioms k).pull_at hXv hR₀ hlocE hdE
  have hfπpull : fπ ∈ spanIn E (nonGoodLocusIdeal D (spaceOfAffineCharts AX) R₀) := by
    rw [← hpa, hpullE]; exact Submodule.subset_span rfl
  have hpiE : nonGoodLocusIdeal D (spaceOfAffineCharts AX) R₀ ⊆ (E : Set K) := fun f hf => hdE.1 hf.1
  have hfπE : fπ ∈ E := spanIn_subset_of_subset hpiE hfπpull
  obtain ⟨e, μt, he, hμtdiv, hext, hcen⟩ := hVE k K L ν hνdiv
  obtain ⟨Ot, hOt⟩ := exists_normalisation_subalgebra E L
  obtain ⟨M, hMmax, hdomS, hvr⟩ := hcen E hνE Ot hOt
  have hSval := hvr hν.1
  obtain ⟨⟨u, hu0, huO, huiO, hfu⟩, hKM⟩ := hKE Ot hOt
  obtain ⟨-, hv2, hv4⟩ := hKM M hMmax
  have hOtS : Ot ≤ localizationAt Ot M := le_localizationAt Ot M
  have hnS : ∀ i, n i ∈ localizationAt Ot M := fun i => hOtS (kummerRoot_mem_normalisation hm L hn E hGE Ot hOt i)
  have hnpos : ∀ i, 0 ≤ μt (n i) := fun i => (mem_dvr_iff_val_nonneg _ μt hSval).1 (hnS i)
  have hμu : μt u = 0 := val_eq_zero_of_nonneg_of_inv_nonneg hu0 ((mem_dvr_iff_val_nonneg _ μt hSval).1 (hOtS huO)) ((mem_dvr_iff_val_nonneg _ μt hSval).1 (hOtS huiO))
  have hμfπ : μt (algebraMap K L fπ) = ∑ i, a i • μt (n i) := by
    rw [hfu, AddValuation.map_mul, hμu, zero_add, addValuation_prod_eq_sum]
    exact Finset.sum_congr rfl (fun i _ => AddValuation.map_pow _ _ _)
  have hterm : ∀ i, 0 ≤ a i • μt (n i) := fun i => nsmul_nonneg (hnpos i) _
  constructor
  ·
    intro hlc
    have h1 : (1 : K) ∈ nonGoodLocusIdeal D (spaceOfAffineCharts AX) R₀ := by by_contra h; exact (hZ3 R₀ hR₀).2 h hlc
    have h1s : (1 : K) ∈ spanIn E {fπ} := by rw [← hpullE, hpa]; exact Submodule.subset_span h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1s
    have hc' : (c : K) * fπ = 1 := by rw [← hc]; rfl
    have hc0 : (c : K) ≠ 0 := left_ne_zero_of_mul_eq_one hc'
    have hνfπ : ν fπ = 0 := by
      have hfi : fπ⁻¹ = (c : K) := by rw [eq_inv_of_mul_eq_one_left hc']
      exact val_eq_zero_of_nonneg_of_inv_nonneg hfπ ((hνE fπ hfπE).1) (by rw [hfi]; exact (hνE c c.2).1)
    have hsum0 : ∑ i, a i • μt (n i) = 0 := by rw [← hμfπ, hext, hνfπ, smul_zero]
    have hμn : ∀ i, μt (n i) = ((0 : ℤ) : WithTop ℤ) := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm j)).1 hsum0 i (Finset.mem_univ i)
      obtain ⟨z, hz⟩ := val_eq_intCast_of_ne_zero μt (hnz i)
      rw [hz, ← WithTop.coe_nsmul, nsmul_eq_mul] at this
      have h2 : ((a i : ℤ) * z) = 0 := by exact_mod_cast this
      have : z = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · have := ha i; omega
        · exact h
      rw [hz, this]
    have hνG : ∀ i, ν (G i) = ((0 : ℤ) : WithTop ℤ) := by
      intro i
      obtain ⟨z, hz⟩ := val_eq_intCast_of_ne_zero ν (hGz i)
      have h2 := hext (G i)
      rw [← hn i, AddValuation.map_pow, hμn i, hz, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
        nsmul_eq_mul, nsmul_eq_mul] at h2
      have h3 : ((m : ℤ) * 0) = (e : ℤ) * z := by exact_mod_cast h2
      have : z = 0 := by
        rcases mul_eq_zero.1 h3.symm with h | h
        · omega
        · exact h
      rw [hz, this]
    rw [laurentMonomial, addValuation_prod_eq_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [addValuation_zpow_of_val_eq ν (hGz i) (hνG i), mul_zero]; rfl
  ·
    intro hnl l' hl'
    have hpiN : nonGoodLocusIdeal D (spaceOfAffineCharts AX) R₀ ⊆ nonUnits E := fun f hf => hdE.2 (hf.2 R₀ hR₀ le_rfl hnl)
    have hfπN : fπ ∈ nonUnits E := by
      have h2 : fπ ∈ spanIn E (nonUnits E) := Submodule.span_mono (R := E) hpiN hfπpull
      rwa [(ChartProperties.subalgebraSpectrumProperties k).nonU_add hlocE] at h2
    have hνfπ : 0 < ν fπ := ((hνE fπ hfπE).2).2 ((isNonunitIn_iff_mem_nonUnits hfπE).2 hfπN)
    obtain ⟨i0, hi0⟩ : ∃ i, 0 < μt (n i) := by
      by_contra hall
      push_neg at hall
      have hsum0 : ∑ i, a i • μt (n i) = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [le_antisymm (hall i) (hnpos i), smul_zero])
      rw [← hμfπ, hext] at hsum0
      obtain ⟨z, hz⟩ := val_eq_intCast_of_ne_zero ν hfπ
      rw [hz, ← WithTop.coe_nsmul, nsmul_eq_mul] at hsum0
      rw [hz] at hνfπ
      have h1 : (e : ℤ) * z = 0 := by exact_mod_cast hsum0
      have h2 : (0 : ℤ) < z := by exact_mod_cast hνfπ
      have : (0 : ℤ) < e := by exact_mod_cast he
      nlinarith
    set S := localizationAt Ot M with hSdef
    have htS := hnS i0
    have htn : IsNonunitIn (S : Set L) (n i0) := ((hdomS (n i0) htS).2).1 hi0
    have htsq : n i0 ∉ maximalIdealSqSet S := by
      intro hsq
      have hsum : ∑ j, (Pi.single i0 (1 : L) : Fin r' → L) j * n j = n i0 := by
        simp [Pi.single_apply]
      have := hv2 (Pi.single i0 1) (fun j => by
          by_cases hj : j = i0
          · subst hj; simp [S.one_mem]
          · simp [Pi.single_eq_of_ne hj, S.zero_mem])
        (fun j hj => by
          by_cases hji : j = i0
          · subst hji; exact absurd htn hj
          · exact Pi.single_eq_of_ne hji _)
        (by rw [hsum]; exact hsq) i0 htn
      simp only [Pi.single_eq_same] at this
      rcases this with h | h
      · exact one_ne_zero h
      · exact h (by rw [inv_one]; exact S.one_mem)
    obtain ⟨δ, hδ⟩ := exists_derivation_extension_finite D l L
    obtain ⟨hθS, hθn, hgood⟩ := hv4 δ hδ
    set gL : L := ∏ i, n i ^ c0 i with hgLdef
    have hgL0 : gL ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => zpow_ne_zero _ (hnz i))
    let θD : Derivation k L L := gL⁻¹ • δ
    have hθD : ∀ x, θD x = gL⁻¹ * δ x := fun x => by simp [θD, smul_eq_mul]
    have hθS' : ∀ s ∈ S, θD s ∈ S := fun s hs => by rw [hθD]; exact hθS s hs
    obtain ⟨c, hcS, hc⟩ := hθn i0
    have hc' : θD (n i0) = n i0 * c := by rw [hθD]; exact hc
    have hgood' : IsLogCanonicalAt k S ⇑θD := by
      have : (⇑θD) = fun x => gL⁻¹ * δ x := funext hθD
      rw [this]; exact hgood
    have hphiL := orderOfDerivationEq_zero_of_isLogCanonicalAt_dvr S μt hSval hμtdiv.2.1 θD hθS' htS htn htsq hcS hc' hgood'
    obtain ⟨g1, hg1⟩ := val_eq_intCast_of_ne_zero μt hgL0
    have hδeq : ∀ x, δ x = gL * θD x := by
      intro x; rw [hθD, ← mul_assoc, mul_inv_cancel₀ hgL0, one_mul]
    have hphiδ : OrderOfDerivationEq μt ⇑δ 1 (((0 : ℤ) + g1 : ℤ) : WithTop ℤ) :=
      orderOfDerivationEq_congr_val (fun f => by rw [hδeq]) (orderOfDerivationEq_const_mul hg1 (by simpa using hphiL))
    obtain ⟨n', b, hb, s, hs, y, hy⟩ := hDD k K ν hνdiv
    have hfg := fg_top_of_isDivisorial ν hνdiv
    have hl0 : l ≠ 0 := generator_ne_zero_of_isKummerGoodAt D l fπ L n a c0 E hKE
    have hlD : l • D ≠ 0 := smul_ne_zero hl0 hD
    obtain ⟨a0, -, -, hphiK⟩ := derivationOrderEqMinCoefficientValuation k K hfg n' b hb ν hk s hs y hy (l • D) hlD
    obtain ⟨s'', hs''⟩ := hμtdiv.2.1 1
    have hphiL2 := derivationOrderMulRamificationIndex k K L hfg n' b hb ν hk s hs y hy μt e he hext s'' hs'' (l • D) δ
      (fun f => by rw [hδ, Derivation.smul_apply, smul_eq_mul]) a0 hphiK
    have hphiL2' : OrderOfDerivationEq μt ⇑δ (1 * 1) (((e : ℤ) * a0 : ℤ) : WithTop ℤ) := by
      rw [Nat.one_mul]; exact orderOfDerivationEq_of_projectiveCoordinates hphiL2
    have huniq := orderOfDerivationEq_index_mul_unique (m' := 1) (n := 1) one_pos one_pos hphiL2' hphiδ
    have hg1e : g1 = (e : ℤ) * a0 := by push_cast at huniq; linarith
    obtain ⟨q, hq⟩ := val_eq_intCast_of_ne_zero ν hgK
    have hmg : ((m * g1 : ℤ) : WithTop ℤ) = (((e : ℤ) * q : ℤ) : WithTop ℤ) := by
      have := congrArg μt (prod_zpow_pow_eq_laurentMonomial G n hn c0)
      rw [AddValuation.map_pow, hg1, hext, hq, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, nsmul_eq_mul,
        nsmul_eq_mul] at this
      exact this
    have hmg' : (m : ℤ) * g1 = e * q := by exact_mod_cast hmg
    have hqa : q = m * a0 := by
      have he' : (0 : ℤ) < e := by exact_mod_cast he
      have : (e : ℤ) * q = e * (m * a0) := by rw [← hmg', hg1e]; ring
      exact Int.eq_of_mul_eq_mul_left he'.ne' this
    rw [hq, hqa]
    obtain ⟨cu, hcu0, hcu, hcui, hl'eq⟩ := isLocalGeneratorAt_eq_unit_mul hlR₀ hl' hl0
    have hνc : ν cu = ((0 : ℤ) : WithTop ℤ) := val_eq_zero_of_nonneg_of_inv_nonneg hcu0 ((hdOX cu hcu).1) ((hdOX _ hcui).1)
    refine orderOfDerivationEq_congr_val (fun f => ?_) (orderOfDerivationEq_scale_index m (orderOfDerivationEq_of_projectiveCoordinates hphiK))
    show ν ((l • D) f) = ν (l' * D f)
    rw [Derivation.smul_apply, smul_eq_mul, hl'eq, mul_assoc, AddValuation.map_mul ν cu (l * D f), hνc]
    simp

end Foliation.Curves.GlobalStep
