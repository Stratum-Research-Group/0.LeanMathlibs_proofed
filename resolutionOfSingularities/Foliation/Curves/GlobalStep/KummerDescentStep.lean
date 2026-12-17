import Foliation.Curves.GlobalStep.VeryGoodLocusOpenPreGood
import Foliation.Curves.GlobalStep.VeryGoodOfOneMaximalIdeal
import Foliation.Curves.GlobalStep.UnitMulDerivationGood
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics
import Foliation.Curves.GlobalStep.FlatLocalDescent
import Foliation.Curves.GlobalStep.IntegralClosureLocalization
import Foliation.Algebra.DerivationAlgebraicExtension

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels IsLocalRing GlobalStep

universe u

set_option linter.style.haveILetI false

theorem pull_nonGoodLocusIdeal_generator_mem_maximalIdeal {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K)
    {X : Model k K} (hXv : IsNormalVariety X) {y : Subalgebra k K} [IsLocalRing y] (hyl : IsLocalSubalgebra y)
    {R₀' : Subalgebra k K} (hR₀' : R₀' ∈ X) (hd : Dominates y R₀') (hlc : ¬ InLogCanonicalLocus k D R₀') {fπ : K}
    (hpull : pullback X (nonGoodLocusIdeal D X) y = spanIn y {fπ}) : ∃ t ∈ maximalIdeal y, (t : K) = fπ := by
  have := perfectBaseField_of_charZero' k
  have e := Seeing.pull_eq_spanIn hXv (nonGoodLocusIdeal D X) hR₀' hyl hd
  have h1 : fπ ∈ spanIn y (nonGoodLocusIdeal D X R₀') := by
    rw [← e, hpull]; exact Submodule.subset_span rfl
  let N : Submodule y K := Submodule.map (Algebra.linearMap y K) (maximalIdeal y : Submodule y y)
  have hle : Submodule.span y (nonGoodLocusIdeal D X R₀') ≤ N := by
    rw [Submodule.span_le]
    intro f hf
    have hf' : f ∈ nonUnits R₀' := hf.2 R₀' hR₀' le_rfl hlc
    obtain ⟨hfy, hfu⟩ := hd.2 hf'
    refine Submodule.mem_map.2 ⟨⟨f, hfy⟩, ?_, rfl⟩
    rw [← isNonunitIn_iff_mem_maximalIdeal]
    show f = 0 ∨ f⁻¹ ∉ (y : Set K)
    by_contra hc
    push Not at hc
    exact hfu ⟨hfy, hc.1, hc.2⟩
  obtain ⟨t, ht, hte⟩ := Submodule.mem_map.1 (hle h1)
  exact ⟨t, ht, hte⟩

theorem veryGoodOfKummerGood_of_kummerNormalizationLocallyFlatUnramified (hEt : KummerNormalizationLocallyFlatUnramified.{u}) : VeryGoodOfKummerGood.{u} := by
  intro k K _ _ _ _ D hD sX AX hXc hXs W hW l fπ r' m G hr hm hfπ L _ _ _ _ n ζ hn hζ hadj a c0 ha y hyW hyZ
    hKP hK
  classical
  have := perfectBaseField_of_charZero' k
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have hXv := isVariety_spaceOfAffineCharts hXc hXs
  have hWv : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hXv hW
  obtain ⟨hyl, -, -, hyno, hyfr, hyic, -⟩ := hB.pt (isPoint_of_mem_isVariety hWv hyW)
  haveI : IsLocalRing y := hB.loc_iff.1 hyl
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨hGal, hFin⟩ := isGalois_finiteDimensional_adjoin_primitiveRoot_radicals hm G n ζ hn hζ hadj
  obtain ⟨hGy, hpull, R₀, hR₀, hdom, hgen⟩ := hKP
  obtain ⟨-, R₀', hR₀', hd', hlc'⟩ := hyZ
  have hyic' : ∀ x : K, IsIntegral y x → x ∈ y := fun x hx => by
    obtain ⟨z, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := y) (K := K)).1 hx
    exact z.2
  have hintK : ∀ x : K, IsIntegral y (algebraMap K L x) → IsIntegral y x := fun x hx =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom y K L) (algebraMap K L).injective).1 hx

  set Ot : Subalgebra k L := integralClosureSubalgebra y L with hOtdef
  have hOt : (Ot : Set L) = integralClosureSet (L := L) y := coe_integralClosureSubalgebra y L
  obtain ⟨⟨u, hu0, huO, huiO, hfu⟩, hMx⟩ := hK Ot hOt
  have hn0 : ∀ i, n i ≠ 0 := by
    intro i h0
    have : (∏ j, n j ^ a j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, zero_pow (ha i).ne'])
    rw [this, mul_zero, map_eq_zero_iff _ (algebraMap K L).injective] at hfu
    exact hfπ hfu
  set P : Fin r' → Prop := fun i => IsNonunitIn (y : Set K) (G i) with hPdef
  have hunit : ∀ i, ¬ P i → G i ≠ 0 ∧ (G i)⁻¹ ∈ y := by
    intro i h; simp only [hPdef, IsNonunitIn, not_or, not_not] at h; exact h
  have hnO : ∀ i, n i ∈ Ot := fun i => (mem_integralClosureSubalgebra y L).2 (IsIntegral.of_pow hm (by
    rw [hn i]; exact isIntegral_algebraMap (x := (⟨G i, hGy i⟩ : y))))
  have hniO : ∀ i, ¬ P i → (n i)⁻¹ ∈ Ot := fun i hi => (mem_integralClosureSubalgebra y L).2 (IsIntegral.of_pow hm (by
    rw [inv_pow, hn i, ← map_inv₀]; exact isIntegral_algebraMap (x := (⟨(G i)⁻¹, (hunit i hi).2⟩ : y))))
  set I' := Finset.univ.filter P with hI'
  set J' := Finset.univ.filter (fun i => ¬ P i) with hJ'
  have hr'' : 0 < I'.card := by
    rw [Finset.card_pos]
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    obtain ⟨t, ht, hte⟩ := pull_nonGoodLocusIdeal_generator_mem_maximalIdeal D hXv hyl hR₀' hd' hlc' hpull
    have hinv : fπ⁻¹ ∈ y := by
      apply hyic'
      apply hintK
      have hmem : algebraMap K L fπ⁻¹ ∈ Ot := by
        rw [map_inv₀, hfu, mul_inv]
        refine Ot.mul_mem huiO ?_
        rw [← Finset.prod_inv_distrib]
        exact Subalgebra.prod_mem _ fun i _ => by
          rw [← inv_pow]; exact pow_mem (hniO i (hne (Finset.mem_univ i))) _
      exact (mem_integralClosureSubalgebra y L).1 hmem
    apply (IsLocalRing.mem_maximalIdeal _).1 ht
    refine IsUnit.of_mul_eq_one (⟨fπ⁻¹, hinv⟩ : y) (Subtype.ext ?_)
    show (t : K) * fπ⁻¹ = 1
    rw [hte, mul_inv_cancel₀ hfπ]
  set e := I'.equivFin.symm with he
  set e2 := J'.equivFin.symm with he2
  have hPe : ∀ j, P (e j) := fun j => (Finset.mem_filter.1 (e j).2).2
  have hPe2 : ∀ j, ¬ P (e2 j) := fun j => (Finset.mem_filter.1 (e2 j).2).2
  set F : IntermediateField K L := IntermediateField.adjoin K (insert ζ (Set.range fun j => n (e j))) with hF
  have hnF : ∀ j, n (e j) ∈ F := fun j =>
    IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hζF : ζ ∈ F := IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
  let n'' : Fin I'.card → F := fun j => ⟨n (e j), hnF j⟩
  let ζ'' : F := ⟨ζ, hζF⟩
  have hn'' : ∀ j, n'' j ^ m = algebraMap K F (G (e j)) := fun j => Subtype.ext (by
    show n (e j) ^ m = algebraMap K L (G (e j)); exact hn _)
  have hζ'' : IsPrimitiveRoot ζ'' m := (IsPrimitiveRoot.coe_submonoidClass_iff).1 hζ
  have hadj'' : IntermediateField.adjoin K (insert ζ'' (Set.range n'')) = ⊤ := by
    apply F.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    congr 1
    rw [Set.image_insert_eq, ← Set.range_comp]
    rfl
  set OF : Subalgebra k F := integralClosureSubalgebra y F with hOFdef
  have hOF : (OF : Set F) = integralClosureSet (L := F) y := coe_integralClosureSubalgebra y F
  obtain ⟨M, hM⟩ := Ideal.exists_maximal Ot
  haveI := hM.isPrime
  let incl : OF →+* Ot :=
    { toFun := fun x => ⟨((x : F) : L), (mem_integralClosureSubalgebra_coe_iff y F (x : F)).2 x.2⟩
      map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl, map_zero' := Subtype.ext rfl,
      map_add' := fun _ _ => Subtype.ext rfl }
  set MF : Ideal OF := M.comap incl with hMFdef
  have hMF : MF.IsMaximal := by
    rw [isMaximal_iff_comap_baseToIntegralClosure_eq_maximalIdeal y OF hOF]
    rw [hMFdef, Ideal.comap_comap]
    have : incl.comp (baseToIntegralClosure y OF hOF) = baseToIntegralClosure y Ot hOt := RingHom.ext fun _ => Subtype.ext rfl
    rw [this]; exact (isMaximal_iff_comap_baseToIntegralClosure_eq_maximalIdeal y Ot hOt M).1 hM
  haveI := hMF.isPrime
  obtain ⟨hreg', hv2', hv4'⟩ := hMx M hM
  haveI : IsLocalRing (localizationAt Ot M) := hreg'.toIsLocalRing
  haveI : IsLocalRing (localizationAt OF MF) := Localizations.isLocalSubalgebra_iff_isLocalRing.1 (Localizations.isLocalSubalgebra_localizationAt hMF.isPrime)
  have hsup : F ⊔ IntermediateField.adjoin K (Set.range fun j => n (e2 j)) = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact le_sup_left (a := F) hζF
    · by_cases hi : P i
      · have : i = e (e.symm ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩) := by simp
        rw [this]; exact le_sup_left (a := F) (hnF _)
      · refine le_sup_right (a := F) (IntermediateField.subset_adjoin K _
          ⟨e2.symm ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, by simp⟩)
  haveI := hFin
  haveI := hGal
  obtain ⟨φ, hφ, hloc, hfl, hmm, halg⟩ := hEt k K L y inferInstance hyno hyic hyfr F m J'.card
    (fun j => G (e2 j)) (fun j => n (e2 j)) hm
    (fun j => ⟨hGy _, (hunit _ (hPe2 j)).1, (hunit _ (hPe2 j)).2⟩) (fun j => hn _) hsup
    Ot OF hOt hOF M MF hM (fun x hx hx' => Iff.rfl)
  set ι : F →ₐ[k] L := F.val.restrictScalars k with hι
  have hφ' : ∀ z, (φ z : L) = ι (z : F) := hφ
  letI := φ.toAlgebra
  haveI : IsLocalHom φ := hloc
  haveI : IsLocalHom (algebraMap (localizationAt OF MF) (localizationAt Ot M)) := hloc
  haveI : Module.Flat (localizationAt OF MF) (localizationAt Ot M) := hfl
  have halg' := halg hloc
  haveI : IsNoetherianRing (localizationAt OF MF) := isNoetherianRing_of_flat ι _ _ φ hφ' hfl
  have hreg'' : IsRegularLocalRing (localizationAt OF MF) := isRegularLocalRing_of_flat_of_map_maximalIdeal hmm
  have hmap : ∀ x : F, x ∈ localizationAt OF MF → ι x ∈ localizationAt Ot M := fun x hx => by
    have := (φ ⟨x, hx⟩).2; rwa [hφ'] at this
  have hdesc : ∀ x : F, ι x ∈ localizationAt Ot M → x ∈ localizationAt OF MF := fun x hx => by
    obtain ⟨a', b', ha', hb', hb0, hab⟩ := exists_mul_eq_of_integralClosureSubalgebra y F x
    exact mem_of_flat_of_map_mem ι _ _ φ hφ' hfl (mem_localizationAt_of_mem _ _ ha') (mem_localizationAt_of_mem _ _ hb') hb0 hab hx
  have hG0 : ∀ i, G i ≠ 0 := fun i h0 => by
    have := hn i; rw [h0, map_zero] at this; exact hn0 i (pow_eq_zero_iff hm.ne' |>.1 this)
  have hnonS' : ∀ i, P i → IsNonunitIn (localizationAt Ot M : Set L) (n i) := by
    intro i hi
    refine Or.inr fun hinv => ?_
    have hc := (isMaximal_iff_comap_baseToIntegralClosure_eq_maximalIdeal y Ot hOt M).1 hM
    have hGM : baseToIntegralClosure y Ot hOt ⟨G i, hGy i⟩ ∈ M := by
      rw [← Ideal.mem_comap, hc]; exact (isNonunitIn_iff_mem_maximalIdeal y ⟨G i, hGy i⟩).1 hi
    rcases isNonunitIn_localizationAt_of_mem Ot M hM.isPrime hGM with h | h
    · exact hG0 i ((map_eq_zero_iff _ (algebraMap K L).injective).1 h)
    · apply h
      show (algebraMap K L (G i))⁻¹ ∈ localizationAt Ot M
      rw [← hn i, ← inv_pow]; exact pow_mem hinv m
  have hunitS' : ∀ i, ¬ P i → ¬ IsNonunitIn (localizationAt Ot M : Set L) (n i) := by
    intro i hi h
    rcases h with h | h
    · exact hn0 i h
    · exact h (mem_localizationAt_of_mem _ _ (hniO i hi))
  have hsplit : ∀ f : Fin r' → L, (∏ i, f i) = (∏ j, f (e j)) * ∏ j, f (e2 j) := fun f => by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P]
    show (∏ i ∈ I', f i) * (∏ i ∈ J', f i) = _
    rw [finset_prod_eq_prod_equivFin I' f, finset_prod_eq_prod_equivFin J' f]
  refine veryGoodOfDataAtOneMaximalIdeal k K D (spaceOfAffineCharts AX) W y R₀ l fπ hWv hyW hR₀ hdom hgen hfπ hpull I'.card m (fun j => G (e j)) hr''
    hm (fun j => hGy _) F n'' ζ'' hn'' hζ'' hadj'' (fun j => a (e j)) (fun j => c0 (e j)) (fun j => ha _) OF hOF
    ⟨MF, hMF, ?_, hreg'', ?_, ?_, ?_⟩
  ·
    set N'' : F := ∏ j, n'' j ^ a (e j) with hN''
    have hN''L : ι N'' = ∏ j, n (e j) ^ a (e j) := by rw [hN'', map_prod]; simp [map_pow]; rfl
    set w : L := ∏ j, n (e2 j) ^ a (e2 j) with hw
    have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hn0 _)
    have hN0 : N'' ≠ 0 := by
      intro h; have := congrArg ι h; rw [hN''L, map_zero] at this
      exact (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hn0 _)) this
    have hwO : w ∈ Ot := Subalgebra.prod_mem _ fun j _ => pow_mem (hnO _) _
    have hwiO : w⁻¹ ∈ Ot := by
      rw [hw, ← Finset.prod_inv_distrib]
      exact Subalgebra.prod_mem _ fun j _ => by rw [← inv_pow]; exact pow_mem (hniO _ (hPe2 j)) _
    set u'' : F := algebraMap K F fπ * N''⁻¹ with hu''
    have hu''L : ι u'' = u * w := by
      have e1 : ι (algebraMap K F fπ) = algebraMap K L fπ := rfl
      rw [hu'', map_mul, map_inv₀, e1, hN''L, hfu, hsplit (fun i => n i ^ a i), ← hw]
      have hA : (∏ j, n (e j) ^ a (e j)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hn0 _)
      field_simp
    refine ⟨u'', ?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg ι h; rw [hu''L, map_zero] at this
      exact mul_ne_zero hu0 hw0 this
    · exact mem_localizationAt_of_mem _ _ ((mem_integralClosureSubalgebra_coe_iff y F u'').1 (by
        show ι u'' ∈ Ot; rw [hu''L]; exact Ot.mul_mem huO hwO))
    · exact mem_localizationAt_of_mem _ _ ((mem_integralClosureSubalgebra_coe_iff y F u''⁻¹).1 (by
        show ι u''⁻¹ ∈ Ot; rw [map_inv₀, hu''L, mul_inv]; exact Ot.mul_mem huiO hwiO))
    · rw [hu'', mul_assoc, inv_mul_cancel₀ hN0, mul_one]
  ·
    intro j
    refine ⟨mem_localizationAt_of_mem _ _ ((mem_integralClosureSubalgebra_coe_iff y F _).1 (hnO _)), Or.inr fun h => ?_⟩
    rcases hnonS' _ (hPe j) with h' | h'
    · exact hn0 _ h'
    · apply h'
      have := hmap _ h; rwa [map_inv₀] at this
  ·
    intro c'' hc'' hsq j
    let c : Fin r' → L := fun i =>
      if h : P i then ι (c'' (e.symm ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)) else 0
    have hce : ∀ j, c (e j) = ι (c'' j) := by
      intro j; simp only [c, dif_pos (hPe j)]
      congr 2
      exact e.symm_apply_apply j
    have hc : ∀ i, c i ∈ localizationAt Ot M := fun i => by
      by_cases h : P i
      · simp only [c, dif_pos h]; exact hmap _ (hc'' _)
      · simp only [c, dif_neg h]; exact (localizationAt Ot M).zero_mem
    have hcz : ∀ i, ¬ IsNonunitIn (localizationAt Ot M : Set L) (n i) → c i = 0 := fun i hi => by
      by_cases h : P i
      · exact absurd (hnonS' i h) hi
      · simp only [c, dif_neg h]
    have hsum : ∑ i, c i * n i = ι (∑ j, c'' j * n'' j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
      have h2 : ∑ i ∈ J', c i * n i = 0 := Finset.sum_eq_zero fun i hi => by
        simp only [c, dif_neg (Finset.mem_filter.1 hi).2, zero_mul]
      rw [h2, add_zero]
      show ∑ i ∈ I', c i * n i = _
      rw [finset_sum_eq_sum_equivFin I', map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hce, map_mul]; rfl
    have hsq' : ∑ i, c i * n i ∈ maximalIdealSqSet (localizationAt Ot M) := by
      rw [hsum]
      obtain ⟨z, hz, hze⟩ := hsq
      refine ⟨φ z, ?_, by rw [hφ', hze]⟩
      have hmax1 : maximalIdealOf k (localizationAt OF MF) = maximalIdeal (localizationAt OF MF) := maximalIdealOf_eq_maximalIdeal _
      have hmax2 : maximalIdealOf k (localizationAt Ot M) = maximalIdeal (localizationAt Ot M) := maximalIdealOf_eq_maximalIdeal _
      rw [hmax1] at hz
      rw [hmax2, ← hmm, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hz
    have h := hv2' c hc hcz hsq' (e j) (hnonS' _ (hPe j))
    rw [hce] at h
    rcases h with h | h
    · left; exact (map_eq_zero_iff ι ι.injective).1 h
    · right; intro h'; apply h; have := hmap _ h'; rwa [map_inv₀] at this
  ·
    intro δ'' hδ''
    haveI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq (fun c => by
      rw [IsScalarTower.algebraMap_apply k K F, IsScalarTower.algebraMap_apply k K L]; rfl)
    let D0 : Derivation k F L := (Algebra.linearMap F L).compDer δ''
    obtain ⟨δ, hδ0⟩ := Algebra.exists_derivation_extend_algebraic (R := k) (F := F) (F' := L) (M := L) D0
    have hδι : ∀ x : F, δ (ι x) = ι (δ'' x) := fun x => by
      have h := congrArg (fun d : Derivation k F L => d x) hδ0
      simp [D0] at h
      exact h
    have hδ : ∀ a' : K, δ (algebraMap K L a') = algebraMap K L (l * D a') := fun a' => by
      have e1 : algebraMap K L a' = ι (algebraMap K F a') := rfl
      rw [e1, hδι, hδ'']; rfl
    obtain ⟨h1, h2, h3⟩ := hv4' δ hδ
    set g'' : F := ∏ j, n'' j ^ c0 (e j) with hg''
    set gL : L := ∏ j, n (e j) ^ c0 (e j) with hgL
    have hg''L : ι g'' = gL := by rw [hg'', map_prod]; simp [map_zpow₀]; rfl
    set v : L := ∏ j, n (e2 j) ^ c0 (e2 j) with hv
    have hgsplit : (∏ i, n i ^ c0 i) = gL * v := hsplit (fun i => n i ^ c0 i)
    have hv0 : v ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hn0 _)
    have hgL0 : gL ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hn0 _)
    have hvO : v ∈ Ot := Subalgebra.prod_mem _ fun j _ => zpow_mem_of_mem_of_inv_mem (hnO _) (hniO _ (hPe2 j)) _
    have hviO : v⁻¹ ∈ Ot := by
      rw [hv, ← Finset.prod_inv_distrib]
      exact Subalgebra.prod_mem _ fun j _ => by
        rw [← zpow_neg]; exact zpow_mem_of_mem_of_inv_mem (hnO _) (hniO _ (hPe2 j)) _
    let θL : Derivation k L L := (∏ i, n i ^ c0 i)⁻¹ • δ
    let θ1 : Derivation k L L := gL⁻¹ • δ
    let θF : Derivation k F F := g''⁻¹ • δ''
    have hθL : ∀ x, θL x = (∏ i, n i ^ c0 i)⁻¹ * δ x := fun x => rfl
    have hθ1 : ∀ x, θ1 x = v * θL x := fun x => by
      show gL⁻¹ * δ x = v * ((∏ i, n i ^ c0 i)⁻¹ * δ x)
      rw [hgsplit]; field_simp
    have hθ : ∀ x : F, θ1 (ι x) = ι (θF x) := fun x => by
      show gL⁻¹ * δ (ι x) = ι (g''⁻¹ * δ'' x)
      rw [map_mul, map_inv₀, hg''L, hδι]
    have h1' : ∀ s ∈ localizationAt Ot M, θL s ∈ localizationAt Ot M := h1
    have hB1 : ∀ x ∈ localizationAt Ot M, θ1 x ∈ localizationAt Ot M := fun x hx => by
      rw [hθ1]; exact (localizationAt Ot M).mul_mem (mem_localizationAt_of_mem _ _ hvO) (h1' x hx)
    have hA1 : ∀ x ∈ localizationAt OF MF, θF x ∈ localizationAt OF MF := fun x hx =>
      hdesc _ (by rw [← hθ]; exact hB1 _ (hmap _ hx))
    refine ⟨hA1, fun j => ?_, ?_⟩
    · obtain ⟨c, hc, hcn⟩ := h2 (e j)
      have hcn' : θL (n (e j)) = n (e j) * c := hcn
      have hnj : n'' j ≠ 0 := fun h => hn0 (e j) (congrArg Subtype.val h)
      refine ⟨θF (n'' j) / n'' j, hdesc _ ?_, ?_⟩
      · rw [map_div₀, ← hθ]
        show θ1 (n (e j)) / n (e j) ∈ localizationAt Ot M
        rw [hθ1, hcn', show v * (n (e j) * c) / n (e j) = v * c by field_simp [hn0 (e j)]]
        exact (localizationAt Ot M).mul_mem (mem_localizationAt_of_mem _ _ hvO) hc
      · show θF (n'' j) = n'' j * (θF (n'' j) / n'' j)
        field_simp
    · have hg1 : IsLogCanonicalAt k (localizationAt Ot M) θ1 := by
        have hU := unitMulDerivationLogCanonicalIff k L (localizationAt Ot M) inferInstance θL h1' v hv0 (mem_localizationAt_of_mem _ _ hvO)
          (mem_localizationAt_of_mem _ _ hviO)
        have e2' : (⇑θ1) = fun a => v * θL a := funext hθ1
        rw [e2']; exact hU.2 h3
      exact isLogCanonicalAt_of_flat_unramified ι _ _ φ hφ' hfl hmm halg' θF θ1 hθ hA1 hB1 hg1

end Foliation.Curves.GlobalStep
