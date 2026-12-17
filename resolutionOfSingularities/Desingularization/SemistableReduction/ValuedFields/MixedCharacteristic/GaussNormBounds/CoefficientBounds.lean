import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.SliceBounds
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy

variable {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem le_of_isAlgClosedNontrivialCountableValued (hg : type_of% (Or.resolve_left (_ : trivialValuation k Ω w) _)) {K : IntermediateField k Ω} (C : MonomialChart w K)
    (hc : 0 < C.c) : ∃ l T, IsTerminal w K l T := by
  classical
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  have hw : trivialValuation k Ω w := Or.inr hg
  have hB := AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw
  obtain ⟨hH1, hH2⟩ := exists_root_of_isHenselian hw
  obtain ⟨hind, θ, G, hGm, hGc, hGθ, hG'θ, -, hR⟩ := ValuationCharts.ChartConstruction.standard_form hg K C
  set i0 : C.Index := Sum.inr (Sum.inl ⟨0, hc⟩) with hi0
  set T : Ω := C.parameter i0 with hT
  have htR : ∀ i, C.parameter i ∈ C.R := by
    rintro (i | i | i)
    · exact (C.x_mem i).1
    · exact (C.y_mem i).1
    · exact C.W_mem i
  have hT1 : w T < 1 := (C.y_mem ⟨0, hc⟩).2
  set S : Set Ω := insert C.x0 (C.parameter '' {i | i ≠ i0}) with hS
  have hSR : ∀ a ∈ S, a ∈ C.R := by
    rintro a (rfl | ⟨i, -, rfl⟩)
    · exact C.x0_mem.1
    · exact htR i
  have hB0 : C.base ≤ Algebra.adjoin (valuationRing k w) (insert T S) := Algebra.adjoin_mono (by
    rintro a (rfl | ⟨i, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · by_cases hi : i = i0
      · subst hi; exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨i, hi, rfl⟩))
  have hsl := fun i => slice_le (fun a ha => C.le_one (hSR a ha)) hT1.le _ (hB0 (hGc i))
  have hG1 : ∀ i, w (G.coeff i) ≤ 1 := fun i => (hsl i).1
  choose a haS ha1 haT using fun i => (hsl i).2
  set G0 : Polynomial Ω := ∑ i ∈ Finset.range (G.natDegree + 1), Polynomial.monomial i (a i) with hG0
  have hG0c : ∀ n, G0.coeff n = if n < G.natDegree + 1 then a n else 0 := by
    intro n; simp only [hG0, finsetSum_coeff, Polynomial.coeff_monomial_apply,
      Finset.sum_ite_eq', Finset.mem_range]
  have hΔ : ∀ n, w ((G - G0).coeff n) ≤ w T := by
    intro n
    rw [coeff_sub, hG0c]
    split_ifs with h
    · exact haT n
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hG01 : ∀ n, w (G0.coeff n) ≤ 1 := by
    intro n; rw [hG0c]; split_ifs
    · exact ha1 n
    · simp
  have hG0S : ∀ n, G0.coeff n ∈ Algebra.adjoin (valuationRing k w) S := by
    intro n; rw [hG0c]; split_ifs
    · exact haS n
    · exact zero_mem _
  have hθR : θ ∈ C.R := by
    rw [← SetLike.mem_coe, hR]
    exact ⟨θ, Algebra.mem_sup_right (Algebra.subset_adjoin rfl), 1, one_mem _, map_one _, by simp⟩
  have hθ1 : w θ ≤ 1 := C.le_one hθR
  have hθK : θ ∈ K := C.mem_field hθR
  have e0 : G0 = G - (G - G0) := by ring
  have h0θ : w (G0.eval θ) < 1 := by
    rw [e0, eval_sub, hGθ, zero_sub, Valuation.map_neg]
    exact (eval_le hΔ hθ1).trans_lt hT1
  have h0'θ : w ((derivative G0).eval θ) = 1 := by
    rw [e0, derivative_sub, eval_sub, Valuation.map_sub_eq_of_lt_left, hG'θ]
    rw [hG'θ]
    exact (eval_le (coeff_derivative_le hΔ) hθ1).trans_lt hT1
  have hG0ne : G0 ≠ 0 := fun h => by
    rw [h] at h0'θ; simp at h0'θ
  have hSK : Algebra.adjoin (valuationRing k w) S ≤ ToricRefinement.residueSubfield w K :=
    Algebra.adjoin_le fun a ha => C.mem_field (hSR a ha)
  obtain ⟨θ₁, hθ₁h, hθ₁0, hθ₁c, -⟩ := hH1 K G0 θ (fun i => ⟨(hB K).2.1 (hSK (hG0S i)), hG01 i⟩)
    ((hB K).2.1 hθK) hθ1 (by rw [h0'θ]; simpa using h0θ)
  rw [h0'θ] at hθ₁c
  have hθ₁1 : w θ₁ ≤ 1 := by
    rw [show θ₁ = (θ₁ - θ) + θ by ring]
    exact (w.map_add _ _).trans (max_le hθ₁c.le hθ1)
  set g : ULift.{u} {i // i ≠ i0} → Ω := fun i => C.parameter i.down.1 with hgdef
  set l0 : IntermediateField k Ω := adjoin k (Set.range g) with hl0
  set l : IntermediateField k Ω := l0 ⊔ k⟮θ₁⟯ with hl
  set L1 : IntermediateField k Ω := l ⊔ k⟮T⟯ with hL1
  have htl0 : ∀ i, i ≠ i0 → C.parameter i ∈ l0 := fun i hi => subset_adjoin k _ ⟨⟨⟨i, hi⟩⟩, rfl⟩
  have hxl0 : ∀ i, C.x i ∈ l0 := fun i => htl0 (Sum.inl i) (by simp [hi0])
  have hWl0 : ∀ i, C.W i ∈ l0 := fun i => htl0 (Sum.inr (Sum.inr i)) (by simp [hi0])
  have hSl0 : ∀ a ∈ S, a ∈ l0 := by
    rintro a (rfl | ⟨i, hi, rfl⟩)
    · have hprod : ∏ i, C.x i ≠ 0 := fun h => by
        have := C.prod_eq
        rw [h, mul_zero] at this
        exact C.pi_ne ((map_eq_zero _).1 this.symm)
      rw [eq_div_of_mul_eq hprod C.prod_eq]
      exact l0.div_mem (l0.algebraMap_mem _) (prod_mem fun i _ => hxl0 i)
    · exact htl0 i hi
  have hSl0' : Algebra.adjoin (valuationRing k w) S ≤ ToricRefinement.residueSubfield w l0 := Algebra.adjoin_le hSl0
  have hθ₁int : IsIntegral l0 θ₁ := isIntegral_of_isRoot (fun i => hSl0' (hG0S i)) hG0ne hθ₁0
  have hl0l : l0 ≤ l := le_sup_left
  have hθ₁l : θ₁ ∈ l := (le_sup_right : k⟮θ₁⟯ ≤ l) (mem_adjoin_simple_self k _)
  have hlL1 : l ≤ L1 := le_sup_left
  have hTL1 : T ∈ L1 := (le_sup_right : k⟮T⟯ ≤ L1) (mem_adjoin_simple_self k _)
  have hlfg : l.FG := fg_sup (fg_adjoin_of_finite (Set.finite_range g)) (fg_adjoin_of_finite (Set.finite_singleton _))
  have hlfin : Algebra.EssFiniteType k l := essFiniteType_iff.2 hlfg
  have hL1fin : Algebra.EssFiniteType k L1 :=
    essFiniteType_iff.2 (fg_sup hlfg (fg_adjoin_of_finite (Set.finite_singleton _)))
  obtain ⟨E, hE⟩ := (hB K).1
  obtain ⟨E1, hE1⟩ := (hB L1).1
  have hKE : K ≤ E := fun b hb => by rw [← SetLike.mem_coe, hE]; exact (hB K).2.1 hb
  have hL1E1 : L1 ≤ E1 := fun b hb => by rw [← SetLike.mem_coe, hE1]; exact (hB L1).2.1 hb
  have hL1E : L1 ≤ E := by
    refine sup_le (sup_le (adjoin_le_iff.2 ?_) (adjoin_le_iff.2 ?_)) (adjoin_le_iff.2 ?_)
    · rintro _ ⟨i, rfl⟩; exact hKE (C.mem_field (htR _))
    · intro b hb; rw [Set.mem_singleton_iff] at hb; subst hb; rw [SetLike.mem_coe, ← SetLike.mem_coe, hE]; exact hθ₁h
    · intro b hb; rw [Set.mem_singleton_iff] at hb; subst hb; exact hKE (C.mem_field (htR _))
  have hB0L1 : C.base ≤ ToricRefinement.residueSubfield w L1 := hB0.trans (Algebra.adjoin_le (by
    rintro b (rfl | hb)
    · exact hTL1
    · exact hlL1 (hl0l (hSl0 b hb))))
  obtain ⟨h2a, h2b⟩ := ToricRefinement.residueField_isSeparable_of_isSeparable hG1 (coeff_derivative_le hG1) hθ₁1 hθ1 hθ₁c (by rw [hGθ]; simp) hG'θ
  obtain ⟨θ', hθ'h, hθ'0, hθ'c, -⟩ := hH1 L1 G θ₁ (fun i => ⟨(hB L1).2.1 (hB0L1 (hGc i)), hG1 i⟩)
    ((hB L1).2.1 (hlL1 hθ₁l)) hθ₁1 (by rw [h2b]; simpa using h2a)
  rw [h2b] at hθ'c
  have hθθ' : θ' = θ := hH2 G θ θ' hG1 hθ1 hGθ hθ'0 (by
    rw [hG'θ, show θ' - θ = (θ' - θ₁) + (θ₁ - θ) by ring]
    exact w.map_add_lt hθ'c hθ₁c)
  have hθE1 : θ ∈ E1 := by rw [← SetLike.mem_coe, hE1, ← hθθ']; exact hθ'h
  have hRE1 : ∀ f ∈ C.R, f ∈ E1 := by
    intro f hf
    rw [← SetLike.mem_coe, hR] at hf
    obtain ⟨g₁, hg₁, h₁, hh₁, -, rfl⟩ := hf
    have hle : C.base ⊔ Algebra.adjoin (valuationRing k w) {θ} ≤ ToricRefinement.residueSubfield w E1 :=
      sup_le (hB0L1.trans fun b hb => hL1E1 hb) (Algebra.adjoin_le (by
        intro b hb; rw [Set.mem_singleton_iff] at hb; subst hb; exact hθE1))
    exact E1.div_mem (hle hg₁) (hle hh₁)
  have hKE1 : K ≤ E1 := by
    intro f hf
    obtain ⟨g₁, hg₁, h₁, hh₁, rfl⟩ := (C.aff.choose_spec.1.2.2 f).1 hf
    exact E1.div_mem (hRE1 _ (ToricRefinement.bound_le_subring C hg₁)) (hRE1 _ (ToricRefinement.bound_le_subring C hh₁))
  have hhens : henselization w L1 = henselization w K :=
    Set.Subset.antisymm ((hB K).2.2.1 L1 (by rw [← hE]; exact hL1E)) ((hB L1).2.2.1 K (by rw [← hE1]; exact hKE1))
  obtain ⟨-, hrs⟩ := invariant_of_isAlgClosedNontrivialCountableValued hw hhens
  have hcard : Fintype.card {i // i ≠ i0} + 1 = C.r + C.c + C.s := by
    have h1 := Fintype.card_congr (Equiv.optionSubtypeNe i0)
    rw [Fintype.card_option] at h1
    rw [h1]; simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have htr0 : Cardinal.mk (ULift.{u} {i // i ≠ i0}) = Algebra.trdeg k l0 :=
    AdditiveCurves.SeparableValuationBounds.trdeg_eq_of_transcendenceBasis l0 g (fun i => subset_adjoin k _ ⟨i, rfl⟩)
      (hind.comp _ (Subtype.val_injective.comp ULift.down_injective))
      (fun b hb => isIntegral_algebraMap (x := (⟨b, hb⟩ : l0)))
  have htr : Algebra.trdeg k l + 1 = Algebra.trdeg k K := by
    rw [← Desingularization.SemistableReduction.RegularModels.ChartExpansion.AffineChartGluing.trdeg_eq_of_isIntegral hl0l (isIntegral_sup_of_simple hθ₁int), ← htr0, ← C.dim_eq, ← hcard,
      Cardinal.mk_fintype, Fintype.card_ulift]
    push_cast; rfl
  have hA := AlgebraicallyClosedValuedField.rationalRank_add_residueTrdeg_le hw
  have hmono := (AlgebraicallyClosedValuedField.ramificationIndex_mul_inertiaDegree_le hw l L1 hlL1).2.1 hL1fin
  have hr : rationalRank k (restrict w l) = rationalRank k (restrict w K) :=
    le_antisymm (hmono.1.trans hrs.1.le)
      (C.r_eq ▸ Desingularization.SemistableReduction.RegularModels.ChartExpansion.AbhyankarInequality.le_rationalRank hw hA hlfin (fun i => hl0l (hxl0 i)) C.valIndep)
  have hs : residueTranscendenceDegree k (restrict w l) = residueTranscendenceDegree k (restrict w K) :=
    le_antisymm (hmono.2.trans hrs.2.le)
      (C.s_eq ▸ Desingularization.SemistableReduction.RegularModels.ChartExpansion.AbhyankarInequality.le_residueTrdeg hw hA hlfin (fun i => hl0l (hWl0 i)) C.resIndep)
  exact ⟨l, T, hlfin, htr, hhens, hr, hs⟩

theorem forall_le_of_isAlgClosedNontrivialCountableValued : ReductionImplications.UniversalDescent.{u} := fun _ _ _ _ _ _ _ _ _ _ _ hG _ _ C _ hc => le_of_isAlgClosedNontrivialCountableValued hG C hc

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
