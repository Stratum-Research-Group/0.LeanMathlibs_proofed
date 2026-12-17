import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.MinpolyDegree
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.InductiveReduction
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.PotentialDecrease
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isIntegral_of_mem {L : IntermediateField k Ω} {x : Ω} (hx : x ∈ L) : IsIntegral L x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : L))

theorem mem_sup_adjoin (L : IntermediateField k Ω) (x : Ω) : x ∈ (L ⊔ k⟮x⟯ : IntermediateField k Ω) :=
  (le_sup_right : k⟮x⟯ ≤ L ⊔ k⟮x⟯) (mem_adjoin_simple_self k x)

theorem isFunctionField_sup (hw : ValuedFieldExtensions.trivialValuation k Ω w) {l : IntermediateField k Ω} (hl : IsValuedFunctionFieldOverGround k (restrict w l)) (a : Ω) :
    IsValuedFunctionFieldOverGround k (restrict w (l ⊔ k⟮a⟯ : IntermediateField k Ω)) := by
  refine ⟨essFiniteType_sup hl.1 a, hl.2.1, ?_⟩
  obtain ⟨x, hx0, hx1⟩ := hl.2.2
  exact ⟨⟨x, (le_sup_left : l ≤ l ⊔ k⟮a⟯) x.2⟩, hx0, hx1⟩

theorem transcendental_of_trdeg {l L : IntermediateField k Ω} (hle : l ≤ L) (hL : ∀ b ∈ L, IsIntegral l b)
    {U : Ω} (hU : Transcendental l U) : Transcendental L U := fun h =>
  hU (isIntegral_trans hle hL h.isIntegral).isAlgebraic

theorem transcendental_sub {L : IntermediateField k Ω} {U a : Ω} (hU : Transcendental L U)
    (ha : a ∈ L) : Transcendental L (U - a) := fun h => by
  apply hU
  have := h.isIntegral.add (isIntegral_of_mem ha)
  rw [sub_add_cancel] at this
  exact this.isAlgebraic

theorem sup_sub {L : IntermediateField k Ω} {U a : Ω} (ha : a ∈ L) :
    (L ⊔ k⟮U - a⟯ : IntermediateField k Ω) = L ⊔ k⟮U⟯ := by
  apply le_antisymm
  · exact sup_le le_sup_left (adjoin_simple_le_iff.2
      (sub_mem (mem_sup_adjoin L U) ((le_sup_left : L ≤ L ⊔ k⟮U⟯) ha)))
  · refine sup_le le_sup_left (adjoin_simple_le_iff.2 ?_)
    have := add_mem (mem_sup_adjoin L (U - a)) ((le_sup_left : L ≤ L ⊔ k⟮U - a⟯) ha)
    rwa [sub_add_cancel] at this

theorem eq_of_isAlgebraic (hRS : ValuedFieldExtensions.RationalRankResidueTranscendenceDegreeBounds k Ω w) {l K : IntermediateField k Ω} (hle : l ≤ K)
    (hK : ∀ b ∈ K, IsIntegral l b) : HasSameRationalRankAndResidueTranscendenceDegree w l K :=
  (hRS l K hle).1 fun b hb hb0 => ⟨b, hK b hb, by
    rw [sub_self, map_zero]; exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hb0)⟩

theorem eq_of_invariant (hRS : ValuedFieldExtensions.RationalRankResidueTranscendenceDegreeBounds k Ω w) {l : IntermediateField k Ω} {U a : Ω}
    (hS : HasSameRationalRankAndResidueTranscendenceDegree w l (l ⊔ k⟮U⟯)) (ha : IsIntegral l a) :
    HasSameRationalRankAndResidueTranscendenceDegree w (l ⊔ k⟮a⟯ : IntermediateField k Ω) ((l ⊔ k⟮a⟯ : IntermediateField k Ω) ⊔ k⟮U⟯) := by
  have hA := eq_of_isAlgebraic hRS (le_sup_left : l ≤ l ⊔ k⟮a⟯) (isIntegral_sup ha)
  have hle : (l ⊔ k⟮U⟯ : IntermediateField k Ω) ≤ (l ⊔ k⟮a⟯ : IntermediateField k Ω) ⊔ k⟮U⟯ :=
    sup_le_sup_right le_sup_left _
  have hC : HasSameRationalRankAndResidueTranscendenceDegree w (l ⊔ k⟮U⟯ : IntermediateField k Ω) ((l ⊔ k⟮a⟯ : IntermediateField k Ω) ⊔ k⟮U⟯) := by
    refine eq_of_isAlgebraic hRS hle ?_
    rw [sup_right_comm]
    exact isIntegral_sup (isIntegral_mono le_sup_left ha)
  exact ⟨hA.1.symm.trans (hS.1.trans hC.1), hA.2.symm.trans (hS.2.trans hC.2)⟩

theorem isIntegral_root {l : IntermediateField k Ω} {ψ : Polynomial Ω} (hψ : ψ ≠ 0) (hCf : Coefficients l ψ)
    {τ : Ω} (hτ : τ ∈ ψ.roots) : IsIntegral l τ := by
  have hl : ψ ∈ lifts (algebraMap l Ω) := (lifts_iff_coeff_lifts ψ).2 fun n => ⟨⟨_, hCf n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts ψ).1 hl
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hψ (by rw [← hq, Polynomial.map_zero])
  refine IsAlgebraic.isIntegral ⟨q, hq0, ?_⟩
  rw [aeval_def, ← eval_map, hq]
  exact (mem_roots hψ).1 hτ

theorem potential_mono {l L : IntermediateField k Ω} (hle : l ≤ L) (U : Ω) (ψ : Polynomial Ω) :
    potential w L U ψ ≤ potential w l U ψ := by
  classical
  unfold potential
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun τ h c hc => h c (hle hc))

theorem potential_taylor {L : IntermediateField k Ω} {a : Ω} (ha : a ∈ L) (U : Ω) (ψ : Polynomial Ω) :
    potential w L (U - a) (taylor a ψ) = potential w L U ψ := by
  classical
  unfold potential
  rw [roots_taylor, Multiset.filter_map, Multiset.card_map]
  congr 1
  apply Multiset.filter_congr
  intro τ _
  simp only [Function.comp]
  rw [show U - a - (τ - a) = U - τ by ring]
  constructor
  · intro h c hc
    have := h (c - a) (sub_mem hc ha)
    rwa [show U - a - (c - a) = U - c by ring] at this
  · intro h c hc
    rw [show U - a - c = U - (a + c) by ring]
    exact h (a + c) (add_mem ha hc)

theorem minpoly_eq (hB : ValuedFieldExtensions.HenselizationUniversalProperty k Ω w) (l : IntermediateField k Ω) :
    ∃ E : IntermediateField k Ω, (E : Set Ω) = henselization w l ∧ heightFunction w l = E := by
  obtain ⟨E, hE⟩ := (hB l).1
  refine ⟨E, hE, ?_⟩
  unfold heightFunction
  rw [← hE, adjoin_self]

theorem separableDegree_lt (hB : ValuedFieldExtensions.HenselizationUniversalProperty k Ω w) {l : IntermediateField k Ω} {U a : Ω} {ψ : Polynomial Ω}
    (hψ : ψ ≠ 0) (hCf : Coefficients l ψ) (hUa : w (U - a) < dist w U l)
    (hhyp : ∀ τ', IsIntegral l τ' → w (U - τ') < dist w U l → a ∈ heightFunction w l ⊔ k⟮τ'⟯)
    (hpos : 0 < potential w (l ⊔ k⟮a⟯) U ψ) :
    separableDegree w (l ⊔ k⟮a⟯ : IntermediateField k Ω) (taylor a ψ) < separableDegree w l ψ := by
  classical
  have haL : a ∈ (l ⊔ k⟮a⟯ : IntermediateField k Ω) := mem_sup_adjoin l a
  have hint : ∀ τ ∈ ψ.roots, IsIntegral l τ := fun τ hτ => isIntegral_root hψ hCf hτ
  have hlE : l ≤ heightFunction w l := fun x hx => subset_adjoin k _ ((hB l).2.1 hx)
  have hE : heightFunction w l ≤ heightFunction w (l ⊔ k⟮a⟯) := adjoin.mono k _ _
    ((hB _).2.2.1 l fun x hx => (hB _).2.1 ((le_sup_left : l ≤ l ⊔ k⟮a⟯) hx))
  have haE' : a ∈ heightFunction w (l ⊔ k⟮a⟯) := subset_adjoin k _ ((hB _).2.1 haL)
  have haE : a ∉ heightFunction w l := by
    intro h
    obtain ⟨E, hE0, hfE⟩ := minpoly_eq hB l
    rw [hfE] at h
    have hd := ((hB l).2.2.2 E hE0).2.2 U
    have := ValuedFieldExtensions.HenselizationClosure.dist_le w U E h
    rw [hd] at this
    exact absurd (this.trans_lt hUa) (lt_irrefl _)
  unfold separableDegree
  rw [roots_taylor, Multiset.map_map]
  apply Multiset.sum_lt_sum
  · intro τ hτ
    simp only [Function.comp]
    rw [natDegree_minpoly_sub haE']
    exact natDegree_minpoly_mono hE (isIntegral_mono hlE (hint τ hτ))
  · unfold potential at hpos
    obtain ⟨τ, hτ⟩ := Multiset.card_pos_iff_exists_mem.1 hpos
    obtain ⟨hτr, hc⟩ := Multiset.mem_filter.1 hτ
    refine ⟨τ, hτr, ?_⟩
    simp only [Function.comp]
    rw [natDegree_minpoly_sub haE']
    have hτd : w (U - τ) < dist w U l := (hc a haL).trans hUa
    exact natDegree_minpoly_lt (isIntegral_mono hlE (hint τ hτr)) (hhyp τ (hint τ hτr) hτd) haE
      (sup_le hE (adjoin_simple_le_iff.2 haE'))

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.PotentialDecrease

namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion.PotentialDecrease

theorem productOfFactors_taylorCoefficients {Ω : Type u} [Field Ω] (a : Ω) (ψ : Finset (Polynomial Ω)) : productOfFactors (taylorCoefficients a ψ) = taylor a (productOfFactors ψ) := by
  classical
  unfold productOfFactors taylorCoefficients
  rw [Finset.prod_image fun P _ Q _ h => taylor_injective a h]
  induction ψ using Finset.induction_on with
  | empty => simp
  | insert P s hP ih => rw [Finset.prod_insert hP, Finset.prod_insert hP, taylor_mul, ih]

theorem exists_smaller_minpoly_degree {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} (hw : ValuedFieldExtensions.trivialValuation k Ω w) (hB : ValuedFieldExtensions.HenselizationUniversalProperty k Ω w) (hRS : ValuedFieldExtensions.RationalRankResidueTranscendenceDegreeBounds k Ω w) :
    DecreasesInvariant k Ω w := by
  intro l U hSt
  obtain ⟨hV, hT, hS, hU⟩ := hSt
  refine ⟨?_, fun a ha => ?_⟩
  · intro τ hτ hle
    have hK : Algebra.EssFiniteType k (l ⊔ k⟮U⟯ : IntermediateField k Ω) := essFiniteType_sup hV.1 U
    have hne : U - τ ≠ 0 := fun h => hT (by rw [sub_eq_zero.1 h]; exact hτ.isAlgebraic)
    obtain ⟨c, hc, hlt⟩ := (hRS l _ le_sup_left).2.2 hK hS (U - τ)
      ((isIntegral_of_mem (mem_sup_adjoin l U)).sub (isIntegral_mono le_sup_left hτ)) hne
    exact ⟨τ + c, hτ.add hc, by rw [show U - (τ + c) = U - τ - c by ring]; exact hlt.trans_le hle⟩
  have hlL : l ≤ (l ⊔ k⟮a⟯ : IntermediateField k Ω) := le_sup_left
  have hLint := isIntegral_sup ha
  have haL : a ∈ (l ⊔ k⟮a⟯ : IntermediateField k Ω) := mem_sup_adjoin l a
  have hVL := isFunctionField_sup hw hV a
  have hTL : Transcendental (l ⊔ k⟮a⟯ : IntermediateField k Ω) U := transcendental_of_trdeg hlL hLint hT
  have hSL := eq_of_invariant hRS hS ha
  have hdle : dist w U (l ⊔ k⟮a⟯) ≤ dist w U l := ValuedFieldExtensions.HenselizationClosure.dist_antitone w U hlL
  refine ⟨trdeg_eq hlL hLint, hVL, fun hd => ?_, fun h1 => ?_, fun ψ hψ hCf => ?_⟩
  · have heq : dist w U (l ⊔ k⟮a⟯) = dist w U l := le_antisymm hdle hd
    refine ⟨⟨hVL, hTL, hSL, ?_⟩, heq⟩
    rcases hU with h | ⟨h1, hc⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, fun c hc' => ?_⟩
      have hd1 : dist w U l = 1 := le_antisymm
        (by simpa [h1] using ValuedFieldExtensions.HenselizationClosure.dist_le w U l l.zero_mem) (ValuedFieldExtensions.HenselizationClosure.le_dist w U l hc)
      rw [← hd1, ← heq]
      exact ValuedFieldExtensions.HenselizationClosure.dist_le w U _ hc'
  · exact ⟨hVL, transcendental_sub hTL haL, by rw [sup_sub haL]; exact hSL, Or.inl h1⟩
  · refine ⟨potential_mono hlL U (productOfFactors ψ), ?_, fun hUa hhyp hpos => ?_⟩
    · show potential w _ (U - a) (productOfFactors (taylorCoefficients a ψ)) = potential w _ U (productOfFactors ψ)
      rw [productOfFactors_taylorCoefficients]; exact potential_taylor haL U _
    · rw [productOfFactors_taylorCoefficients]
      exact separableDegree_lt hB (AffineChartGluing.prodList_ne_zero hψ) (AffineChartGluing.coeffVal_prodList hCf) hUa hhyp hpos

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
