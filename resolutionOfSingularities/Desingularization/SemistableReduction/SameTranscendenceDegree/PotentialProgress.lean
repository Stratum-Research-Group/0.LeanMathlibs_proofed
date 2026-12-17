import Desingularization.SemistableReduction.SameTranscendenceDegree.MinpolyDegreeAdjoin
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.PotentialDecrease
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isIntegral_of_mem {L : IntermediateField k Ω} {x : Ω} (hx : x ∈ L) : IsIntegral L x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : L))

theorem mem_sup_adjoin_self (L : IntermediateField k Ω) (x : Ω) : x ∈ (L ⊔ k⟮x⟯ : IntermediateField k Ω) :=
  (le_sup_right : k⟮x⟯ ≤ L ⊔ k⟮x⟯) (mem_adjoin_simple_self k x)

theorem isRankOneFunctionFieldValuation_sup_adjoin (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) {l : IntermediateField k Ω} (hl : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w l)) (a : Ω) :
    Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w (l ⊔ k⟮a⟯ : IntermediateField k Ω)) := by
  refine ⟨essFiniteType_sup_adjoin hl.1 a, fun c hc => hw c hc, ?_⟩
  obtain ⟨x, hx0, hx1⟩ := hl.2.2
  exact ⟨⟨x, (le_sup_left : l ≤ l ⊔ k⟮a⟯) x.2⟩, hx0, hx1⟩

theorem transcendental_of_le_of_isIntegral {l L : IntermediateField k Ω} (hle : l ≤ L) (hL : ∀ b ∈ L, IsIntegral l b)
    {U : Ω} (hU : Transcendental l U) : Transcendental L U := fun h =>
  hU (isIntegral_trans hle hL h.isIntegral).isAlgebraic

theorem transcendental_sub {L : IntermediateField k Ω} {U a : Ω} (hU : Transcendental L U)
    (ha : a ∈ L) : Transcendental L (U - a) := fun h => by
  apply hU
  have := h.isIntegral.add (isIntegral_of_mem ha)
  rw [sub_add_cancel] at this
  exact this.isAlgebraic

theorem sup_adjoin_sub_eq {L : IntermediateField k Ω} {U a : Ω} (ha : a ∈ L) :
    (L ⊔ k⟮U - a⟯ : IntermediateField k Ω) = L ⊔ k⟮U⟯ := by
  apply le_antisymm
  · exact sup_le le_sup_left (adjoin_simple_le_iff.2
      (sub_mem (mem_sup_adjoin_self L U) ((le_sup_left : L ≤ L ⊔ k⟮U⟯) ha)))
  · refine sup_le le_sup_left (adjoin_simple_le_iff.2 ?_)
    have := add_mem (mem_sup_adjoin_self L (U - a)) ((le_sup_left : L ≤ L ⊔ k⟮U - a⟯) ha)
    rwa [sub_add_cancel] at this

theorem sameRatRankResTrdeg_of_forall_isIntegral (hRS : ImmediateExtensions.RatRankResTrdegImmediateAndMonotone k Ω w) {l K : IntermediateField k Ω} (hle : l ≤ K)
    (hK : ∀ b ∈ K, IsIntegral l b) : SameRatRankResTrdeg w l K :=
  (hRS l K hle).1 fun b hb hb0 => ⟨b, hK b hb, by
    rw [sub_self, map_zero]; exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hb0)⟩

theorem sameRatRankResTrdeg_sup_adjoin_of_isIntegral (hRS : ImmediateExtensions.RatRankResTrdegImmediateAndMonotone k Ω w) {l : IntermediateField k Ω} {U a : Ω}
    (hS : SameRatRankResTrdeg w l (l ⊔ k⟮U⟯)) (ha : IsIntegral l a) :
    SameRatRankResTrdeg w (l ⊔ k⟮a⟯ : IntermediateField k Ω) ((l ⊔ k⟮a⟯ : IntermediateField k Ω) ⊔ k⟮U⟯) := by
  have hA := sameRatRankResTrdeg_of_forall_isIntegral hRS (le_sup_left : l ≤ l ⊔ k⟮a⟯) (isIntegral_of_mem_sup_adjoin ha)
  have hle : (l ⊔ k⟮U⟯ : IntermediateField k Ω) ≤ (l ⊔ k⟮a⟯ : IntermediateField k Ω) ⊔ k⟮U⟯ :=
    sup_le_sup_right le_sup_left _
  have hC : SameRatRankResTrdeg w (l ⊔ k⟮U⟯ : IntermediateField k Ω) ((l ⊔ k⟮a⟯ : IntermediateField k Ω) ⊔ k⟮U⟯) := by
    refine sameRatRankResTrdeg_of_forall_isIntegral hRS hle ?_
    rw [sup_right_comm]
    exact isIntegral_of_mem_sup_adjoin (isIntegral_mono le_sup_left ha)
  exact ⟨hA.1.symm.trans (hS.1.trans hC.1), hA.2.symm.trans (hS.2.trans hC.2)⟩

theorem isIntegral_of_mem_roots {l : IntermediateField k Ω} {ψ : Polynomial Ω} (hψ : ψ ≠ 0) (hCf : CoeffsMem l ψ)
    {τ : Ω} (hτ : τ ∈ ψ.roots) : IsIntegral l τ := by
  have hl : ψ ∈ lifts (algebraMap l Ω) := (lifts_iff_coeff_lifts ψ).2 fun n => ⟨⟨_, hCf n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts ψ).1 hl
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hψ (by rw [← hq, Polynomial.map_zero])
  refine IsAlgebraic.isIntegral ⟨q, hq0, ?_⟩
  rw [aeval_def, ← eval_map, hq]
  exact (mem_roots hψ).1 hτ

theorem potential_le_of_le {l L : IntermediateField k Ω} (hle : l ≤ L) (U : Ω) (ψ : Polynomial Ω) :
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

theorem exists_henselizationField_eq (hB : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w) (l : IntermediateField k Ω) :
    ∃ E : IntermediateField k Ω, (E : Set Ω) = Desingularization.henselization w l ∧ henselizationField w l = E := by
  obtain ⟨E, hE⟩ := (hB l).1
  refine ⟨E, hE, ?_⟩
  unfold henselizationField
  rw [← hE, adjoin_self]

theorem rootDegreeSum_taylor_lt (hB : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w) {l : IntermediateField k Ω} {U a : Ω} {ψ : Polynomial Ω}
    (hψ : ψ ≠ 0) (hCf : CoeffsMem l ψ) (hUa : w (U - a) < infDist w U l)
    (hhyp : ∀ τ', IsIntegral l τ' → w (U - τ') < infDist w U l → a ∈ henselizationField w l ⊔ k⟮τ'⟯)
    (hpos : 0 < potential w (l ⊔ k⟮a⟯) U ψ) :
    rootDegreeSum w (l ⊔ k⟮a⟯ : IntermediateField k Ω) (taylor a ψ) < rootDegreeSum w l ψ := by
  classical
  have haL : a ∈ (l ⊔ k⟮a⟯ : IntermediateField k Ω) := mem_sup_adjoin_self l a
  have hint : ∀ τ ∈ ψ.roots, IsIntegral l τ := fun τ hτ => isIntegral_of_mem_roots hψ hCf hτ
  have hlE : l ≤ henselizationField w l := fun x hx => subset_adjoin k _ ((hB l).2.1 hx)
  have hE : henselizationField w l ≤ henselizationField w (l ⊔ k⟮a⟯) := adjoin.mono k _ _
    ((hB _).2.2.1 l fun x hx => (hB _).2.1 ((le_sup_left : l ≤ l ⊔ k⟮a⟯) hx))
  have haE' : a ∈ henselizationField w (l ⊔ k⟮a⟯) := subset_adjoin k _ ((hB _).2.1 haL)
  have haE : a ∉ henselizationField w l := by
    intro h
    obtain ⟨E, hE0, hfE⟩ := exists_henselizationField_eq hB l
    rw [hfE] at h
    have hd := ((hB l).2.2.2 E hE0).2.2 U
    have := ImmediateExtensions.HenselizationClosureDistance.infDist_le_valuation_sub w U E h
    rw [hd] at this
    exact absurd (this.trans_lt hUa) (lt_irrefl _)
  unfold rootDegreeSum
  rw [roots_taylor, Multiset.map_map]
  apply Multiset.sum_lt_sum
  · intro τ hτ
    simp only [Function.comp]
    rw [natDegree_minpoly_sub haE']
    exact natDegree_minpoly_le_of_le hE (isIntegral_mono hlE (hint τ hτ))
  · unfold potential at hpos
    obtain ⟨τ, hτ⟩ := Multiset.card_pos_iff_exists_mem.1 hpos
    obtain ⟨hτr, hc⟩ := Multiset.mem_filter.1 hτ
    refine ⟨τ, hτr, ?_⟩
    simp only [Function.comp]
    rw [natDegree_minpoly_sub haE']
    have hτd : w (U - τ) < infDist w U l := (hc a haL).trans hUa
    exact natDegree_minpoly_lt_of_mem_sup_adjoin (isIntegral_mono hlE (hint τ hτr)) (hhyp τ (hint τ hτr) hτd) haE
      (sup_le hE (adjoin_simple_le_iff.2 haE'))

end Desingularization.SemistableReduction.GoodCharts.PotentialDecrease

namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.PotentialDecrease

theorem potentialProgress_of_isTrivialOnBase {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hB : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w) (hRS : ImmediateExtensions.RatRankResTrdegImmediateAndMonotone k Ω w) :
    PotentialProgress k Ω w := by
  intro l U hSt
  obtain ⟨hV, hT, hS, hU⟩ := hSt
  refine ⟨?_, fun a ha => ?_⟩
  · intro τ hτ hle
    have hK : Algebra.EssFiniteType k (l ⊔ k⟮U⟯ : IntermediateField k Ω) := essFiniteType_sup_adjoin hV.1 U
    have hne : U - τ ≠ 0 := fun h => hT (by rw [sub_eq_zero.1 h]; exact hτ.isAlgebraic)
    obtain ⟨c, hc, hlt⟩ := (hRS l _ le_sup_left).2.2 hK hS (U - τ)
      ((isIntegral_of_mem (mem_sup_adjoin_self l U)).sub (isIntegral_mono le_sup_left hτ)) hne
    exact ⟨τ + c, hτ.add hc, by rw [show U - (τ + c) = U - τ - c by ring]; exact hlt.trans_le hle⟩
  have hlL : l ≤ (l ⊔ k⟮a⟯ : IntermediateField k Ω) := le_sup_left
  have hLint := isIntegral_of_mem_sup_adjoin ha
  have haL : a ∈ (l ⊔ k⟮a⟯ : IntermediateField k Ω) := mem_sup_adjoin_self l a
  have hVL := isRankOneFunctionFieldValuation_sup_adjoin hw hV a
  have hTL : Transcendental (l ⊔ k⟮a⟯ : IntermediateField k Ω) U := transcendental_of_le_of_isIntegral hlL hLint hT
  have hSL := sameRatRankResTrdeg_sup_adjoin_of_isIntegral hRS hS ha
  have hdle : infDist w U (l ⊔ k⟮a⟯) ≤ infDist w U l := ImmediateExtensions.HenselizationClosureDistance.infDist_le_infDist_of_le w U hlL
  refine ⟨trdeg_eq_of_forall_isIntegral hlL hLint, hVL, fun hd => ?_, fun h1 => ?_, fun ψ hψ hCf => ?_⟩
  · have heq : infDist w U (l ⊔ k⟮a⟯) = infDist w U l := le_antisymm hdle hd
    refine ⟨⟨hVL, hTL, hSL, ?_⟩, heq⟩
    rcases hU with h | ⟨h1, hc⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, fun c hc' => ?_⟩
      have hd1 : infDist w U l = 1 := le_antisymm
        (by simpa [h1] using ImmediateExtensions.HenselizationClosureDistance.infDist_le_valuation_sub w U l l.zero_mem) (ImmediateExtensions.HenselizationClosureDistance.le_infDist w U l hc)
      rw [← hd1, ← heq]
      exact ImmediateExtensions.HenselizationClosureDistance.infDist_le_valuation_sub w U _ hc'
  · exact ⟨hVL, transcendental_sub hTL haL, by rw [sup_adjoin_sub_eq haL]; exact hSL, Or.inl h1⟩
  · exact ⟨potential_le_of_le hlL U ψ, potential_taylor haL U ψ, fun hUa hhyp hpos => rootDegreeSum_taylor_lt hB hψ hCf hUa hhyp hpos⟩

end Desingularization.SemistableReduction.GoodCharts
