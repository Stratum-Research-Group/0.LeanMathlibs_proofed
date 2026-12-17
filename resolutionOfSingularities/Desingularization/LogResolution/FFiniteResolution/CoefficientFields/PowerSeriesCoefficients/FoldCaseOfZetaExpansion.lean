import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldCaseOfDominantCoefficient
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def FoldCaseOfZetaExpansion : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ₀ : Subfield Ω) (K₀ : Set Ω) (n r₀ d₀ : ℕ) (ψ : Ω), ψ ≠ 0 → ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n →
  (∃ F : Subfield Ω, (F : Set Ω) = K₀) →
  ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω), IsPrepared p w σ.toUniformizationState j a → IsRamifiedCase p w σ →
  ∀ (Sp : CoordinateChart p w σ.κ σ.l) (c : Ω) (e : ℕ) (ζ : Ω) (xn : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → Ω)
    (κS κ1 : Subfield Ω) (l1 : IntermediateField κ1 Ω) (S1 : CoordinateChart p w κ1 l1),
  RefinesMonomially p w σ.ch Sp → c ∈ σ.l → c ∈ Sp.ambientSubring → w (σ.U - c) = infDist w σ.U σ.l →
  (∀ g ∈ σ.l, w (σ.U - c) ≠ w g) → (∃ i : ℕ, e = p ^ i ∧ 1 ≤ i) → w ζ = 1 →
  (∃ ν : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ, ζ = (σ.U - c) ^ e / ∏ i, Sp.boundary p w i ^ ν i) →
  Desingularization.MultiplicativelyIndependentValues w xn → (∀ k, w (xn k) < 1) →
  (∀ k, ∃ (a : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ) (b : ℤ), xn k = (∏ i, Sp.boundary p w i ^ a i) * (σ.U - c) ^ b) →
  (∀ i, ∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ) (B : ℕ), Sp.boundary p w i = (∏ k, xn k ^ A k) * ζ ^ B) →
  (∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ) (B : ℕ), (∀ k, 1 ≤ A k) ∧ σ.U - c = (∏ k, xn k ^ A k) * ζ ^ B) →
  IsMonomialInChart p w Sp (a - c ^ p ^ j) →
  (∀ x ∈ κS, x ∈ adicCompletion w Sp.ambientSubring) → (∀ k, ((Sp.W k : Sp.S) : Ω) ∈ κS) →
  (∀ f ∈ adicCompletion w Sp.ambientSubring, ∃ g ∈ κS, w (f - g) < 1) → IsTriviallyValued w κS →
  κ1 ≤ κS → IsTriviallyValued w κ1 → ThickLocalUniformization.IsFFinite κ1 p →
  (∀ a ∈ σ.κ, ∃ b ∈ κ1, w (a - b) < 1) → (∀ b ∈ κ1, ∃ a ∈ σ.κ, w (a - b) < 1) →
  (∃ G : Finset Ω, (κS : Set Ω) = (IntermediateField.adjoin κ1 (G : Set Ω) : Set Ω)) →
  AlgebraicIndependent κS (Fin.append xn (fun i => ((Sp.y i : Sp.S) : Ω))) →
  (l1 : Set Ω) = (IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪
    Set.range (fun i => ((Sp.y i : Sp.S) : Ω))) : Set Ω) →
  (∀ f : Ω, f ∈ S1.ambientSubring ↔ ∃ g ∈ Algebra.adjoin κS (Set.range xn ∪ Set.range (fun i => ((Sp.y i : Sp.S) : Ω))),
      ∃ h ∈ Algebra.adjoin κS (Set.range xn ∪ Set.range (fun i => ((Sp.y i : Sp.S) : Ω))), w h = 1 ∧ f = g / h) →
  Set.range (S1.boundary p w) = Set.range xn →
  Set.range (fun i => ((S1.y i : S1.S) : Ω)) = Set.range (fun i => ((Sp.y i : Sp.S) : Ω)) →
  Desingularization.IsRankOneFunctionFieldValuation κ1 (Desingularization.restrict w l1) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l1) → Algebra.trdeg κ1 l1 + 1 = ((n + 1 : ℕ) : Cardinal) →
  ∀ (Ψζ : ℕ → Ω), (∀ i, Ψζ i ∈ adicCompletion w S1.ambientSubring) → ValuationHasSum w (fun i => Ψζ i * ζ ^ i) ψ →
  (∀ c' ∈ l1, 1 ≤ w (ζ - c')) →
  ∃ (S1p : CoordinateChart p w κ1 l1) (j1 : ℕ) (a1 w1 h1 δ1 : Ω) (w1log : Bool) (DD1 : ℕ → Ω → Ω) (sig1 : Ω → Ω),
    RefinesMonomially p w S1 S1p ∧ 1 ≤ j1 ∧ a1 ∈ l1 ∧ a1 ∈ S1p.ambientSubring ∧ w (ζ ^ p ^ j1 - a1) < 1 ∧
    (∀ j < j1, ∀ b ∈ l1, 1 ≤ w (ζ ^ p ^ j - b)) ∧
    w1 ∈ S1p.ambientSubring ∧ IsHasseDerivationAlong p w S1p w1 w1log DD1 ∧ h1 = DD1 1 a1 ∧ h1 ∈ S1p.ambientSubring ∧ w h1 = 1 ∧
    (∀ g ∈ S1p.ambientSubring, ValuationHasSum w (fun i => DD1 i g * δ1 ^ i) (sig1 g)) ∧
    (∀ f ∈ S1p.ambientSubring, ∀ g ∈ S1p.ambientSubring, sig1 (f * g) = sig1 f * sig1 g ∧ sig1 (f + g) = sig1 f + sig1 g) ∧
    sig1 1 = 1 ∧
    ValuationHasSum w (fun i => DD1 i a1 * δ1 ^ i) (ζ ^ p ^ j1) ∧ w δ1 < 1 ∧ w δ1 * w h1 = w (ζ ^ p ^ j1 - a1) ∧
    HasMonomialFrobeniusExpansion p w S1p Ψζ 0 1 a1 j1


variable {p}

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.DominantCoeffExpansion in
theorem foldCaseOfZetaExpansion : FoldCaseOfZetaExpansion.{u} p := by
  classical
  have hD : ExistsDominantCoeffInCompletion.{u} p := existsDominantCoeffInCompletion p
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ j a hP hIsRamifiedCase Sp c e ζ xn κS κ1 l1 S1 hRef hcl hcS hUc hUc' he hζ1
    hζν hxI hx1 hxn hbd hU0 hmono hκS1 hWκ hκS2 hκStr hκ1S hκ1tr hκ1f hκa hκb hκG hAI hl1 hS1 hS1bd hS1y hV1 hT1
    htr1 Ψζ hΨ hΨs hfold
  have hp : p.Prime := Fact.out
  obtain ⟨-, -, hUa, -, -⟩ := hP
  obtain ⟨i, rfl, -⟩ := he
  obtain ⟨ν, hν⟩ := hζν
  have hq : w (σ.U ^ p ^ j - a) < w (σ.U - c) ^ p ^ j := by rw [hUc]; exact hUa
  obtain ⟨g0, hg0R, hg0⟩ := exists_mem_valuation_zeta_pow_sub_lt_one Sp σ.U c a ζ j (p ^ i) ν hq ⟨i, rfl⟩ hν hζ1 hmono
  obtain ⟨b0, hb0κ, hb0⟩ := hκS2 g0 (AdicCompletionMembership.mem_adicCompletion_of_mem w _ hg0R)
  have hκl1 : ∀ x ∈ κS, x ∈ l1 := fun x hx => by
    have : x ∈ (l1 : Set Ω) := by
      rw [hl1]; exact IntermediateField.subset_adjoin κ1 _ (Or.inl (Or.inl hx))
    exact this
  have hex : ∃ j', ∃ b ∈ l1, w (ζ ^ p ^ j' - b) < 1 := by
    refine ⟨j, b0, hκl1 b0 hb0κ, ?_⟩
    have e1 : ζ ^ p ^ j - b0 = (ζ ^ p ^ j - g0) + (g0 - b0) := by ring
    rw [e1]; exact (Valuation.map_add _ _ _).trans_lt (max_lt hg0 hb0)
  set j1 := Nat.find hex with hj1def
  obtain ⟨b1, hb1l, hb1⟩ := Nat.find_spec hex
  have hmin : ∀ j' < j1, ∀ b ∈ l1, 1 ≤ w (ζ ^ p ^ j' - b) := fun j' hj' b hb => by
    by_contra hlt; push Not at hlt; exact Nat.find_min hex hj' ⟨b, hb, hlt⟩
  have hj1 : 1 ≤ j1 := by
    by_contra h0; push Not at h0
    have h00 : j1 = 0 := by omega
    have hb1' := hb1
    rw [← hj1def, h00, pow_zero, pow_one] at hb1'
    exact absurd (hfold b1 hb1l) (not_le.2 hb1')
  have hb1le : w b1 ≤ 1 := by
    have e1 : b1 = ζ ^ p ^ j1 - (ζ ^ p ^ j1 - b1) := by ring
    rw [e1]; refine (Valuation.map_sub _ _ _).trans (max_le ?_ hb1.le)
    rw [map_pow, hζ1, one_pow]
  have htr : Algebra.trdeg κ1 l1 = (n : Cardinal) := by
    have := htr1; push_cast at this; exact Cardinal.add_one_inj.mp this
  have hMonomialChartUniformization : Desingularization.MonomialChartUniformization κ1 (Desingularization.restrict w l1) := hE κ1 hκ1f l1 (Desingularization.restrict w l1) hV1 hT1 htr
  obtain ⟨S1a, hRa, hGa, -⟩ := existsRefinedChartWithMonomials p Ω w hc κ1 l1 hκ1f hV1 hT1 hMonomialChartUniformization S1 {b1} ∅
    (by intro g hg; rw [Finset.mem_singleton] at hg; subst hg; exact ⟨hb1l, hb1le⟩) (by simp)
  have hb1a : b1 ∈ S1a.ambientSubring := hGa b1 (Finset.mem_singleton_self _)
  have hΨne : ∃ k, Ψζ k ≠ 0 := by
    by_contra h; push Not at h
    apply hψ
    have h0 : ValuationHasSum w (fun i => Ψζ i * ζ ^ i) 0 :=
      AdicExpansion.valuationHasSum_congr w (fun i => by simp [h i]) (WeierstrassPreparation.valuationHasSum_zero w)
    exact WeierstrassPreparation.valuationHasSum_unique w hΨs h0
  have hΨa : ∀ k, Ψζ k ∈ adicCompletion w S1a.ambientSubring := fun k =>
    ClosedBallIdeal.adicCompletion_mono w (fun x hx => NextChart.mem_ambientSubring_of_refinesMonomially hRa hx) (hΨ k)
  obtain ⟨S2, hR2, hsub2, m, hm0, -, hdiv⟩ := hD Ω w hc κ1 l1 hκ1f hV1 hT1 hMonomialChartUniformization S1 S1a Ψζ hRa hΨa hΨne
  have hb12 : b1 ∈ S2.ambientSubring := hsub2 hb1a
  have hΨT : Filter.Tendsto (fun k => w (Ψζ k)) Filter.atTop (nhds 0) := by
    refine (tendsto_valuation_of_valuationHasSum hΨs).congr fun k => ?_
    simp [map_mul, map_pow, hζ1]
  obtain ⟨uu, K, Pk, huu, hu0, hu1, huT, hPc, hPd, hPK, hPm, hid⟩ :=
    exists_weierstrassExpansion_of_dominantCoeff hc hκ1f hV1 hT1 S2 Ψζ hΨT m hm0 hdiv b1 hb12 j1
  have hw2 : ∀ x : S2.ambientSubring, w (x : Ω) ≤ 1 := fun x => HasseDerivFrobenius.valuation_le_one_of_mem_ambientSubring w S2 x.2
  have hnhat : ∀ k i, (Polynomial.hasseDeriv i ((Pk k).map (iterateFrobenius Ω p j1))).eval b1 ∈ adicCompletion w S2.ambientSubring :=
    fun k i => HasseDerivFrobenius.eval_hasseDeriv_map_iterateFrobenius_mem_adicCompletion w S2.ambientSubring hw2 (Pk k) (hPc k) j1 i (AdicCompletionMembership.mem_adicCompletion_of_mem w _ hb12)
  have hψ0h : Ψζ m ∈ adicCompletion w S2.ambientSubring := ClosedBallIdeal.adicCompletion_mono w (fun x hx => hsub2 hx) (hΨa m)
  obtain ⟨S1p, hRp, hsubp, hGp, -, hMh⟩ := existsRefiningChartMonomial p Ω w hc κ1 l1 hκ1f hV1 hT1 hMonomialChartUniformization S1 S2 {b1} ∅
    ((insert (Ψζ m) ((Finset.range (K + 1) ×ˢ Finset.range (p ^ j1 + 1)).image
      (fun ki => (Polynomial.hasseDeriv ki.2 ((Pk ki.1).map (iterateFrobenius Ω p j1))).eval b1))).filter (· ≠ 0))
    hR2 (by intro g hg; rw [Finset.mem_singleton] at hg; subst hg; exact ⟨hb1l, hb1le⟩) (by simp)
    (by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image] at hx
      obtain ⟨hx | ⟨ki, -, rfl⟩, h0⟩ := hx
      · subst hx; exact ⟨hψ0h, h0⟩
      · exact ⟨hnhat _ _, h0⟩)
  have hb1p : b1 ∈ S1p.ambientSubring := hGp b1 (by simp)
  have hmono2p : adicCompletion w S2.ambientSubring ⊆ adicCompletion w S1p.ambientSubring := ClosedBallIdeal.adicCompletion_mono w (fun x hx => hsubp hx)
  have hψm : IsMonomialInCompletion w S1p.ambientSubring (S1p.boundary p w) (Ψζ m) := hMh _ (by simp [hm0])
  have hnlist : ∀ k i, (Polynomial.hasseDeriv i ((Pk k).map (iterateFrobenius Ω p j1))).eval b1 = 0 ∨
      IsMonomialInCompletion w S1p.ambientSubring (S1p.boundary p w) ((Polynomial.hasseDeriv i ((Pk k).map (iterateFrobenius Ω p j1))).eval b1) := by
    intro k i
    by_cases h0 : (Polynomial.hasseDeriv i ((Pk k).map (iterateFrobenius Ω p j1))).eval b1 = 0
    · exact Or.inl h0
    · right
      have hk : k < K + 1 := by
        by_contra hk; push Not at hk
        apply h0; rw [hPK k (by omega), Polynomial.map_zero, map_zero, Polynomial.eval_zero]
      have hi : i < p ^ j1 + 1 := by
        by_contra hi; push Not at hi
        exact h0 (HasseDerivFrobenius.eval_hasseDeriv_map_iterateFrobenius_eq_zero_of_natDegree_lt (Pk k) j1 i _ (by have := hPd k; omega))
      exact hMh _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(k, i),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hi⟩, rfl⟩), h0⟩)
  have hinf : (1 : ℝ≥0) ≤ ⨅ y : l1, w (b1 - (y : Ω) ^ p) := by
    have : Nonempty l1 := ⟨0⟩
    refine le_ciInf fun y => ?_
    by_contra hlt; push Not at hlt
    have e1 : ζ ^ p ^ j1 - (y : Ω) ^ p = (ζ ^ p ^ (j1 - 1) - y) ^ p := by
      rw [sub_pow_char, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hj1]
    have h2 : w (ζ ^ p ^ j1 - (y : Ω) ^ p) < 1 := by
      have e2 : ζ ^ p ^ j1 - (y : Ω) ^ p = (ζ ^ p ^ j1 - b1) + (b1 - (y : Ω) ^ p) := by ring
      rw [e2]; exact (Valuation.map_add _ _ _).trans_lt (max_lt hb1 hlt)
    rw [e1, map_pow] at h2
    have h3 : w (ζ ^ p ^ (j1 - 1) - y) < 1 := by
      by_contra h4; push Not at h4
      exact absurd h2 (not_lt.2 (one_le_pow₀ h4))
    exact absurd (hmin (j1 - 1) (by omega) y y.2) (not_le.2 h3)
  have hK := existsHasseCoordinateDistLeDeriv_of_distToPthPowersLeSupDerivation (distToPthPowersLeSupDerivation_of_existsDerivationBound p (existsDerivationBoundOfDistToPthPowers p)) (firstHasseOperatorIsDerivation p) (existsHasseOperatorsPreservingChartRing p)
  obtain ⟨wc, wlog, DD, hDD, hpres, hbound⟩ := hK Ω w hc κ1 l1 hκ1f hV1 hT1 S1p
    (chartCoordsArePBasis p Ω w κ1 l1 hκ1f hV1 S1p) b1 hb1p (lt_of_lt_of_le one_pos hinf)
  have hH1 : w (DD 1 b1) ≤ 1 := HasseDerivFrobenius.valuation_le_one_of_mem_ambientSubring w S1p (hpres 1 _ hb1p)
  have hHw : w (DD 1 b1) = 1 := le_antisymm hH1 (hinf.trans hbound)
  have hDD0 : DD 0 b1 = b1 := hDD.1 _ (AdicCompletionMembership.mem_adicCompletion_of_mem w _ hb1p)
  have hnewt : w (DD 0 b1 - ζ ^ p ^ j1) < w (DD 1 b1) ^ 2 := by
    rw [hDD0, hHw, one_pow, Valuation.map_sub_swap]; exact hb1
  obtain ⟨δ, hδeq, hδsum, -⟩ := newtonUniqueRootOnDisc Ω w hc (fun i => DD i b1) (ζ ^ p ^ j1) (w (DD 1 b1))
    (by rw [hHw]; exact one_pos) hH1 rfl (fun i _ => HasseDerivFrobenius.valuation_le_one_of_mem_ambientSubring w S1p (hpres i _ hb1p)) hnewt
  have hδeq' : w δ * w (DD 1 b1) = w (ζ ^ p ^ j1 - b1) := by
    rw [hδeq]; show w (DD 0 b1 - _) = _; rw [hDD0, Valuation.map_sub_swap]
  have hδ1 : w δ < 1 := by
    have h := hδeq'; rw [hHw, mul_one] at h; rw [h]; exact hb1
  obtain ⟨sg, hsg, -⟩ := existsTwistedRingHom p Ω w hc κ1 l1 S1p wc wlog DD hDD hpres δ hδ1
  let sig1 : Ω → Ω := fun g => if hg : g ∈ S1p.ambientSubring then sg ⟨g, hg⟩ else 0
  have hsig : ∀ g (hg : g ∈ S1p.ambientSubring), sig1 g = sg ⟨g, hg⟩ := fun g hg => dif_pos hg
  have ha1e : (b1 - (0 : Ω) ^ p ^ j1) / (1 : Ω) ^ p ^ j1 = b1 := by
    rw [zero_pow (pow_ne_zero _ hp.ne_zero), sub_zero, one_pow, div_one]
  refine ⟨S1p, j1, b1, (wc : Ω), DD 1 b1, δ, wlog, DD, sig1, hRp, hj1, hb1l, hb1p, hb1, hmin, wc.2, hDD, rfl,
    hpres 1 _ hb1p, hHw, ?_, ?_, ?_, hδsum, hδ1, hδeq', ?_⟩
  · intro g hg; rw [hsig g hg]; exact hsg ⟨g, hg⟩
  · intro f hf g hg
    rw [hsig _ (Subring.mul_mem _ hf hg), hsig _ (Subring.add_mem _ hf hg), hsig f hf, hsig g hg]
    exact ⟨by rw [← map_mul]; rfl, by rw [← map_add]; rfl⟩
  · rw [hsig 1 (Subring.one_mem _)]; exact map_one sg
  · refine ⟨Subring.zero_mem _, Subring.one_mem _, Ψζ m, uu, K, Pk, hψm, fun i => hmono2p (huu i), hu0, hu1, huT,
      fun k i => hmono2p (hPc k i), hPd, hPK, hPm, ?_, ?_⟩
    · intro z hz
      obtain ⟨sU, h1, h2⟩ := hid z hz
      refine ⟨sU, h1, ?_⟩
      rw [ha1e]
      exact AdicExpansion.valuationHasSum_congr w (fun i => by rw [zero_add, one_mul]) h2
    · intro k i; rw [ha1e]; exact hnlist k i


end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
