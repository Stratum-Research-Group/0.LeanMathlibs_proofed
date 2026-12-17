import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ZetaExpansionApproximation
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ZetaExpansion IsLocalRing

variable (p : ℕ) [Fact p.Prime]

def ExistsZetaExpansionOfMonomialSeries : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → IsTriviallyValued w κ → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) →
    ThickLocalUniformization.IsThick p (Desingularization.restrict w l) →
  ∀ (Sp : CoordinateChart p w κ l) (κS κ1 : Subfield Ω) (l1 : IntermediateField κ1 Ω) (S1 : CoordinateChart p w κ1 l1)
    (ζ U0 ψ μ : Ω) (xn : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → Ω) (psc E : ℕ → Ω) (J : ℕ)
    (N : ℕ → Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℕ) (B : ℕ → ℕ) (P : ℕ → ℕ → Prop) [∀ t j, Decidable (P t j)],
  w ζ = 1 → Desingularization.MultiplicativelyIndependentValues w xn → (∀ k, w (xn k) < 1) →
  (∀ i, ∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℕ) (B : ℕ), Sp.boundary p w i = (∏ k, xn k ^ A k) * ζ ^ B) →
  (∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℕ) (B : ℕ), (∀ k, 1 ≤ A k) ∧ U0 = (∏ k, xn k ^ A k) * ζ ^ B) →
  (∀ x ∈ κS, x ∈ adicCompletion w Sp.ambientSubring) → (∀ f ∈ adicCompletion w Sp.ambientSubring, ∃ g ∈ κS, w (f - g) < 1) → IsTriviallyValued w κS →
  κ1 ≤ κS →
  (l1 : Set Ω) = (IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪
    Set.range (fun i => ((Sp.y i : Sp.S) : Ω))) : Set Ω) →
  (∀ f : Ω, f ∈ S1.ambientSubring ↔ ∃ g ∈ Algebra.adjoin κS (Set.range xn ∪ Set.range (fun i => ((Sp.y i : Sp.S) : Ω))),
      ∃ h ∈ Algebra.adjoin κS (Set.range xn ∪ Set.range (fun i => ((Sp.y i : Sp.S) : Ω))), w h = 1 ∧ f = g / h) →
  (∀ j, psc j ∈ adicCompletion w Sp.ambientSubring) → ValuationHasSum w (fun j => psc j * U0 ^ j) ψ →
  (∀ j, J < j → ∃ g : Fin (J + 1) → Ω, (∀ i, g i ∈ adicCompletion w Sp.ambientSubring) ∧ psc j = ∑ i, g i * psc i) →
  (∀ j, j ≤ J → psc j ≠ 0 → E j ∈ adicCompletion w Sp.ambientSubring ∧ E j ≠ 0 ∧ (E j)⁻¹ ∈ adicCompletion w Sp.ambientSubring ∧
    psc j * U0 ^ j = E j * (∏ k, xn k ^ N j k) * ζ ^ B j) →
  0 < w μ → (∀ j, j ≤ J → w (psc j * U0 ^ j) ≤ w μ) →
  (∀ j, j ≤ J → w (psc j * U0 ^ j) = w μ → ∀ t, (P t j ↔ B j = t)) →
  ∃ Ψζ : ℕ → Ω, (∀ t, Ψζ t ∈ adicCompletion w S1.ambientSubring) ∧ (∀ K, ∃ t₀, ∀ t, t₀ ≤ t → StepCompletionInclusions.IsAdicLimitInPow w S1.ambientSubring K (Ψζ t)) ∧
    ValuationHasSum w (fun t => Ψζ t * ζ ^ t) ψ ∧
    ∀ t, w (Ψζ t * ζ ^ t - ∑ j ∈ (Finset.range (J + 1)).filter (fun j => P t j), psc j * U0 ^ j) < w μ

theorem exists_zetaExpansion_of_monomialSeries : ExistsZetaExpansionOfMonomialSeries.{u} p := by
  intro Ω _ _ _ w hc κ l hFF hκ hvff hth Sp κS κ1 l1 S1 ζ U0 ψ μ xn psc E J N B P _ hζ hxind hxlt hbd hU0 hκS1 hκS2
    htrivS hκ1 hl1 hS1 hpsc hψ htail hE hμ hdom hP
  classical
  obtain ⟨_, _, _, hle, hmax, hspan, _⟩ := Sp.regm
  obtain ⟨_, _, _, hle1, _, _, _⟩ := S1.regm
  have memSp : ∀ y : Sp.S, ((y : l) : Ω) ∈ Sp.ambientSubring := fun y => ⟨_, y.2, rfl⟩
  have hwSp : ∀ x : Sp.ambientSubring, w (x : Ω) ≤ 1 := by
    intro x
    obtain ⟨y, hy, hyx⟩ := x.2
    rw [← hyx]; exact hle ⟨y, hy⟩
  have hwS1 : ∀ x : S1.ambientSubring, w (x : Ω) ≤ 1 := by
    intro x
    obtain ⟨y, hy, hyx⟩ := x.2
    rw [← hyx]; exact hle1 ⟨y, hy⟩
  have hy_lt : ∀ i, w (((Sp.y i : Sp.S) : l) : Ω) < 1 := by
    intro i
    have : Fin.append Sp.x Sp.y (Fin.natAdd _ i) ∈ maximalIdeal Sp.S := by
      rw [← hspan]; exact Ideal.subset_span ⟨_, rfl⟩
    rw [Fin.append_right] at this
    exact (hmax _).1 this
  have hz_mem : ∀ k, Fin.append (Sp.boundary p w) (fun i => ((Sp.y i : Sp.S) : Ω)) k ∈ Sp.ambientSubring := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]; exact memSp _
    · rw [Fin.append_right]; exact memSp _
  have hz_lt : ∀ k, w (Fin.append (Sp.boundary p w) (fun i => ((Sp.y i : Sp.S) : Ω)) k) < 1 := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]; exact valuation_boundary_lt_one Sp i
    · rw [Fin.append_right]; exact hy_lt i
  have adj_mem : ∀ g ∈ Algebra.adjoin κS (Set.range xn ∪ Set.range (fun i => ((Sp.y i : Sp.S) : Ω))),
      g ∈ S1.ambientSubring := fun g hg => (hS1 g).2 ⟨g, hg, 1, Subalgebra.one_mem _, map_one w, (div_one g).symm⟩
  have hZ1mem : ∀ k, Fin.append xn (fun i => ((Sp.y i : Sp.S) : Ω)) k ∈ S1.ambientSubring := by
    intro k
    refine adj_mem _ (Algebra.subset_adjoin ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · left; exact ⟨i, by rw [Fin.append_left]⟩
    · right; exact ⟨i, by rw [Fin.append_right]⟩
  have hZ1_lt : ∀ k, w (Fin.append xn (fun i => ((Sp.y i : Sp.S) : Ω)) k) < 1 := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]; exact hxlt i
    · rw [Fin.append_right]; exact hy_lt i
  obtain ⟨Z1, hZ1v⟩ : ∃ Z1 : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + Sp.c) → S1.ambientSubring,
      ∀ k, (Z1 k : Ω) = Fin.append xn (fun i => ((Sp.y i : Sp.S) : Ω)) k :=
    ⟨fun k => ⟨_, hZ1mem k⟩, fun _ => rfl⟩
  have hZ1x : ∀ j, (Z1 (Fin.castAdd Sp.c j) : Ω) = xn j := fun j => by
    rw [hZ1v, Fin.append_left]
  let δ : ℝ≥0 := (Finset.univ.sup fun k => w (Fin.append (Sp.boundary p w) (fun i => ((Sp.y i : Sp.S) : Ω)) k)) ⊔
    (Finset.univ.sup fun k => w (Fin.append xn (fun i => ((Sp.y i : Sp.S) : Ω)) k))
  have hδ : δ < 1 := sup_lt_iff.2 ⟨(Finset.sup_lt_iff (by simp)).2 fun k _ => hz_lt k,
    (Finset.sup_lt_iff (by simp)).2 fun k _ => hZ1_lt k⟩
  have hzδ : ∀ k, w (Fin.append (Sp.boundary p w) (fun i => ((Sp.y i : Sp.S) : Ω)) k) ≤ δ := fun k =>
    le_sup_of_le_left (Finset.le_sup (f := fun k => w (Fin.append (Sp.boundary p w)
      (fun i => ((Sp.y i : Sp.S) : Ω)) k)) (Finset.mem_univ k))
  have hZδ : ∀ k, w (Z1 k : Ω) ≤ δ := fun k => hZ1v k ▸
    le_sup_of_le_right (Finset.le_sup (f := fun k => w (Fin.append xn
      (fun i => ((Sp.y i : Sp.S) : Ω)) k)) (Finset.mem_univ k))
  have prodI : ∀ A : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℕ, (∃ j, 1 ≤ A j) →
      (∏ j, Z1 (Fin.castAdd Sp.c j) ^ A j) ∈ Ideal.span (Set.range Z1) := by
    intro A ⟨j, hj⟩
    classical
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _
      (Ideal.subset_span (Set.mem_range_self (Fin.castAdd Sp.c j))) _ (by omega))
  have prodC : ∀ A : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℕ,
      ((∏ j, Z1 (Fin.castAdd Sp.c j) ^ A j : S1.ambientSubring) : Ω) = ∏ j, xn j ^ A j := by
    intro A
    push_cast
    exact Finset.prod_congr rfl fun j _ => by rw [hZ1x]
  let Rs := AdicCompletionMembership.completionSubring w Sp.ambientSubring hwSp
  have hRs : ∀ x : Rs, w (x : Ω) ≤ 1 := fun x => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w Sp.ambientSubring hwSp x.2
  obtain ⟨zs, hzsv⟩ : ∃ zs : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + Sp.c) → Rs,
      ∀ k, (zs k : Ω) = Fin.append (Sp.boundary p w) (fun i => ((Sp.y i : Sp.S) : Ω)) k :=
    ⟨fun k => ⟨_, AdicCompletionMembership.mem_adicCompletion_of_mem w Sp.ambientSubring (hz_mem k)⟩, fun _ => rfl⟩
  have hzsδ : ∀ k, w (zs k : Ω) ≤ δ := fun k => by rw [hzsv]; exact hzδ k
  choose Ab Bb hAB using hbd
  obtain ⟨exponents, B0, hA0, hU0e⟩ := hU0
  have hBb : ∀ i, Bb i ≤ Finset.univ.sup Bb + B0 + 1 := fun i => by
    have := Finset.le_sup (f := Bb) (Finset.mem_univ i); omega
  have hsplit : ∀ k, ∃ s : S1.ambientSubring, s ∈ Ideal.span (Set.range Z1) ∧ ∃ B, B ≤ Finset.univ.sup Bb + B0 + 1 ∧
      (zs k : Ω) = (s : Ω) * ζ ^ B := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · have hA : ∃ j, 1 ≤ Ab i j := by
        by_contra hne
        push Not at hne
        have h0 : Sp.boundary p w i = ζ ^ Bb i := by
          rw [hAB i]
          have : ∀ j, xn j ^ Ab i j = 1 := fun j => by
            rw [show Ab i j = 0 by have := hne j; omega, pow_zero]
          simp [this]
        have := valuation_boundary_lt_one Sp i
        rw [h0, map_pow, hζ, one_pow] at this
        exact lt_irrefl _ this
      refine ⟨_, prodI _ hA, Bb i, hBb i, ?_⟩
      rw [hzsv, Fin.append_left, hAB i, prodC]
    · refine ⟨Z1 (Fin.natAdd _ i), Ideal.subset_span (Set.mem_range_self _), 0, Nat.zero_le _, ?_⟩
      rw [hzsv, hZ1v, Fin.append_right, Fin.append_right, pow_zero, mul_one]
  have hstep : ∀ f : Rs, ∃ a : Rs, (a : Ω) ∈ S1.ambientSubring ∧ f - a ∈ Ideal.span (Set.range zs) := by
    intro f
    obtain ⟨g, hgκ, hlt⟩ := hκS2 f f.2
    have hgS1 : g ∈ S1.ambientSubring := adj_mem g (Subalgebra.algebraMap_mem _ (⟨g, hgκ⟩ : κS))
    let a : Rs := ⟨g, hκS1 g hgκ⟩
    obtain ⟨s, hs, heq⟩ := ChartRefinement.MonomialTaylorExpansion.exists_eq_sum_mul_of_mem_adicCompletion_of_lt_one hc hFF hvff hth Sp ((f : Ω) - g) (f - a).2 hlt
    refine ⟨a, hgS1, ?_⟩
    have e : f - a = ∑ k, (⟨s k, hs k⟩ : Rs) * zs k := by
      apply Subtype.ext
      show (f : Ω) - g = ((∑ k, (⟨s k, hs k⟩ : Rs) * zs k : Rs) : Ω)
      rw [heq]
      push_cast
      exact Finset.sum_congr rfl fun k _ => by rw [hzsv, mul_comm]
    rw [e]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self k))
  have hr : 0 < Desingularization.rationalRank (Desingularization.restrict w l) := MonomialFractions.rationalRank_pos_of_isRankOneFunctionFieldValuation κ l hvff
  have hs0 := prodI exponents ⟨⟨0, hr⟩, hA0 _⟩
  have hg : ∀ j, ∃ g : ℕ → Rs, J < j → psc j = ∑ i ∈ Finset.range (J + 1), (g i : Ω) * psc i := fun j => by
    by_cases hj : J < j
    · obtain ⟨g, hg, he⟩ := htail j hj
      refine ⟨fun i => if h : i < J + 1 then ⟨g ⟨i, h⟩, hg _⟩ else 0, fun _ => ?_⟩
      rw [he, ← Fin.sum_univ_eq_sum_range
        (fun i => (((if h : i < J + 1 then ⟨g ⟨i, h⟩, hg _⟩ else 0 : Rs)) : Ω) * psc i)]
      exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]
    · exact ⟨0, fun h => absurd h hj⟩
  choose g hg using hg
  have hEm : ∀ i, ∃ (e : Rs) (m : S1.ambientSubring), w (e : Ω) = 1 ∧
      (i ≤ J → psc i * U0 ^ i = e * m * ζ ^ B i) := fun i => by
    by_cases hi : i ≤ J ∧ psc i ≠ 0
    · obtain ⟨h1, h2, h3, h4⟩ := hE i hi.1 hi.2
      refine ⟨⟨E i, h1⟩, ∏ j, Z1 (Fin.castAdd Sp.c j) ^ N i j, ?_, fun _ => by rw [prodC]; exact h4⟩
      have h5 := hRs ⟨_, h3⟩
      have hpos : 0 < w (E i) := (Valuation.pos_iff w).2 h2
      exact le_antisymm (hRs ⟨_, h1⟩) (by rwa [map_inv₀, inv_le_one₀ hpos] at h5)
    · refine ⟨1, 0, by simp, fun h => ?_⟩
      have : psc i = 0 := by by_contra h0; exact hi ⟨h, h0⟩
      simp [this]
  choose Ee mm hE1 hterm using hEm
  obtain ⟨Φ, h0, hK, hs, hb⟩ := exists_zetaExpansion_approx_of_valuationHasSum w hc hwS1 hδ hZδ hζ (b := Finset.univ.sup Bb + B0 + 1)
    (by omega) hRs zs hzsδ hsplit hstep _ hs0 (B0 := B0) (by omega) (by rw [prodC]; exact hU0e)
    psc J g hg Ee mm B hE1 hterm hψ P hμ hdom hP
  refine ⟨Φ, fun t => mem_adicCompletion_of_mem_adicCompletionOrderGe_zero w hδ hZδ (h0 t), fun K => ?_, hs, hb⟩
  obtain ⟨t₀, ht₀⟩ := hK K
  have hle' : Ideal.span (Set.range Z1) ≤ StepCompletionInclusions.smallValueIdeal w S1.ambientSubring := Ideal.span_le.2 (by
    rintro _ ⟨k, rfl⟩; exact Ideal.subset_span ((hZδ k).trans_lt hδ))
  refine ⟨t₀, fun t ht => ?_⟩
  obtain ⟨r, h1, h2, h3⟩ := ht₀ t ht
  exact ⟨r, fun n => Ideal.pow_right_mono hle' _ (h1 n), fun n => Ideal.pow_right_mono hle' _ (h2 n), h3⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
