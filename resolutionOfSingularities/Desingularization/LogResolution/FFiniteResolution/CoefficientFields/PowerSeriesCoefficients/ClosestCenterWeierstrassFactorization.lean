import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HassePartialSums
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TwistedCaseDominantCoefficient
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.WeierstrassPreparationDivision
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.DominantCoefficientInCompletion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExpansionInPowers
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RefinedChartWithMonomials
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricCaseConclusion
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosestCenterSplitting

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem U_sub_ne_zero_of_mem_baseField (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) {c : Ω} (hc : c ∈ σ.l) : σ.U - c ≠ 0 := by
  intro h
  have e : σ.U = algebraMap σ.l Ω ⟨c, hc⟩ := by rw [sub_eq_zero] at h; rw [h]; rfl
  exact σ.Utr (e ▸ isAlgebraic_algebraMap _)

theorem infDist_le_valuation_U_sub (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) {c : Ω} (hc : c ∈ σ.l) :
    infDist w σ.U (σ.l : Set Ω) ≤ w (σ.U - c) :=
  ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : (σ.l : Set Ω))

theorem exists_mem_baseField_valuation_lt_of_infDist_lt (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) {x : ℝ≥0} (hx : infDist w σ.U (σ.l : Set Ω) < x) :
    ∃ c ∈ σ.l, w (σ.U - c) < x := by
  have : Nonempty (σ.l : Set Ω) := ⟨⟨0, σ.l.zero_mem⟩⟩
  obtain ⟨⟨c, hc⟩, h⟩ := exists_lt_of_ciInf_lt hx
  exact ⟨c, hc, h⟩

theorem exists_mem_baseField_le_dist_zero_of_potential_eq_zero (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (hpot : σ.potential = 0) {z : Ω} (hz : IsZeroOfOrderAtLeast w σ.Ψ z 1)
    (hz1 : w z < 1) : ∃ c ∈ σ.l, w (σ.U - c) ≤ w (σ.U - z) := by
  classical
  by_contra h
  push Not at h
  have hreg : InPotentialRegion w (σ.l : Set Ω) σ.U z := ⟨hz1, fun c hc => h c hc⟩
  have h1 : ((∑ y ∈ ({z} : Finset Ω), (fun _ => 1) y : ℕ) : ℕ∞) ≤ σ.potential := by
    show _ ≤ potential w (σ.l : Set Ω) σ.U σ.Ψ
    unfold potential
    refine le_iSup_of_le ({z} : Finset Ω) (le_iSup_of_le (fun _ => 1) (le_iSup_of_le ?_ le_rfl))
    intro y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    exact ⟨hreg, hz⟩
  rw [hpot] at h1
  simp at h1

theorem finite_setOf_isZeroOfOrderAtLeast_valuation_eq (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (hψ : ψ ≠ 0) :
    {z : Ω | IsZeroOfOrderAtLeast w σ.Ψ z 1 ∧ w z = w σ.U}.Finite := by
  classical
  have hU0 : σ.U ≠ 0 := fun h0 => σ.Utr (h0 ▸ isAlgebraic_zero)
  have hr : 0 < w σ.U := (Valuation.pos_iff w).2 hU0
  have hne : ∃ j, σ.Ψ j ≠ 0 := by
    by_contra h
    push Not at h
    have hwψ : 0 < w ψ := (Valuation.pos_iff w).2 hψ
    obtain ⟨N, hN⟩ := σ.hψ (w ψ) hwψ
    have := hN N le_rfl
    simp [h] at this
  have ht : ∀ ε : ℝ≥0, 0 < ε → ∃ J, ∀ j, J ≤ j → w (σ.Ψ j) * w σ.U ^ j < ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := σ.hψ ε hε
    refine ⟨J, fun j hj => ?_⟩
    have e : σ.Ψ j * σ.U ^ j = (ψ - ∑ i ∈ Finset.range j, σ.Ψ i * σ.U ^ i) -
        (ψ - ∑ i ∈ Finset.range (j + 1), σ.Ψ i * σ.U ^ i) := by
      rw [Finset.sum_range_succ]; ring
    have h1 := hJ j hj
    have h2 := hJ (j + 1) (by omega)
    have : w (σ.Ψ j * σ.U ^ j) < ε := by
      rw [e, sub_eq_add_neg]
      exact w.map_add_lt h1 (by rwa [Valuation.map_neg])
    rwa [map_mul, map_pow] at this
  obtain ⟨N, hN⟩ := StrassmannPreparation.exists_isStrassmannIndex σ.Ψ hr hne ht
  by_contra hinf
  obtain ⟨Z, hZsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
  have := StrassmannPreparation.sum_zeroOrder_le_of_isStrassmannIndex hr N σ.Ψ hN Z (fun _ => 1) (fun z hz => by
    have hzs := hZsub hz
    have hz0 : z ≠ 0 := by
      intro h; rw [h] at hzs; have h2 := hzs.2; rw [map_zero] at h2; exact hU0 ((Valuation.zero_iff w).1 h2.symm)
    exact ⟨hzs.2, (StrassmannPreparation.isZeroOfOrderAtLeast_iff hz0 1).1 hzs.1⟩)
  simp [hcard] at this

theorem exists_center_closest_of_not_isRamifiedCase (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (hψ : ψ ≠ 0) (hpot : σ.potential = 0) (hn : ¬ IsRamifiedCase p w σ) :
    ∃ c b : Ω, c ∈ σ.l ∧ b ∈ σ.l ∧ b ≠ 0 ∧ w b = w (σ.U - c) ∧ (c = 0 ∨ w (σ.U - c) < w σ.U) ∧
      ∀ z, IsZeroOfOrderAtLeast w σ.Ψ z 1 → w z < 1 → w (σ.U - c) ≤ w (σ.U - z) := by
  classical
  set ρ := infDist w σ.U (σ.l : Set Ω) with hρ
  by_cases hatt : ∃ c ∈ σ.l, w (σ.U - c) = ρ
  · obtain ⟨c, hc, hce⟩ := hatt
    have hg : ∃ g ∈ σ.l, w (σ.U - c) = w g := by
      by_contra h
      push Not at h
      exact hn ⟨c, hc, hce, h⟩
    obtain ⟨g, hg, hgw⟩ := hg
    have hg0 : g ≠ 0 := by
      intro h0; rw [h0, map_zero] at hgw; exact U_sub_ne_zero_of_mem_baseField σ hc ((Valuation.zero_iff w).1 hgw)
    have hgood : ∀ z, IsZeroOfOrderAtLeast w σ.Ψ z 1 → w z < 1 → ρ ≤ w (σ.U - z) := by
      intro z hz hz1
      obtain ⟨c'', hc'', hle⟩ := exists_mem_baseField_le_dist_zero_of_potential_eq_zero σ hpot hz hz1
      exact (infDist_le_valuation_U_sub σ hc'').trans hle
    by_cases hlt : w (σ.U - c) < w σ.U
    · exact ⟨c, g, hc, hg, hg0, hgw.symm, Or.inr hlt, fun z hz hz1 => hce ▸ hgood z hz hz1⟩
    · have h0 : w (σ.U - 0) = ρ := by
        rw [sub_zero]
        apply le_antisymm _ (by simpa using infDist_le_valuation_U_sub σ σ.l.zero_mem)
        rw [← hce]; exact not_lt.1 hlt
      refine ⟨0, g, σ.l.zero_mem, hg, hg0, ?_, Or.inl rfl, fun z hz hz1 => h0 ▸ hgood z hz hz1⟩
      rw [← hgw, hce, h0]
  · push Not at hatt
    have hgt : ∀ c ∈ σ.l, ρ < w (σ.U - c) := fun c hc => lt_of_le_of_ne (infDist_le_valuation_U_sub σ hc) (hatt c hc).symm
    have hfin := finite_setOf_isZeroOfOrderAtLeast_valuation_eq σ hψ
    set F := hfin.toFinset.filter (fun z => w (σ.U - z) < w σ.U) with hF
    have hFρ : ∀ z ∈ F, ρ < w (σ.U - z) := by
      intro z hz
      rw [hF, Finset.mem_filter, Set.Finite.mem_toFinset] at hz
      have hz1 : w z < 1 := hz.1.2 ▸ σ.hU
      obtain ⟨c'', hc'', hle⟩ := exists_mem_baseField_le_dist_zero_of_potential_eq_zero σ hpot hz.1.1 hz1
      exact (hgt c'' hc'').trans_le hle
    have key : ∀ G : Finset Ω, (∀ z ∈ G, ρ < w (σ.U - z)) →
        ∃ c ∈ σ.l, w (σ.U - c) < w σ.U ∧ ∀ z ∈ G, w (σ.U - c) < w (σ.U - z) := by
      intro G
      induction G using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨c, hc, h⟩ := exists_mem_baseField_valuation_lt_of_infDist_lt σ (x := w σ.U) (by simpa using hgt 0 σ.l.zero_mem)
        exact ⟨c, hc, h, fun z hz => absurd hz (Finset.notMem_empty z)⟩
      | insert a G ha ih =>
        intro hG
        obtain ⟨c₁, hc₁, h₁U, h₁⟩ := ih (fun z hz => hG z (Finset.mem_insert_of_mem hz))
        have hm : ρ < min (w (σ.U - c₁)) (w (σ.U - a)) :=
          lt_min (hgt c₁ hc₁) (hG a (Finset.mem_insert_self a G))
        obtain ⟨c, hc, h⟩ := exists_mem_baseField_valuation_lt_of_infDist_lt σ hm
        refine ⟨c, hc, (h.trans_le (min_le_left _ _)).trans h₁U, fun z hz => ?_⟩
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact h.trans_le (min_le_right _ _)
        · exact (h.trans_le (min_le_left _ _)).trans (h₁ z hz)
    obtain ⟨c, hc, hcU, hcF⟩ := key F hFρ
    obtain ⟨c', hc', hc'lt⟩ := exists_mem_baseField_valuation_lt_of_infDist_lt σ (hgt c hc)
    have hbw : w (c' - c) = w (σ.U - c) := by
      have e : c' - c = (σ.U - c) + -(σ.U - c') := by ring
      rw [e, Valuation.map_add_eq_of_lt_left w (by rwa [Valuation.map_neg])]
    have hb0 : c' - c ≠ 0 := by
      intro h0; rw [h0, map_zero] at hbw; exact U_sub_ne_zero_of_mem_baseField σ hc ((Valuation.zero_iff w).1 hbw.symm)
    refine ⟨c, c' - c, hc, σ.l.sub_mem hc' hc, hb0, hbw, Or.inr hcU, fun z hz hz1 => ?_⟩
    by_cases hzU : w (σ.U - z) < w σ.U
    · have hwz : w z = w σ.U := by
        have e : z = σ.U + -(σ.U - z) := by ring
        rw [e, Valuation.map_add_eq_of_lt_left w (by rwa [Valuation.map_neg])]
      have hzF : z ∈ F := by
        rw [hF, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨⟨hz, hwz⟩, hzU⟩
      exact (hcF z hzF).le
    · exact hcU.le.trans (not_lt.1 hzU)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosestCenterSplitting

open scoped NNReal
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosestCenterSplitting

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_root_le_one_of_monic (Pi : Polynomial Ω) (hm : Pi.Monic) (hc : ∀ i, w (Pi.coeff i) ≤ 1) {r : Ω}
    (hr : Pi.IsRoot r) : w r ≤ 1 := by
  by_contra h
  push Not at h
  set n := Pi.natDegree with hn
  have hev : Pi.eval r = ∑ i ∈ Finset.range (n + 1), Pi.coeff i * r ^ i := eval_eq_sum_range r
  rw [Finset.sum_range_succ] at hev
  have hlead : Pi.coeff n = 1 := hm
  rw [hlead, one_mul] at hev
  have h0 : Pi.eval r = 0 := hr
  have hsmall : w (∑ i ∈ Finset.range n, Pi.coeff i * r ^ i) < w (r ^ n) := by
    have hpos : w (r ^ n) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h))
    refine Valuation.map_sum_lt w hpos fun i hi => ?_
    rw [map_mul, map_pow, map_pow]
    have hi' : i < n := Finset.mem_range.1 hi
    calc w (Pi.coeff i) * w r ^ i ≤ 1 * w r ^ i := by gcongr; exact hc i
      _ = w r ^ i := one_mul _
      _ < w r ^ n := pow_lt_pow_right₀ h hi'
  have e : r ^ n = -(∑ i ∈ Finset.range n, Pi.coeff i * r ^ i) := by
    rw [h0] at hev; linear_combination -hev
  rw [e, Valuation.map_neg] at hsmall
  exact lt_irrefl _ hsmall

theorem valuation_eval_eq_one_of_far_from_roots [IsAlgClosed Ω] (Pi : Polynomial Ω) (hm : Pi.Monic) (hc : ∀ i, w (Pi.coeff i) ≤ 1)
    (T : Ω) (hT : w T ≤ 1) (hroot : ∀ r, w r ≤ 1 → Pi.IsRoot r → 1 ≤ w (T - r)) : w (Pi.eval T) = 1 := by
  have hsplit : (Pi.roots.map fun a => X - C a).prod = Pi :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree
  rw [← hsplit, eval_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine Multiset.prod_eq_one fun x hx => ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
  have hrr : Pi.IsRoot r := (mem_roots hm.ne_zero).1 hr
  have hr1 : w r ≤ 1 := valuation_root_le_one_of_monic Pi hm hc hrr
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
  exact le_antisymm ((w.map_sub _ _).trans (max_le hT hr1)) (hroot r hr1 hrr)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosestCenterSplitting

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosestCenterSplitting

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem exists_weierstrass_factorization_affine_subst [IsAlgClosed Ω] (hc : ThickLocalUniformization.IsCompleteValuation w) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
    (S : CoordinateChart p w σ.κ σ.l) (hRef : RefinesMonomially p w σ.ch S) {c b : Ω} (hcS : c ∈ S.ambientSubring) (hbS : b ∈ S.ambientSubring)
    (hc1 : w c < 1) (hb1 : w b < 1) (φ : ℕ → Ω)
    (hφ : ∀ k, ValuationHasSum w (fun i => σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k) (φ k))
    (m : ℕ) (hm0 : φ m ≠ 0) (hdiv : ∀ k, ∃ g ∈ adicCompletion w S.ambientSubring, φ k = g * φ m) :
    ∃ (uu : ℕ → Ω) (Pi : Polynomial Ω), (∀ i, uu i ∈ adicCompletion w S.ambientSubring) ∧ w (uu 0) = 1 ∧
      (∀ i, 1 ≤ i → w (uu i) < 1) ∧ Pi.Monic ∧ (∀ i, w (Pi.coeff i) ≤ 1) ∧
      ∀ z : Ω, w z ≤ 1 → ∃ sU : Ω, ValuationHasSum w (fun i => uu i * z ^ i) sU ∧
        ValuationHasSum w (fun k => φ k / φ m * z ^ k) (sU * Pi.eval z) ∧
        ValuationHasSum w (fun j => σ.Ψ j * (c + b * z) ^ j) (φ m * (sU * Pi.eval z)) := by
  obtain ⟨hL, hN, hprop, hinj0⟩ := chartRingLocalNoetherianAdicFiner p Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick S
    (chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff S)
  have hw : ∀ x : S.ambientSubring, w (x : Ω) ≤ 1 := fun x => (hprop x).1
  have hinj : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : S.ambientSubring, w (f : Ω) < ε →
      f ∈ (Ideal.span {x : S.ambientSubring | w (x : Ω) < 1}) ^ k := by
    intro k
    obtain ⟨ε, hε, h⟩ := hinj0 k
    refine ⟨ε, hε, fun f hf => Ideal.pow_right_mono ?_ k (h f hf)⟩
    intro x hx
    exact Ideal.subset_span ((hprop x).2.1 hx)
  let A := AdicCompletionMembership.completionSubring w S.ambientSubring hw
  have hAle : ∀ y ∈ A, w y ≤ 1 := fun y hy => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S.ambientSubring hw hy
  have hunitR : ∀ x : S.ambientSubring, w (x : Ω) = 1 → (x : Ω)⁻¹ ∈ S.ambientSubring := by
    intro x hx
    have hnm : x ∉ IsLocalRing.maximalIdeal S.ambientSubring := fun h => by
      have := (hprop x).2.1 h; rw [hx] at this; exact lt_irrefl _ this
    have hu : IsUnit x := by
      by_contra h; exact hnm ((IsLocalRing.mem_maximalIdeal x).2 (mem_nonunits_iff.2 h))
    obtain ⟨u, rfl⟩ := hu
    have e : ((u : S.ambientSubring) : Ω)⁻¹ = (((u⁻¹ : (S.ambientSubring)ˣ) : S.ambientSubring) : Ω) := by
      symm; apply eq_inv_of_mul_eq_one_left
      rw [← Subring.coe_mul, Units.inv_mul]; rfl
    rw [e]; exact (((u⁻¹ : (S.ambientSubring)ˣ) : S.ambientSubring)).2
  have hAinv : ∀ y ∈ A, w y = 1 → y⁻¹ ∈ A := fun y hy h1 => ClosedBallIdeal.inv_mem_adicCompletion w hunitR hy h1
  have hAcl : ∀ (f : ℕ → Ω) (x : Ω), (∀ n, f n ∈ A) →
      (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (x - f n) < ε) → x ∈ A :=
    fun f x hf hx => AdicExpansion.mem_adicCompletion_of_tendsto w S.ambientSubring hinj hf hx
  have hle : σ.ch.ambientSubring ≤ S.ambientSubring := fun x hx => Subalgebra.map_mono hRef.1.1 hx
  have hΨA : ∀ i, σ.Ψ i ∈ A := fun i => ClosedBallIdeal.adicCompletion_mono w hle (σ.hΨ i)
  have hΨ1 : ∀ i, w (σ.Ψ i) ≤ 1 := fun i => hAle _ (hΨA i)
  have hcA : c ∈ A := AdicCompletionMembership.mem_adicCompletion_of_mem w S.ambientSubring hcS
  have hbA : b ∈ A := AdicCompletionMembership.mem_adicCompletion_of_mem w S.ambientSubring hbS
  have hρ : max (w c) (w b) < 1 := max_lt hc1 hb1
  have hφb : ∀ k, w (φ k) ≤ w b ^ k := fun k => AdicExpansion.valuation_le_of_valuationHasSum w (hφ k) fun i => by
    have h1 := hΨ1 i
    have h2 := AdicExpansion.valuation_natCast_le_one w (i.choose k)
    have h3 : w c ^ (i - k) ≤ 1 := pow_le_one₀ zero_le hc1.le
    rw [map_mul, map_mul, map_mul, map_pow, map_pow]
    calc w (σ.Ψ i) * w ((i.choose k : ℕ) : Ω) * w c ^ (i - k) * w b ^ k ≤ 1 * 1 * 1 * w b ^ k := by gcongr
      _ = w b ^ k := by ring
  have hφA : φ m ∈ A := AdicExpansion.mem_adicCompletion_of_valuationHasSum w S.ambientSubring hw hinj (fun i =>
    A.mul_mem (A.mul_mem (A.mul_mem (hΨA i) (natCast_mem A _)) (A.pow_mem hcA _)) (A.pow_mem hbA _)) (hφ m)
  let g : ℕ → Ω := fun k => φ k / φ m
  have hgA : ∀ k, g k ∈ A := fun k => by
    obtain ⟨g', hg', he⟩ := hdiv k
    show φ k / φ m ∈ adicCompletion w S.ambientSubring
    rw [he, mul_div_assoc, div_self hm0, mul_one]; exact hg'
  have hgT : Filter.Tendsto (fun k => w (g k)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k => w b ^ k / w (φ m)) Filter.atTop (nhds 0) := by
      have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hb1).div_const (w (φ m))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => zero_le) (fun k => ?_)
    show w (φ k / φ m) ≤ _
    rw [map_div₀]
    exact div_le_div_of_nonneg_right (hφb k) zero_le
  have hg1 : ∃ k, w (g k) = 1 := ⟨m, by simp [g, div_self hm0]⟩
  obtain ⟨uu, PiA, huA, hu0, hu1, huT, hPim, hid⟩ := tate_weierstrass_preparation Ω w hc A hAle hAinv hAcl g hgA hgT hg1
  refine ⟨uu, PiA.map A.subtype, huA, hu0, hu1, hPim.map _, fun i => ?_, fun z hz1 => ?_⟩
  · rw [coeff_map]; exact hAle _ (PiA.coeff i).2
  · obtain ⟨sU, hsU, hgz⟩ := hid z hz1
    refine ⟨sU, hsU, hgz, ?_⟩
    have hC : ∀ k, ValuationHasSum w (fun i => σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k * z ^ k)
        (φ k * z ^ k) := fun k => by
      have h := AdicExpansion.valuationHasSum_mul_left w (z ^ k) (hφ k)
      rw [mul_comm (z ^ k) (φ k)] at h
      exact AdicExpansion.valuationHasSum_congr w (fun i => by ring) h
    have hS : ValuationHasSum w (fun k => φ k * z ^ k) (φ m * (sU * (PiA.map A.subtype).eval z)) := by
      have h := AdicExpansion.valuationHasSum_mul_left w (φ m) hgz
      exact AdicExpansion.valuationHasSum_congr w (fun k => by simp only [g]; field_simp) h
    have hrow := AdicExpansion.valuationHasSum_triangular_rows w hρ
      (fun i k => σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k * z ^ k)
      (fun i k hik => by simp [Nat.choose_eq_zero_of_lt hik])
      (fun i k => by
        by_cases hik : k ≤ i
        · have h1 := hΨ1 i
          have h2 := AdicExpansion.valuation_natCast_le_one w (i.choose k)
          have h3 : w z ^ k ≤ 1 := pow_le_one₀ zero_le hz1
          have h4 : w c ^ (i - k) ≤ max (w c) (w b) ^ (i - k) := pow_le_pow_left₀ zero_le (le_max_left _ _) _
          have h5 : w b ^ k ≤ max (w c) (w b) ^ k := pow_le_pow_left₀ zero_le (le_max_right _ _) _
          simp only [map_mul, map_pow]
          calc w (σ.Ψ i) * w ((i.choose k : ℕ) : Ω) * w c ^ (i - k) * w b ^ k * w z ^ k
              ≤ 1 * 1 * max (w c) (w b) ^ (i - k) * max (w c) (w b) ^ k * 1 := by gcongr
            _ = max (w c) (w b) ^ i := by rw [mul_one, one_mul, one_mul, ← pow_add, Nat.sub_add_cancel hik]
        · simp [Nat.choose_eq_zero_of_lt (not_le.1 hik)])
      _ hC hS
    refine AdicExpansion.valuationHasSum_congr w (fun i => ?_) hrow
    show ∑ k ∈ Finset.range (i + 1), σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k * z ^ k =
      σ.Ψ i * (c + b * z) ^ i
    rw [show c + b * z = b * z + c by ring, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosestCenterSplitting

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosestCenterSplitting

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {r₀ d₀ : ℕ} {ψ : Ω}

theorem polyChartInputUnitSeries_of_closest_center [IsAlgClosed Ω] (hc : ThickLocalUniformization.IsCompleteValuation w) {n : ℕ} (hE : ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n)
    (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (hψ : ψ ≠ 0) (c b : Ω) (hcL : c ∈ σ.l) (hbL : b ∈ σ.l) (hb0 : b ≠ 0)
    (hwb : w b = w (σ.U - c)) (hcU : c = 0 ∨ w (σ.U - c) < w σ.U)
    (hgood : ∀ z, IsZeroOfOrderAtLeast w σ.Ψ z 1 → w z < 1 → w (σ.U - c) ≤ w (σ.U - z)) : PolyChartInputUnitSeries σ := by
  classical
  have hMonomialChartUniformization : Desingularization.MonomialChartUniformization σ.κ (Desingularization.restrict w σ.l) := by
    have htr : Algebra.trdeg σ.κ σ.l = (n : Cardinal) := by
      have := σ.trdeg; push_cast at this; exact Cardinal.add_one_inj.mp this
    exact hE σ.κ σ.ffin σ.l (Desingularization.restrict w σ.l) σ.vff σ.thick htr
  have hUc1 : w (σ.U - c) < 1 := by
    rcases hcU with h | h
    · rw [h, sub_zero]; exact σ.hU
    · exact h.trans σ.hU
  have hc1 : w c < 1 := by
    have e : c = σ.U - (σ.U - c) := by ring
    rw [e]; exact (w.map_sub _ _).trans_lt (max_lt σ.hU hUc1)
  have hb1 : w b < 1 := hwb ▸ hUc1
  have hwb0 : 0 < w b := (Valuation.pos_iff w).2 hb0
  set T := (σ.U - c) / b with hTdef
  have hT1 : w T = 1 := by rw [hTdef, map_div₀, ← hwb, div_self (ne_of_gt hwb0)]
  have hbT : c + b * T = σ.U := by rw [hTdef]; field_simp; ring
  have hbcL : b / c ∈ σ.l := div_mem hbL hcL
  have hbc1 : w (b / c) ≤ 1 := by
    by_cases h0 : c = 0
    · simp [h0]
    · have hlt : w (σ.U - c) < w σ.U := hcU.resolve_left h0
      have hwc : w c = w σ.U := by
        have e : c = σ.U - (σ.U - c) := by ring
        rw [e, ← Valuation.map_neg, neg_sub]; exact Valuation.map_sub_eq_of_lt_right w hlt
      rw [map_div₀, hwb, hwc]
      exact div_le_one_of_le₀ hlt.le zero_le
  have hG : ∀ g ∈ ({c, b, b / c} : Finset Ω), g ∈ σ.l ∧ w g ≤ 1 := by
    intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨hcL, hc1.le⟩
    · exact ⟨hbL, hb1.le⟩
    · exact ⟨hbcL, hbc1⟩
  obtain ⟨S1, hRef1, hG1, -⟩ := existsRefinedChartWithMonomials p Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick hMonomialChartUniformization σ.ch
    {c, b, b / c} ∅ hG (by simp)
  have hc1S : c ∈ S1.ambientSubring := hG1 c (by simp)
  have hb1S : b ∈ S1.ambientSubring := hG1 b (by simp)
  obtain ⟨φ, hφ, hφhat, hφnz⟩ := ShiftedCoeffs.exists_shiftedCoeffs_hasSum_mem_adicCompletion_ne_zero w hc σ hψ S1 hRef1 hc1S hb1S hb0 hc1 hb1 hT1.le
  obtain ⟨S2, hRef2, hsub12, m, hm0, -, hdiv⟩ :=
    existsDominantCoeffInCompletion p Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick hMonomialChartUniformization σ.ch S1 φ hRef1 hφhat hφnz
  obtain ⟨uu, Pi, -, hu0, hu1, hPim, hPic, hexp⟩ :=
    exists_weierstrass_factorization_affine_subst hc σ S2 hRef2 (hsub12 hc1S) (hsub12 hb1S) hc1 hb1 φ hφ m hm0 hdiv
  have hφm2 : φ m ∈ adicCompletion w S2.ambientSubring := ClosedBallIdeal.adicCompletion_mono w (fun x hx => hsub12 hx) (hφhat m)
  obtain ⟨Sp, hRef, hsub, hGS, hMl, hMh⟩ := existsRefiningChartMonomial p Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick hMonomialChartUniformization
    σ.ch S2 {c, b, b / c} (({c, b} : Finset Ω).filter (· ≠ 0)) {φ m} hRef2 hG
    (by
      intro g hg
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with ⟨rfl | rfl, h0⟩
      · exact ⟨hcL, h0⟩
      · exact ⟨hbL, h0⟩)
    (by
      intro g hg; simp only [Finset.mem_singleton] at hg; subst hg; exact ⟨hφm2, hm0⟩)
  have hcS : c ∈ Sp.ambientSubring := hGS c (by simp)
  have hbS : b ∈ Sp.ambientSubring := hGS b (by simp)
  have hbcS : b / c ∈ Sp.ambientSubring := hGS (b / c) (by simp)
  have hmb : IsMonomialInChart p w Sp b := hMl b (by simp [hb0])
  have hψ0 : IsMonomialInCompletion w Sp.ambientSubring (Sp.boundary p w) (φ m) := hMh (φ m) (by simp)
  have hTL : T ∈ (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω) := by
    have hU : σ.U ∈ (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω) :=
      (le_sup_right : IntermediateField.adjoin σ.κ {σ.U} ≤ _) (IntermediateField.mem_adjoin_simple_self σ.κ σ.U)
    have hcL' := (le_sup_left : σ.l ≤ (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)) hcL
    have hbL' := (le_sup_left : σ.l ≤ (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)) hbL
    exact div_mem (sub_mem hU hcL') hbL'
  obtain ⟨nr, ar, har, hrel⟩ := thickUniformizationState_exists_monic_valuation_lt_one σ Sp T hTL hT1.le
  obtain ⟨sU, hsU, hgz, hψT⟩ := hexp T hT1.le
  have hsU1 : w sU = 1 := MonomialFractions.valuation_series_eq_one hT1.le hu0 hu1 hsU
  have hroot : ∀ r, w r ≤ 1 → Pi.IsRoot r → 1 ≤ w (T - r) := by
    intro r hr1 hr
    obtain ⟨sr, -, -, hsr⟩ := hexp r hr1
    rw [hr.eq_zero, mul_zero, mul_zero] at hsr
    have hz : IsZeroOfOrderAtLeast w σ.Ψ (c + b * r) 1 := by
      intro i hi
      obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
      exact AdicExpansion.valuationHasSum_congr w (fun j => by simp) hsr
    have hz1 : w (c + b * r) < 1 := by
      refine (w.map_add _ _).trans_lt (max_lt hc1 ?_)
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hr1).trans_lt hb1
    have h := hgood _ hz hz1
    have e : σ.U - (c + b * r) = b * (T - r) := by rw [← hbT]; ring
    rw [e, map_mul, ← hwb] at h
    exact (le_mul_iff_one_le_right hwb0).1 (by simpa using h)
  have hPi1 : w (Pi.eval T) = 1 := valuation_eval_eq_one_of_far_from_roots Pi hPim hPic T hT1.le hroot
  have hψeq : ψ = φ m * (sU * Pi.eval T) := by
    rw [hbT] at hψT
    exact WeierstrassPreparation.valuationHasSum_unique w σ.hψ hψT
  have hgS : ∀ k, φ k / φ m ∈ adicCompletion w Sp.ambientSubring := by
    intro k
    obtain ⟨g', hg', he⟩ := hdiv k
    have : φ k / φ m = g' := by rw [he, mul_div_assoc, div_self hm0, mul_one]
    rw [this]; exact ClosedBallIdeal.adicCompletion_mono w (fun x hx => hsub hx) hg'
  rcases hcU with h0 | hlt
  · subst h0
    refine ⟨Sp, 0, b, b, hRef, hcS, hbS, hb0, hwb.ge, hmb, ⟨nr, ar, har, hrel⟩,
      ⟨φ m, sU * Pi.eval T, fun k => φ k / φ m, hψ0, hgS, hgz, by rw [map_mul, hsU1, hPi1, one_mul], hψeq⟩,
      hmb, by rw [hwb, sub_zero], ?_⟩
    have e : σ.U / b = T := by rw [hTdef, sub_zero]
    rw [e]; exact Subring.subset_closure (Or.inr rfl)
  · have hc0 : c ≠ 0 := by
      rintro rfl; rw [sub_zero] at hlt; exact lt_irrefl _ hlt
    have hmc : IsMonomialInChart p w Sp c := hMl c (by simp [hc0])
    have hwc : w c = w σ.U := by
      have e : c = σ.U - (σ.U - c) := by ring
      rw [e, ← Valuation.map_neg, neg_sub]; exact Valuation.map_sub_eq_of_lt_right w hlt
    refine ⟨Sp, c, b, c, hRef, hcS, hbS, hb0, hwb.ge, hmb, ⟨nr, ar, har, hrel⟩,
      ⟨φ m, sU * Pi.eval T, fun k => φ k / φ m, hψ0, hgS, hgz, by rw [map_mul, hsU1, hPi1, one_mul], hψeq⟩,
      hmc, hwc, ?_⟩
    have e : σ.U / c = 1 + b / c * T := by rw [hTdef]; field_simp; ring
    rw [e]
    exact Subring.add_mem _ (Subring.one_mem _) (Subring.mul_mem _ (Subring.subset_closure (Or.inl hbcS))
      (Subring.subset_closure (Or.inr rfl)))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosestCenterSplitting

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosestCenterSplitting

variable (p : ℕ) [Fact p.Prime]

theorem polyChartInputUnitSeries_of_potential_eq_zero {Ω : Type u} [Field Ω] [CharP Ω p] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}
    (hc : ThickLocalUniformization.IsCompleteValuation w) {κ₀ : Subfield Ω} {K₀ : Set Ω} {n r₀ d₀ : ℕ} {ψ : Ω} (hψ : ψ ≠ 0)
    (hE : ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n) (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (hpot : σ.potential = 0)
    (hn : ¬ IsRamifiedCase p w σ) : PolyChartInputUnitSeries σ := by
  obtain ⟨c, b, hcL, hbL, hb0, hwb, hcU, hgood⟩ := exists_center_closest_of_not_isRamifiedCase σ hψ hpot hn
  exact polyChartInputUnitSeries_of_closest_center hc hE σ hψ c b hcL hbL hb0 hwb hcU hgood

theorem polyChartInputUnitSeriesOrChartOfAdjoin_of_conclusionOfToricCase (hT : ConclusionOfToricCase.{u} p) : PolyChartInputUnitSeriesOrChartOfAdjoin.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE K hK σ hpot
  by_cases hIsRamifiedCase : IsRamifiedCase p w σ
  · exact Or.inr (hT Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE K hK σ hpot hIsRamifiedCase)
  · exact Or.inl (polyChartInputUnitSeries_of_potential_eq_zero p hc hψ hE σ hpot hIsRamifiedCase)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
