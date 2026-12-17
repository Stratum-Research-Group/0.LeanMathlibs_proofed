import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.DominantCoefficient
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TwistedCaseAbsoluteCoordinates
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.WeierstrassPreparationDivision
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExpansionInPowers
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RefinedChartWithMonomials
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseDerivationChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.NewtonUniqueRootOnDisc
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationSummation
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.BoundedHigherDerivation
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartRingEquiv
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

namespace ShiftedCoeffs

variable {p} {Ω : Type u} [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0)
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem exists_shiftedCoeffs_hasSum_mem_adicCompletion_ne_zero (hc : ThickLocalUniformization.IsCompleteValuation w) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (hψ : ψ ≠ 0)
    (S1 : CoordinateChart p w σ.κ σ.l) (hRef : RefinesMonomially p w σ.ch S1) {c b : Ω} (hcS : c ∈ S1.ambientSubring) (hbS : b ∈ S1.ambientSubring)
    (hb0 : b ≠ 0) (hc1 : w c < 1) (hb1 : w b < 1) (hT : w ((σ.U - c) / b) ≤ 1) :
    ∃ φ : ℕ → Ω, (∀ k, ValuationHasSum w (fun i => σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k) (φ k)) ∧
      (∀ k, φ k ∈ adicCompletion w S1.ambientSubring) ∧ ∃ k, φ k ≠ 0 := by
  obtain ⟨hL, hN, hprop, hinj0⟩ := chartRingLocalNoetherianAdicFiner p Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick S1
    (chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff S1)
  have hw : ∀ x : S1.ambientSubring, w (x : Ω) ≤ 1 := fun x => (hprop x).1
  have hinj : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : S1.ambientSubring, w (f : Ω) < ε →
      f ∈ (Ideal.span {x : S1.ambientSubring | w (x : Ω) < 1}) ^ k := by
    intro k
    obtain ⟨ε, hε, h⟩ := hinj0 k
    refine ⟨ε, hε, fun f hf => Ideal.pow_right_mono ?_ k (h f hf)⟩
    intro x hx
    exact Ideal.subset_span ((hprop x).2.1 hx)
  let A := AdicCompletionMembership.completionSubring w S1.ambientSubring hw
  have hAle : ∀ y ∈ A, w y ≤ 1 := fun y hy => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S1.ambientSubring hw hy
  have hle : σ.ch.ambientSubring ≤ S1.ambientSubring := fun x hx => Subalgebra.map_mono hRef.1.1 hx
  have hΨA : ∀ i, σ.Ψ i ∈ A := fun i => ClosedBallIdeal.adicCompletion_mono w hle (σ.hΨ i)
  have hΨ1 : ∀ i, w (σ.Ψ i) ≤ 1 := fun i => hAle _ (hΨA i)
  have hcA : c ∈ A := AdicCompletionMembership.mem_adicCompletion_of_mem w S1.ambientSubring hcS
  have hbA : b ∈ A := AdicCompletionMembership.mem_adicCompletion_of_mem w S1.ambientSubring hbS
  have hterm : ∀ k i, w (σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k) ≤ w c ^ (i - k) := by
    intro k i
    have h1 := hΨ1 i
    have h2 := AdicExpansion.valuation_natCast_le_one w (i.choose k)
    have h4 : w b ^ k ≤ 1 := pow_le_one₀ zero_le hb1.le
    rw [map_mul, map_mul, map_mul, map_pow, map_pow]
    calc w (σ.Ψ i) * w ((i.choose k : ℕ) : Ω) * w c ^ (i - k) * w b ^ k ≤ 1 * 1 * w c ^ (i - k) * 1 := by gcongr
      _ = w c ^ (i - k) := by ring
  have hex : ∀ k, ∃ s, ValuationHasSum w (fun i => σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k) s := by
    intro k
    refine WeierstrassPreparation.exists_valuationHasSum_of_tendsto_zero w hc fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc1
    exact ⟨N + k, fun n hn => (hterm k n).trans_lt
      ((pow_le_pow_right_of_le_one' hc1.le (show N ≤ n - k by omega)).trans_lt hN)⟩
  choose φ hφ using hex
  refine ⟨φ, hφ, fun k => AdicExpansion.mem_adicCompletion_of_valuationHasSum w S1.ambientSubring hw hinj (fun i =>
    A.mul_mem (A.mul_mem (A.mul_mem (hΨA i) (natCast_mem A _)) (A.pow_mem hcA _)) (A.pow_mem hbA _)) (hφ k), ?_⟩
  by_contra hall
  push Not at hall
  have hρ : max (w c) (w b) < 1 := max_lt hc1 hb1
  have hC : ∀ k, ValuationHasSum w (fun i => σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k * ((σ.U - c) / b) ^ k)
      (φ k * ((σ.U - c) / b) ^ k) := fun k => by
    have h := AdicExpansion.valuationHasSum_mul_left w (((σ.U - c) / b) ^ k) (hφ k)
    rw [mul_comm (((σ.U - c) / b) ^ k) (φ k)] at h
    exact AdicExpansion.valuationHasSum_congr w (fun i => by ring) h
  have hS : ValuationHasSum w (fun k => φ k * ((σ.U - c) / b) ^ k) 0 :=
    AdicExpansion.valuationHasSum_congr w (fun k => by rw [hall k, zero_mul]) (WeierstrassPreparation.valuationHasSum_zero w)
  have hrow := AdicExpansion.valuationHasSum_triangular_rows w hρ
    (fun i k => σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k * ((σ.U - c) / b) ^ k)
    (fun i k hik => by simp [Nat.choose_eq_zero_of_lt hik])
    (fun i k => by
      by_cases hik : k ≤ i
      · have h1 := hΨ1 i
        have h2 := AdicExpansion.valuation_natCast_le_one w (i.choose k)
        have h3 : w ((σ.U - c) / b) ^ k ≤ 1 := pow_le_one₀ zero_le hT
        have h4 : w c ^ (i - k) ≤ max (w c) (w b) ^ (i - k) := pow_le_pow_left₀ zero_le (le_max_left _ _) _
        have h5 : w b ^ k ≤ max (w c) (w b) ^ k := pow_le_pow_left₀ zero_le (le_max_right _ _) _
        simp only [map_mul, map_pow]
        calc w (σ.Ψ i) * w ((i.choose k : ℕ) : Ω) * w c ^ (i - k) * w b ^ k * w ((σ.U - c) / b) ^ k
            ≤ 1 * 1 * max (w c) (w b) ^ (i - k) * max (w c) (w b) ^ k * 1 := by gcongr
          _ = max (w c) (w b) ^ i := by rw [mul_one, one_mul, one_mul, ← pow_add, Nat.sub_add_cancel hik]
      · simp [Nat.choose_eq_zero_of_lt (not_le.1 hik)])
    _ hC hS
  have hbz : b * ((σ.U - c) / b) + c = σ.U := by field_simp; ring
  have hkey : ∀ (z : Ω) (i : ℕ), ∑ k ∈ Finset.range (i + 1), σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k * z ^ k =
      σ.Ψ i * (b * z + c) ^ i := fun z i => by
    rw [add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hrow' : ValuationHasSum w (fun i => σ.Ψ i * σ.U ^ i) 0 := AdicExpansion.valuationHasSum_congr w (fun i => by
      show ∑ k ∈ Finset.range (i + 1), σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k * ((σ.U - c) / b) ^ k =
        σ.Ψ i * σ.U ^ i
      rw [hkey, hbz]) hrow
  exact hψ (WeierstrassPreparation.valuationHasSum_unique w σ.hψ hrow')

end ShiftedCoeffs

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivFrobenius in
theorem twistedCaseListRecordExists_of_existsDominantCoeffInCompletion (hDom : ExistsDominantCoeffInCompletion.{u} p) : TwistedCaseListRecordExists.{u} p := by
  have hRC := existsRefinedChartWithMonomials.{u} p
  have hRH := existsRefiningChartMonomial.{u} p
  have hK : ExistsHasseCoordinateDistLeDeriv.{u} p := existsHasseCoordinateDistLeDeriv_of_distToPthPowersLeSupDerivation (distToPthPowersLeSupDerivation_of_existsDerivationBound p (existsDerivationBoundOfDistToPthPowers p)) (firstHasseOperatorIsDerivation p) (existsHasseOperatorsPreservingChartRing p)
  have hCB := chartCoordsArePBasis.{u} p
  have hN := newtonUniqueRootOnDisc.{u}
  have hS := existsTwistedRingHom.{u} p
  have hA3 := distToPthPowersOfMinimalFrobenius.{u} p
  classical
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ j a hP hn
  obtain ⟨hj, haL, hUa, hmin, hst⟩ := hP
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  have hρQ : 0 < infDist w σ.U σ.l ^ p ^ j := lt_of_le_of_lt zero_le hUa
  have hρ0 : 0 < infDist w σ.U σ.l := by
    rcases ((zero_le : (0:ℝ≥0) ≤ infDist w σ.U σ.l)).eq_or_lt with h0 | h0
    · rw [← h0, zero_pow (pow_pos hpos j).ne'] at hρQ; exact absurd hρQ (lt_irrefl _)
    · exact h0
  have hch : infDist w σ.U σ.l ^ p ^ j * w (σ.U ^ p ^ j - a) < (infDist w σ.U σ.l ^ p ^ j) ^ 2 := by
    rw [sq]; exact mul_lt_mul_of_pos_left hUa hρQ
  obtain ⟨c, hcL, hcc, hcQ⟩ := exists_mem_sub_lt_valuation_and_pow_mul_lt_of_infDist w σ.l σ.U (p ^ j) _ _ hch
  obtain ⟨b, hbL, hwb⟩ := exists_mem_valuation_eq_valuation_sub w σ.l σ.U hn hcL
  have hρb : infDist w σ.U σ.l ≤ w b := hwb ▸ infDist_le_of_mem w _ hcL
  have hwb0 : 0 < w b := lt_of_lt_of_le hρ0 hρb
  have hUc0 : 0 < w (σ.U - c) := hwb ▸ hwb0
  have hb0 : b ≠ 0 := fun h => by rw [h, map_zero] at hwb0; exact lt_irrefl _ hwb0
  have hwbQ : 0 < w b ^ p ^ j := pow_pos hwb0 _
  have hdiff : ((σ.U - c) / b) ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j = (σ.U ^ p ^ j - a) / b ^ p ^ j := by
    rw [div_pow, sub_pow_char_pow, div_sub_div_same]; congr 1; ring
  have hwdiff : w (((σ.U - c) / b) ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j) =
      w (σ.U ^ p ^ j - a) / w b ^ p ^ j := by
    rw [hdiff, map_div₀, map_pow]
  have hlt1 : w (σ.U ^ p ^ j - a) / w b ^ p ^ j < 1 := by
    rw [div_lt_one hwbQ]; exact lt_of_lt_of_le hUa (pow_le_pow_left₀ zero_le hρb _)
  have hT1 : w ((σ.U - c) / b) = 1 := by rw [map_div₀, hwb, div_self (ne_of_gt hUc0)]
  have ha'L : (a - c ^ p ^ j) / b ^ p ^ j ∈ σ.l := div_mem (sub_mem haL (pow_mem hcL _)) (pow_mem hbL _)
  have ha'1 : w ((a - c ^ p ^ j) / b ^ p ^ j) ≤ 1 := by
    have e : (a - c ^ p ^ j) / b ^ p ^ j = ((σ.U - c) / b) ^ p ^ j -
        (((σ.U - c) / b) ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j) := by ring
    rw [e]; refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [map_pow, hT1, one_pow]
    · rw [hwdiff]; exact hlt1.le
  have hMonomialChartUniformization : Desingularization.MonomialChartUniformization σ.κ (Desingularization.restrict w σ.l) := by
    have htr : Algebra.trdeg σ.κ σ.l = (n : Cardinal) := by
      have := σ.trdeg; push_cast at this; exact Cardinal.add_one_inj.mp this
    exact hE σ.κ σ.ffin σ.l (Desingularization.restrict w σ.l) σ.vff σ.thick htr
  have hc1 : w c ≤ 1 := by
    by_cases h0 : c = 0
    · rw [h0, map_zero]; exact zero_le
    · have hlt := hcc h0
      have e : c = (c - σ.U) + σ.U := by ring
      have hle : w c ≤ max (w (c - σ.U)) (w σ.U) := by
        conv_lhs => rw [e]
        exact Valuation.map_add _ _ _
      rw [Valuation.map_sub_swap] at hle
      rcases le_max_iff.mp hle with h | h
      · exact absurd hlt (not_lt.mpr h)
      · exact h.trans σ.hU.le
  have hU1 : w (σ.U - c) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le σ.hU.le hc1)
  have hb1 : w b ≤ 1 := hwb ▸ hU1
  have hUc1 : w (σ.U - c) < 1 := by
    by_cases h0 : c = 0
    · rw [h0, sub_zero]; exact σ.hU
    · exact (hcc h0).trans_le hc1
  have hb1' : w b < 1 := hwb ▸ hUc1
  have hc1' : w c < 1 := by
    have e : c = σ.U - (σ.U - c) := by ring
    rw [e]; exact (w.map_sub _ _).trans_lt (max_lt σ.hU hUc1)
  obtain ⟨S1, hRef1, hG1, -⟩ := hRC Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick hMonomialChartUniformization σ.ch {c, b, ((a - c ^ p ^ j) / b ^ p ^ j)} ∅
    (by
      intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨hcL, hc1⟩
      · exact ⟨hbL, hb1⟩
      · exact ⟨ha'L, ha'1⟩)
    (by simp)
  have hc1S : c ∈ S1.ambientSubring := hG1 c (by simp)
  have hb1S : b ∈ S1.ambientSubring := hG1 b (by simp)
  have ha1S : ((a - c ^ p ^ j) / b ^ p ^ j) ∈ S1.ambientSubring := hG1 _ (by simp)
  have hcQ' : w b ^ p ^ j * w (σ.U ^ p ^ j - a) < (infDist w σ.U σ.l ^ p ^ j) ^ 2 := by rw [hwb]; exact hcQ
  obtain ⟨φ, hφ, hφhat, hφnz⟩ := ShiftedCoeffs.exists_shiftedCoeffs_hasSum_mem_adicCompletion_ne_zero w hc σ hψ S1 hRef1 hc1S hb1S hb0 hc1' hb1' hT1.le
  obtain ⟨S2, hRef2, hsub12, m, hm0, hmm, hdiv⟩ :=
    hDom Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick hMonomialChartUniformization σ.ch S1 φ hRef1 hφhat hφnz
  have hc2S : c ∈ S2.ambientSubring := hsub12 hc1S
  have hb2S : b ∈ S2.ambientSubring := hsub12 hb1S
  have ha2S : ((a - c ^ p ^ j) / b ^ p ^ j) ∈ S2.ambientSubring := hsub12 ha1S
  obtain ⟨ψ0, uu, K, Pk, hψ0, hψ00, -, huu, hu0, hu1, hut, hPc, hPd, hPK, hPm, hid⟩ :=
    weierstrass_frobenius_division p Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ j a c b S2 ⟨hj, haL, hUa, hmin, hst⟩ hn hRef2 hc2S hb2S ha2S hb0
      hb1' hwb hρb hcQ' φ hφ m hm0 hmm hdiv
  have hw1 : ∀ x : S2.ambientSubring, w (x : Ω) ≤ 1 := fun x => valuation_le_one_of_mem_ambientSubring w S2 x.2
  have hnhat : ∀ k i, (hasseDeriv i ((Pk k).map (iterateFrobenius Ω p j))).eval ((a - c ^ p ^ j) / b ^ p ^ j) ∈ adicCompletion w S2.ambientSubring :=
    fun k i => eval_hasseDeriv_map_iterateFrobenius_mem_adicCompletion w S2.ambientSubring hw1 (Pk k) (hPc k) j i (AdicCompletionMembership.mem_adicCompletion_of_mem w _ ha2S)
  obtain ⟨Sp, hRef, hsub, hG, hMl, hMh⟩ := hRH Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick hMonomialChartUniformization σ.ch S2 {c, b, ((a - c ^ p ^ j) / b ^ p ^ j)}
    (({c, b} : Finset Ω).filter (· ≠ 0))
    ((insert ψ0 ((Finset.range (K + 1) ×ˢ Finset.range (p ^ j + 1)).image
      (fun ki => (hasseDeriv ki.2 ((Pk ki.1).map (iterateFrobenius Ω p j))).eval ((a - c ^ p ^ j) / b ^ p ^ j)))).filter (· ≠ 0))
    hRef2 (by
      intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨hcL, hc1⟩
      · exact ⟨hbL, hb1⟩
      · exact ⟨ha'L, ha'1⟩)
    (by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with ⟨rfl | rfl, h0⟩
      · exact ⟨hcL, h0⟩
      · exact ⟨hbL, h0⟩)
    (by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image] at hm
      obtain ⟨hm | ⟨ki, -, rfl⟩, h0⟩ := hm
      · subst hm; exact ⟨hψ0, h0⟩
      · exact ⟨hnhat _ _, h0⟩)
  have ha'S : ((a - c ^ p ^ j) / b ^ p ^ j) ∈ Sp.ambientSubring := hG _ (by simp)
  have hcS : c ∈ Sp.ambientSubring := hG _ (by simp)
  have hbS : b ∈ Sp.ambientSubring := hG _ (by simp)
  have hmb : IsMonomialInChart p w Sp b := hMl b (by simp [hb0])
  have hmc : c = 0 ∨ IsMonomialInChart p w Sp c := by
    by_cases h0 : c = 0
    · exact Or.inl h0
    · exact Or.inr (hMl c (by simp [h0]))
  have hmono : adicCompletion w S2.ambientSubring ⊆ adicCompletion w Sp.ambientSubring := ClosedBallIdeal.adicCompletion_mono w hsub
  have hψm : IsMonomialInCompletion w Sp.ambientSubring (Sp.boundary p w) ψ0 := hMh ψ0 (by simp [hψ00])
  have hnlist : ∀ k i, (hasseDeriv i ((Pk k).map (iterateFrobenius Ω p j))).eval ((a - c ^ p ^ j) / b ^ p ^ j) = 0 ∨
      IsMonomialInCompletion w Sp.ambientSubring (Sp.boundary p w) ((hasseDeriv i ((Pk k).map (iterateFrobenius Ω p j))).eval ((a - c ^ p ^ j) / b ^ p ^ j)) := by
    intro k i
    by_cases h0 : (hasseDeriv i ((Pk k).map (iterateFrobenius Ω p j))).eval ((a - c ^ p ^ j) / b ^ p ^ j) = 0
    · exact Or.inl h0
    · right
      have hk : k < K + 1 := by
        by_contra hk; push Not at hk
        apply h0; rw [hPK k (by omega), Polynomial.map_zero, map_zero, eval_zero]
      have hi : i < p ^ j + 1 := by
        by_contra hi; push Not at hi
        exact h0 (eval_hasseDeriv_map_iterateFrobenius_eq_zero_of_natDegree_lt (Pk k) j i _ (by have := hPd k; omega))
      exact hMh _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(k, i),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hi⟩, rfl⟩), h0⟩)
  have hCBS := hCB Ω w σ.κ σ.l σ.ffin σ.vff Sp
  have hinf : infDist w σ.U σ.l ^ p ^ j / w b ^ p ^ j ≤ ⨅ y : σ.l, w ((a - c ^ p ^ j) / b ^ p ^ j - (y : Ω) ^ p) := by
    haveI : Nonempty σ.l := ⟨0⟩
    refine le_ciInf fun y => ?_
    have hmin' : ∀ i < j, ∀ c' ∈ σ.l.toSubfield,
        infDist w σ.U (σ.l.toSubfield : Set Ω) ^ p ^ i ≤ w (σ.U ^ p ^ i - c') := by
      intro i hi c' hc'
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · simpa using infDist_le_of_mem w _ hc'
      · exact hmin i hi hi1 c' hc'
    have hmem : c ^ p ^ (j - 1) + b ^ p ^ (j - 1) * (y : Ω) ∈ σ.l.toSubfield :=
      add_mem (pow_mem hcL _) (mul_mem (pow_mem hbL _) y.2)
    have hA : infDist w σ.U (σ.l : Set Ω) ^ p ^ j ≤ w (a - (c ^ p ^ (j - 1) + b ^ p ^ (j - 1) * (y : Ω)) ^ p) :=
      hA3 Ω w σ.l.toSubfield σ.U a j hj haL hUa hmin' _ hmem
    have heq : (a - c ^ p ^ j) / b ^ p ^ j - (y : Ω) ^ p =
        (a - (c ^ p ^ (j - 1) + b ^ p ^ (j - 1) * (y : Ω)) ^ p) / b ^ p ^ j := by
      rw [add_pow_pred_mul_pow_char j hj]; field_simp; ring
    rw [heq, map_div₀, map_pow]
    gcongr
  obtain ⟨wc, wlog, DD, hDD, hpres, hbound⟩ := hK Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick Sp hCBS _ ha'S
    (lt_of_lt_of_le (div_pos (pow_pos hρ0 _) hwbQ) hinf)
  have hlow := hinf.trans hbound
  have hH1 : w (DD 1 ((a - c ^ p ^ j) / b ^ p ^ j)) ≤ 1 := valuation_le_one_of_mem_ambientSubring w Sp (hpres 1 _ ha'S)
  have hHpos : 0 < w (DD 1 ((a - c ^ p ^ j) / b ^ p ^ j)) :=
    lt_of_lt_of_le (div_pos (pow_pos hρ0 _) hwbQ) hlow
  have hDD0 : DD 0 ((a - c ^ p ^ j) / b ^ p ^ j) = (a - c ^ p ^ j) / b ^ p ^ j :=
    hDD.1 _ (AdicCompletionMembership.mem_adicCompletion_of_mem w _ ha'S)
  have hnewt : w (DD 0 ((a - c ^ p ^ j) / b ^ p ^ j) - ((σ.U - c) / b) ^ p ^ j) <
      w (DD 1 ((a - c ^ p ^ j) / b ^ p ^ j)) ^ 2 := by
    rw [hDD0, Valuation.map_sub_swap, hwdiff]
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ zero_le hlow 2)
    rw [div_pow, div_lt_div_iff₀ hwbQ (pow_pos hwbQ 2)]
    have h2 : w b ^ p ^ j * w (σ.U ^ p ^ j - a) < (infDist w σ.U σ.l ^ p ^ j) ^ 2 := by rw [hwb]; exact hcQ
    calc w (σ.U ^ p ^ j - a) * (w b ^ p ^ j) ^ 2 = (w b ^ p ^ j * w (σ.U ^ p ^ j - a)) * w b ^ p ^ j := by ring
      _ < (infDist w σ.U σ.l ^ p ^ j) ^ 2 * w b ^ p ^ j := mul_lt_mul_of_pos_right h2 hwbQ
  obtain ⟨δ, hδeq, hδsum, -⟩ := hN Ω w hc (fun i => DD i ((a - c ^ p ^ j) / b ^ p ^ j)) (((σ.U - c) / b) ^ p ^ j)
    (w (DD 1 ((a - c ^ p ^ j) / b ^ p ^ j))) hHpos hH1 rfl (fun i _ => valuation_le_one_of_mem_ambientSubring w Sp (hpres i _ ha'S)) hnewt
  have hδlt : w δ < w (DD 1 ((a - c ^ p ^ j) / b ^ p ^ j)) := by
    have h3 : w δ * w (DD 1 ((a - c ^ p ^ j) / b ^ p ^ j)) <
        w (DD 1 ((a - c ^ p ^ j) / b ^ p ^ j)) * w (DD 1 ((a - c ^ p ^ j) / b ^ p ^ j)) := by
      rw [hδeq, ← sq]; exact hnewt
    exact lt_of_mul_lt_mul_right h3 zero_le
  have hδeq' : w δ * w (DD 1 ((a - c ^ p ^ j) / b ^ p ^ j)) =
      w (((σ.U - c) / b) ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j) := by
    rw [hδeq]; show w (DD 0 _ - _) = _; rw [hDD0, Valuation.map_sub_swap]
  obtain ⟨sg, hsg, hsgc⟩ := hS Ω w hc σ.κ σ.l Sp wc wlog DD hDD hpres δ (lt_of_lt_of_le hδlt hH1)
  let rc : StepRecord p w σ.toUniformizationState :=
    { kind := 2, adj := false, Sp := Sp, c := c, b := b, a := a, j := j, f := 0, β := 0,
      h := DD 1 ((a - c ^ p ^ j) / b ^ p ^ j), δ₀ := δ, DDw := DD, sig := sg, wc := wc, wlog := wlog, e := 0,
      ζ := 0, xn := fun _ => 0 }
  refine ⟨rc, ⟨⟨⟨rfl, rfl, rfl, hRef, haL, hj, hUa, hcL, hbL, hb0, hwb, hρb, hDD, ha'S, rfl, ?_, hsg, hδsum, hδlt,
    hδeq'⟩, hcc, hmc, hmb⟩, hcS, hbS, ψ0, uu, K, Pk, hψm,
    fun i => hmono (huu i), hu0, hu1, hut, fun k i => hmono (hPc k i), hPd, hPK, hPm, hid, hnlist⟩, hpres, hsgc⟩
  exact fun h0 => (ne_of_gt hHpos) (by rw [show DD 1 ((a - c ^ p ^ j) / b ^ p ^ j) = 0 from h0, map_zero])

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
