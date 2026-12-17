import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionRegularity
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.WeierstrassPreparationDivision
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionLimits
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartRingEquiv
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.LaurentMonomialsPerronTransform
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StepListRecords
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExpansionInPowers
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseDerivationChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeFieldConditions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartDataAtZeroPotential
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionEval
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricChartWithParameters
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldedFieldConditions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CompletionCoordinateExpansion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldCaseOfDominantCoefficient
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ZetaExpansion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationClosure
import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem isNoetherianRing_completionSubring (hc : ThickLocalUniformization.IsCompleteValuation w) (R : Subring Ω) [IsLocalRing R] [IsNoetherianRing R]
    (hw : ∀ x : R, w (x : Ω) ≤ 1) (hdom : ∀ f : R, f ∈ maximalIdeal R ↔ w (f : Ω) < 1)
    (hε : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R, w (f : Ω) < ε → f ∈ maximalIdeal R ^ k) :
    IsNoetherianRing (AdicCompletionMembership.completionSubring w R hw) := by
  obtain ⟨e, -⟩ := CompletionIsomorphism.exists_adicCompletion_ringEquiv_completionSubring w R hw hdom hc hε
  have hN : IsNoetherianRing (AdicCompletion (maximalIdeal R) R) := by
    obtain ⟨m, v, hv⟩ := (Submodule.fg_iff_exists_fin_generating_family).1
      ((maximalIdeal R).fg_of_isNoetherianRing)
    set ι := algebraMap R (AdicCompletion (maximalIdeal R) R)
    have hjz : Ideal.span (Set.range (ι ∘ v)) = maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
      calc Ideal.span (Set.range (ι ∘ v)) = (Ideal.span (Set.range v)).map ι := by
            rw [Ideal.map_span, Set.range_comp]
        _ = (maximalIdeal R).map ι := congrArg (Ideal.map ι) hv
        _ = _ := AdicCompletion.maximalIdeal_eq_map.symm
    have hcomp : IsAdicComplete (Ideal.span (Set.range (ι ∘ v))) (AdicCompletion (maximalIdeal R) R) := by
      rw [hjz]; infer_instance
    exact Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity.isNoetherianRing_of_isAdicComplete_of_forall_sub_mem_pow ι (ι ∘ v) (fun N s => by rw [hjz]; exact ChartRegularity.exists_sub_algebraMap_mem_maximalIdeal_pow N s)
  exact isNoetherianRing_of_ringEquiv _ e

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

open IsLocalRing

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem exists_valuation_choose_mul_pow_lt {Ψ : ℕ → Ω} (hΨ : ∀ i, w (Ψ i) ≤ 1) {c : Ω} (hc1 : w c < 1) (j : ℕ) :
    ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (((n.choose j : ℕ) : Ω) * Ψ n * c ^ (n - j)) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc1
  refine ⟨N + j + 1, fun n hn => ?_⟩
  rw [map_mul, map_mul, map_pow]
  have h1 := AdicExpansion.valuation_natCast_le_one w (n.choose j)
  have h2 : w c ^ (n - j) ≤ w c ^ N := pow_le_pow_right_of_le_one' hc1.le (by omega)
  calc w ((n.choose j : ℕ) : Ω) * w (Ψ n) * w c ^ (n - j) ≤ 1 * 1 * w c ^ N := by gcongr; exact hΨ n
    _ < ε := by simpa using hN

theorem valuationHasSum_taylorCoeff_mul_pow (hc : ThickLocalUniformization.IsCompleteValuation w) {Ψ : ℕ → Ω} (hΨ : ∀ i, w (Ψ i) ≤ 1) {c U0 : Ω} (hc1 : w c < 1)
    (hU1 : w U0 < 1) (psc : ℕ → Ω) (hpsc : ∀ j, ValuationHasSum w (fun i => ((i.choose j : ℕ) : Ω) * Ψ i * c ^ (i - j)) (psc j))
    (hpsc1 : ∀ j, w (psc j) ≤ 1) {ψ : Ω} (hψ : ValuationHasSum w (fun i => Ψ i * (c + U0) ^ i) ψ) :
    ValuationHasSum w (fun j => psc j * U0 ^ j) ψ := by
  obtain ⟨s, hs⟩ := WeierstrassPreparation.exists_valuationHasSum_of_tendsto_zero w hc (a := fun j => psc j * U0 ^ j) (by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hU1
    refine ⟨N, fun n hn => ?_⟩
    rw [map_mul, map_pow]
    calc w (psc n) * w U0 ^ n ≤ 1 * w U0 ^ N :=
          mul_le_mul (hpsc1 n) (pow_le_pow_right_of_le_one' hU1.le hn) zero_le zero_le_one
      _ < ε := by simpa using hN)
  set ρ := max (w c) (w U0) with hρ
  have hρ1 : ρ < 1 := max_lt hc1 hU1
  have hrows := AdicExpansion.valuationHasSum_triangular_rows w hρ1 (fun i k => ((i.choose k : ℕ) : Ω) * Ψ i * c ^ (i - k) * U0 ^ k)
    (fun i k hik => by simp [Nat.choose_eq_zero_of_lt hik])
    (fun i k => by
      by_cases hik : k ≤ i
      · rw [map_mul, map_mul, map_mul, map_pow, map_pow]
        have h1 := AdicExpansion.valuation_natCast_le_one w (i.choose k)
        calc w ((i.choose k : ℕ) : Ω) * w (Ψ i) * w c ^ (i - k) * w U0 ^ k ≤ 1 * 1 * ρ ^ (i - k) * ρ ^ k := by
              gcongr
              · exact hΨ i
              · exact le_max_left _ _
              · exact le_max_right _ _
          _ = ρ ^ i := by rw [one_mul, one_mul, ← pow_add]; congr 1; omega
      · push Not at hik; simp [Nat.choose_eq_zero_of_lt hik])
    (fun k => psc k * U0 ^ k)
    (fun k => by
      have h := AdicExpansion.valuationHasSum_mul_left w (U0 ^ k) (hpsc k)
      rw [mul_comm (U0 ^ k)] at h
      exact AdicExpansion.valuationHasSum_congr w (fun i => by ring) h)
    hs
  have hrows' : ValuationHasSum w (fun i => Ψ i * (c + U0) ^ i) s := by
    refine AdicExpansion.valuationHasSum_congr w (fun i => ?_) hrows
    rw [add_comm c U0, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [WeierstrassPreparation.valuationHasSum_unique w hψ hrows']
  exact hs

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem prod_mul_zpow_pow {r : ℕ} (y : Fin r → Ω) (z : Ω) (M : ℤ) (A : Fin r → ℕ) :
    ∏ k, (y k * z ^ M) ^ A k = (∏ k, y k ^ A k) * z ^ (M * ∑ k, (A k : ℤ)) := by
  have e1 : ∀ k, (y k * z ^ M) ^ A k = y k ^ A k * (z ^ M) ^ A k := fun k => mul_pow _ _ _
  rw [Finset.prod_congr rfl fun k _ => e1 k, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← zpow_natCast, ← zpow_mul, Nat.cast_sum]

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section

theorem exists_forall_ge_eq_sum_mul_of_isNoetherianRing {A : Type*} [CommRing A] [IsNoetherianRing A] (f : ℕ → A) :
    ∃ J, ∀ J', J ≤ J' → ∀ j, J' < j → ∃ g : Fin (J' + 1) → A, f j = ∑ i, g i * f i := by
  let I : ℕ →o Ideal A := ⟨fun n => Ideal.span (Set.range (fun i : Fin (n + 1) => f i)), fun m n hmn => by
    apply Ideal.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, by omega⟩, rfl⟩⟩
  obtain ⟨J, hJ⟩ := (monotone_stabilizes_iff_noetherian (R := A) (M := A)).2 inferInstance I
  refine ⟨J, fun J' hJ' j hj => ?_⟩
  have hmem : f j ∈ I j := Ideal.subset_span ⟨⟨j, by omega⟩, rfl⟩
  rw [← hJ j (by omega), hJ J' hJ'] at hmem
  obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
  exact ⟨g, by rw [← hg]⟩

end

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem monomial_mul_pow_eq_mul_div_mul_zpow_sub {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0) (U0 Ej Ej0 : Ω) (hU0 : U0 ≠ 0) (hE0 : Ej0 ≠ 0)
    (mj mj0 : Fin r → ℤ) (j j0 : ℕ) :
    Ej * (∏ i, x i ^ mj i) * U0 ^ j = Ej0 * (∏ i, x i ^ mj0 i) * U0 ^ j0 * (Ej / Ej0) *
      (U0 ^ ((j : ℤ) - j0) * ∏ i, x i ^ (fun i => mj i - mj0 i) i) := by
  have hP : ∀ m : Fin r → ℤ, (∏ i, x i ^ m i) ≠ 0 := fun m => Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i)
  have h1 : ∏ i, x i ^ (fun i => mj i - mj0 i) i = (∏ i, x i ^ mj i) / ∏ i, x i ^ mj0 i := by
    rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun i _ => zpow_sub₀ (hx0 i) _ _
  rw [h1, zpow_sub₀ hU0, zpow_natCast, zpow_natCast]
  have := hP mj0
  have := pow_ne_zero j0 hU0
  field_simp

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem exists_center_of_isRamifiedCase {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
    (hIsRamifiedCase : IsRamifiedCase p w σ) :
    ∃ c : Ω, c ∈ σ.l ∧ w (σ.U - c) = infDist w σ.U σ.l ∧ (∀ g ∈ σ.l, w (σ.U - c) ≠ w g) ∧
      (c ≠ 0 → w (σ.U - c) < w c) ∧ w c < 1 ∧ σ.U - c ≠ 0 ∧ w (σ.U - c) < 1 := by
  classical
  obtain ⟨c₁, hc₁l, hc₁d, hc₁o⟩ := hIsRamifiedCase
  have hdle : infDist w σ.U σ.l ≤ w σ.U := by
    have := ciInf_le (f := fun c : ((σ.l : IntermediateField σ.κ Ω) : Set Ω) => w (σ.U - c))
      (OrderBot.bddBelow _) ⟨0, σ.l.zero_mem⟩
    simpa [infDist] using this
  set c : Ω := if w σ.U = infDist w σ.U σ.l then 0 else c₁ with hcdef
  have hcl : c ∈ σ.l := by
    rw [hcdef]; split_ifs
    · exact σ.l.zero_mem
    · exact hc₁l
  have hcd : w (σ.U - c) = infDist w σ.U σ.l := by
    rw [hcdef]; split_ifs with h
    · simpa using h
    · exact hc₁d
  have hco : ∀ g ∈ σ.l, w (σ.U - c) ≠ w g := by rw [hcd, ← hc₁d]; exact hc₁o
  have hcc : c ≠ 0 → w (σ.U - c) < w c := by
    intro hc0
    rw [hcdef] at hc0 ⊢
    split_ifs at hc0 ⊢ with h
    · exact absurd rfl hc0
    · have hlt : w (σ.U - c₁) < w σ.U := by rw [hc₁d]; exact lt_of_le_of_ne hdle (Ne.symm h)
      have hwc : w c₁ = w σ.U := by
        have h2 : c₁ = σ.U + (-(σ.U - c₁)) := by ring
        rw [h2, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg])]
      rw [hwc]; exact hlt
  have hU0 : σ.U - c ≠ 0 := by
    intro h0; apply hco 0 σ.l.zero_mem; rw [h0]
  have hU1 : w (σ.U - c) < 1 := (hcd.le.trans hdle).trans_lt σ.hU
  have hc1 : w c < 1 := by
    have h2 : c = σ.U + (-(σ.U - c)) := by ring
    rw [h2]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt σ.hU (by rw [Valuation.map_neg]; exact hU1))
  exact ⟨c, hcl, hcd, hco, hcc, hc1, hU0, hU1⟩

theorem valuation_eq_one_of_mem_adicCompletion_of_inv_mem {R : Subring Ω} (hw : ∀ x : R, w (x : Ω) ≤ 1) {e : Ω} (he : e ∈ adicCompletion w R) (he0 : e ≠ 0)
    (hei : e⁻¹ ∈ adicCompletion w R) : w e = 1 := by
  have h1 := AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w R hw he
  have h2 := AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w R hw hei
  rw [map_inv₀] at h2
  have hpos : 0 < w e := lt_of_le_of_ne zero_le (fun h => he0 ((map_eq_zero w).1 h.symm))
  exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem eq_of_valuation_sub_lt_one {k' : Subfield Ω} (hk' : IsTriviallyValued w k') {x b b' : Ω} (hb : b ∈ k') (hb' : b' ∈ k')
    (h : w (x - b) < 1) (h' : w (x - b') < 1) : b = b' := by
  by_contra hne
  have hd : w (b' - b) < 1 := by
    have e : b' - b = (x - b) - (x - b') := by ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  have h1 := hk' ⟨b' - b, sub_mem hb' hb⟩ (sub_ne_zero.2 (Ne.symm hne))
  simp only at h1
  rw [h1] at hd; exact lt_irrefl _ hd

theorem valuation_le_one_of_isTriviallyValued {k : Subfield Ω} (hk : IsTriviallyValued w k) (a : k) : w (a : Ω) ≤ 1 := by
  by_cases h : (a : Ω) = 0
  · rw [h, map_zero]; exact zero_le_one
  · exact (hk a h).le

noncomputable def nearbyRingHom {k k' : Subfield Ω} (hk : IsTriviallyValued w k) (hk' : IsTriviallyValued w k')
    (h : ∀ a ∈ k, ∃ b ∈ k', w (a - b) < 1) : k →+* k' where
  toFun a := ⟨Classical.choose (h a a.2), (Classical.choose_spec (h a a.2)).1⟩
  map_one' := by
    apply Subtype.ext
    exact eq_of_valuation_sub_lt_one hk' (Classical.choose_spec (h _ (1 : k).2)).1 k'.one_mem
      (Classical.choose_spec (h _ (1 : k).2)).2 (by simp)
  map_mul' a b := by
    apply Subtype.ext
    have ha := Classical.choose_spec (h a a.2)
    have hb := Classical.choose_spec (h b b.2)
    have hab := Classical.choose_spec (h (a * b) (a * b).2)
    refine eq_of_valuation_sub_lt_one hk' hab.1 (k'.mul_mem ha.1 hb.1) hab.2 ?_
    show w ((a : Ω) * b - Classical.choose (h a a.2) * Classical.choose (h b b.2)) < 1
    have e : (a : Ω) * b - Classical.choose (h a a.2) * Classical.choose (h b b.2) =
        (a : Ω) * ((b : Ω) - Classical.choose (h b b.2)) +
          ((a : Ω) - Classical.choose (h a a.2)) * Classical.choose (h b b.2) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (valuation_le_one_of_isTriviallyValued hk a)) hb.2
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_le_one_of_isTriviallyValued hk' ⟨_, hb.1⟩)) ha.2
  map_zero' := by
    apply Subtype.ext
    exact eq_of_valuation_sub_lt_one hk' (Classical.choose_spec (h _ (0 : k).2)).1 k'.zero_mem
      (Classical.choose_spec (h _ (0 : k).2)).2 (by simp)
  map_add' a b := by
    apply Subtype.ext
    have ha := Classical.choose_spec (h a a.2)
    have hb := Classical.choose_spec (h b b.2)
    have hab := Classical.choose_spec (h (a + b) (a + b).2)
    refine eq_of_valuation_sub_lt_one hk' hab.1 (k'.add_mem ha.1 hb.1) hab.2 ?_
    show w ((a : Ω) + b - (Classical.choose (h a a.2) + Classical.choose (h b b.2))) < 1
    have e : (a : Ω) + b - (Classical.choose (h a a.2) + Classical.choose (h b b.2)) =
        ((a : Ω) - Classical.choose (h a a.2)) + ((b : Ω) - Classical.choose (h b b.2)) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha.2 hb.2)

theorem valuation_sub_nearbyRingHom_lt_one {k k' : Subfield Ω} (hk : IsTriviallyValued w k) (hk' : IsTriviallyValued w k')
    (h : ∀ a ∈ k, ∃ b ∈ k', w (a - b) < 1) (a : k) : w ((a : Ω) - (nearbyRingHom hk hk' h a : Ω)) < 1 :=
  (Classical.choose_spec (h a a.2)).2

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.ThickLocalUniformization

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem algebraicIndependentResidues_of_valuation_sub_lt_one {k₁ k₂ : Subfield Ω} {K₁ : IntermediateField k₁ Ω} {K₂ : IntermediateField k₂ Ω}
    (j : k₂ →+* k₁) (hj : ∀ c : k₂, w ((c : Ω) - j c) < 1) (h1 : ∀ c : k₁, w (c : Ω) ≤ 1)
    {m : ℕ} (W : Fin m → K₁) (hW : Desingularization.AlgebraicIndependentResidues k₁ (Desingularization.restrict w K₁) W) (z : Fin m → Ω) (hz : ∀ i, z i ∈ K₂)
    (hzl : ∀ i, w ((W i : Ω) - z i) < 1) :
    Desingularization.AlgebraicIndependentResidues k₂ (Desingularization.restrict w K₂) (fun i => (⟨z i, hz i⟩ : K₂)) := by
  have hW1 : ∀ i, w (W i : Ω) = 1 := by
    intro i
    have := hW (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
    simpa [Desingularization.restrict] using this
  have hz1 : ∀ i, w (z i) = 1 := by
    intro i
    have := hzl i
    rw [← neg_sub, Valuation.map_neg, ← hW1 i] at this
    rw [Valuation.map_eq_of_sub_lt w this, hW1 i]
  intro Q hQ
  have hP : MvPolynomial.map j Q ≠ 0 := by
    intro h
    apply hQ
    exact MvPolynomial.map_injective j j.injective (by rw [h, map_zero])
  have hv := hW _ hP
  simp only [Desingularization.restrict, Valuation.comap_apply, IntermediateField.algebraMap_apply] at hv ⊢
  rw [coe_aeval_eq_sum] at hv ⊢
  rw [MvPolynomial.support_map_of_injective _ j.injective] at hv
  simp only [MvPolynomial.coeff_map] at hv
  rw [← hv]
  apply Valuation.map_eq_of_sub_lt
  rw [hv, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w one_ne_zero (fun d _ => ?_)
  have e : ((MvPolynomial.coeff d Q : k₂) : Ω) * ∏ i, z i ^ d i - (j (MvPolynomial.coeff d Q) : Ω) * ∏ i, (W i : Ω) ^ d i
      = (((MvPolynomial.coeff d Q : k₂) : Ω) - j (MvPolynomial.coeff d Q)) * ∏ i, z i ^ d i
        + (j (MvPolynomial.coeff d Q) : Ω) * (∏ i, z i ^ d i - ∏ i, (W i : Ω) ^ d i) := by ring
  simp only [] at e ⊢
  rw [e]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul, map_prod]
    simp only [map_pow, hz1, one_pow, Finset.prod_const_one, mul_one]
    exact hj _
  · rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (h1 _)) ?_
    exact valuation_prod_pow_sub_prod_pow_lt_one w _ _ (fun i => (hz1 i).le) (fun i => (hW1 i).le)
      (fun i => by rw [← neg_sub, Valuation.map_neg]; exact hzl i) _

end

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem rationalRank_eq_of_inValuationClosure (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) {κ1 : Subfield Ω} (l1 : IntermediateField κ1 Ω)
    (hcl : ThickLocalUniformization.InValuationClosure w (l1 : Set Ω)
      ((σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω) : Set Ω))
    (xn : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → Ω) (hxn : ∀ k, xn k ∈ l1) (hVI : Desingularization.MultiplicativelyIndependentValues w xn) :
    Desingularization.rationalRank (Desingularization.restrict w l1) = Desingularization.rationalRank (Desingularization.restrict w σ.l) := by
  set L := (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)
  have hsub : {m | ∃ x : Fin m → l1, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w l1) x} ⊆ {m | ∃ x : Fin m → L, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L) x} :=
    fun m ⟨x, hx⟩ => Desingularization.LogResolution.FFiniteRings.GroundFieldChange.exists_multiplicativelyIndependentValues_of_inValuationClosure w hcl x hx
  have hbdd := ExchangeFieldConditions.bddAbove_multiplicativelyIndependentValues_card σ.κ L (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.isRankOneFunctionFieldValuation_sup_adjoin w σ.κ σ.l σ.U σ.vff)
  have hL : Desingularization.rationalRank (Desingularization.restrict w L) = Desingularization.rationalRank (Desingularization.restrict w σ.l) := by rw [σ.rrU, σ.rr]
  have hmem : Desingularization.rationalRank (Desingularization.restrict w σ.l) ∈ {m | ∃ x : Fin m → l1, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w l1) x} :=
    ⟨fun k => ⟨xn k, hxn k⟩, (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff _).2 hVI⟩
  apply le_antisymm
  · rw [← hL]; exact csSup_le_csSup hbdd ⟨_, hmem⟩ hsub
  · exact le_csSup (hbdd.mono hsub) hmem

theorem residueTrdeg_eq_of_inValuationClosure (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) {κ1 : Subfield Ω} (l1 : IntermediateField κ1 Ω)
    (hcl : ThickLocalUniformization.InValuationClosure w (l1 : Set Ω)
      ((σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω) : Set Ω))
    (j : σ.κ →+* κ1) (hj : ∀ c : σ.κ, w ((c : Ω) - j c) < 1) (hκ1 : IsTriviallyValued w κ1)
    (g : Fin (Desingularization.residueTrdeg σ.κ (Desingularization.restrict w σ.l)) → Ω) (hg : ∀ k, g k ∈ l1)
    (hgI : Desingularization.AlgebraicIndependentResidues κ1 (Desingularization.restrict w l1) (fun k => (⟨g k, hg k⟩ : l1))) :
    Desingularization.residueTrdeg κ1 (Desingularization.restrict w l1) = Desingularization.residueTrdeg σ.κ (Desingularization.restrict w σ.l) := by
  set L := (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)
  have hsub := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.residueTrdeg_set_subset_of_inValuationClosure w j hj (valuation_le_one_of_isTriviallyValued hκ1) hcl
  have hbdd := ExchangeFieldConditions.bddAbove_algebraicIndependentResidues_card σ.κ L (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.isRankOneFunctionFieldValuation_sup_adjoin w σ.κ σ.l σ.U σ.vff)
  have hL : Desingularization.residueTrdeg σ.κ (Desingularization.restrict w L) = Desingularization.residueTrdeg σ.κ (Desingularization.restrict w σ.l) := by rw [σ.ddU, σ.dd]
  have hmem : Desingularization.residueTrdeg σ.κ (Desingularization.restrict w σ.l) ∈ {m | ∃ W : Fin m → l1, Desingularization.AlgebraicIndependentResidues κ1 (Desingularization.restrict w l1) W} :=
    ⟨_, hgI⟩
  apply le_antisymm
  · rw [← hL]; exact csSup_le_csSup hbdd ⟨_, hmem⟩ hsub
  · exact le_csSup (hbdd.mono hsub) hmem

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem algebraicIndependent_of_algebraicIndependentResidues_of_mem {k : Subfield Ω} {K : IntermediateField k Ω} {m : ℕ} (g : Fin m → Ω) (hg : ∀ i, g i ∈ K)
    (hW : Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w K) (fun i => (⟨g i, hg i⟩ : K))) : AlgebraicIndependent k g := by
  have h := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_restrict_iff _).1 hW
  have e : (fun i => (((⟨g i, hg i⟩ : K) : Ω))) = g := funext fun i => rfl
  rw [e] at h
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  have := h P hne
  rw [hP, map_zero] at this
  exact zero_ne_one this

theorem isTriviallyValued_of_subset_adicCompletion {R : Subring Ω} (hw : ∀ x : R, w (x : Ω) ≤ 1) {κS : Subfield Ω}
    (h : ∀ x ∈ κS, x ∈ adicCompletion w R) : IsTriviallyValued w κS := by
  intro a ha
  have h1 := AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w R hw (h a a.2)
  have h2 := AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w R hw (h _ (κS.inv_mem a.2))
  rw [map_inv₀] at h2
  have hpos : 0 < w (a : Ω) := lt_of_le_of_ne zero_le (fun h => ha ((map_eq_zero w).1 h.symm))
  exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)

theorem mem_baseField_of_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) {f : Ω} (hf : f ∈ S.ambientSubring) :
    f ∈ l := by
  obtain ⟨g, -, rfl⟩ := hf
  exact g.2

theorem inValuationClosure_adjoin_coeffField_params {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
    (Sp : CoordinateChart p w σ.κ σ.l) {κS κ1 : Subfield Ω} (hκ : κ1 ≤ κS) (hκS : ∀ x ∈ κS, x ∈ adicCompletion w Sp.ambientSubring)
    (xn : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → Ω)
    (hxnL : ∀ k, xn k ∈ (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)) :
    ThickLocalUniformization.InValuationClosure w ((IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪
      Set.range (fun i => ((Sp.y i : Sp.S) : Ω))) : IntermediateField κ1 Ω) : Set Ω)
      ((σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω) : Set Ω) := by
  set L := (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)
  let C := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.topologicalClosure w L.toSubfield
  have hLC : ∀ x ∈ L, x ∈ C := fun x hx ε hε => ⟨x, hx, by simpa using hε⟩
  have hlL : ∀ x ∈ σ.l, x ∈ L := fun x hx => (le_sup_left : σ.l ≤ L) hx
  have hκSC : ∀ x ∈ κS, x ∈ C := by
    intro x hx ε hε
    obtain ⟨r, -, hlim⟩ := hκS x hx
    obtain ⟨N, hN⟩ := hlim ε hε
    exact ⟨r N, hlL _ (mem_baseField_of_mem_ambientSubring Sp (r N).2), hN N le_rfl⟩
  have hκ1 : ∀ x : κ1, algebraMap κ1 Ω x ∈ C := fun x => hκSC _ (hκ x.2)
  have hle : IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪
      Set.range (fun i => ((Sp.y i : Sp.S) : Ω))) ≤ C.toIntermediateField hκ1 := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x ((hx | ⟨k, rfl⟩) | ⟨i, rfl⟩)
    · exact hκSC x hx
    · exact hLC _ (hxnL k)
    · exact hLC _ (hlL _ ((Sp.y i : Sp.S) : σ.l).2)
  intro a ha ε hε
  exact (hle ha) ε hε

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

section
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

theorem hasPDegree_unique {F : Type u} [Field F] [CharP F p] {a b : ℕ} (ha : PBasisAndFrobeniusFiniteness.HasPDegree p F a)
    (hb : PBasisAndFrobeniusFiniteness.HasPDegree p F b) : a = b :=
  (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite p F (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFiniteOfHasPDegree p F a ha)).2 a b ha hb

theorem algebraicIndependent_of_hasPDegree_add (K : Subfield Ω) {s m : ℕ} (hK : PBasisAndFrobeniusFiniteness.HasPDegree p K s) (z : Fin m → Ω)
    (hL : PBasisAndFrobeniusFiniteness.HasPDegree p (IntermediateField.adjoin K (Set.range z)) (s + m)) : AlgebraicIndependent K z := by
  classical
  set L := IntermediateField.adjoin K (Set.range z) with hLdef
  have hCK : CharP K p := ⟨fun n => by
    rw [← (algebraMap K Ω).injective.eq_iff, map_natCast, map_zero]; exact CharP.cast_eq_zero_iff Ω p n⟩
  have hCL : CharP L p := ⟨fun n => by
    rw [← (algebraMap L Ω).injective.eq_iff, map_natCast, map_zero]; exact CharP.cast_eq_zero_iff Ω p n⟩
  have hfg : L.FG := IntermediateField.fg_adjoin_of_finite (Set.finite_range z)
  haveI : Algebra.EssFiniteType K L := IntermediateField.essFiniteType_iff.2 hfg
  obtain ⟨D, hD⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 K L)
  have hPDegreeAddTrdeg := Desingularization.LogResolution.PBasisDegree.PDegree.pDegreeAddTrdeg p K L s D hK hD
  have hDm : D = m := by have := hasPDegree_unique hPDegreeAddTrdeg hL; omega
  let x : Fin m → L := fun i => ⟨z i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have hmap : (Algebra.adjoin K (Set.range x)).map L.val = Algebra.adjoin K (Set.range z) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
  have hlift : ∀ c ∈ Algebra.adjoin K (Set.range z), ∃ c' ∈ Algebra.adjoin K (Set.range x), ((c' : L) : Ω) = c := by
    intro c hc
    rw [← hmap] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact ⟨c', hc', rfl⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) L := by
    constructor
    intro f
    obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp f.2
    obtain ⟨a', ha', hae⟩ := hlift a ha
    obtain ⟨b', hb', hbe⟩ := hlift b hb
    by_cases hb0 : b = 0
    · have hf0 : f = 0 := by
        apply Subtype.ext; rw [hab, hb0, div_zero]; rfl
      rw [hf0]; exact isAlgebraic_zero
    · let A := Algebra.adjoin K (Set.range x)
      refine ⟨Polynomial.C (⟨b', hb'⟩ : A) * Polynomial.X - Polynomial.C (⟨a', ha'⟩ : A), ?_, ?_⟩
      · intro h0
        have h1 := congrArg (Polynomial.coeff · 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C, if_neg one_ne_zero, sub_zero, Polynomial.coeff_zero] at h1
        apply hb0
        rw [← hbe]
        have : (b' : L) = 0 := congrArg Subtype.val h1
        rw [this]; rfl
      · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
        apply Subtype.ext
        show ((b' : L) : Ω) * (f : Ω) - ((a' : L) : Ω) = 0
        rw [hae, hbe, hab]
        field_simp
        ring
  have hle : Cardinal.lift.{u} (Cardinal.mk (Fin m)) ≤ Cardinal.lift.{0} (Algebra.trdeg K L) := by
    rw [hD, hDm, Cardinal.mk_fin]; simp
  have hFS : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).2 (algebraMap K L).injective
  have hIsTrBasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K x hle
  have hx : AlgebraicIndependent K x := hIsTrBasis.1
  exact hx.map' (f := L.val) Subtype.val_injective

end

section
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem charP_subfield (K : Subfield Ω) : CharP K p := ⟨fun n => by
  rw [← (algebraMap K Ω).injective.eq_iff, map_natCast, map_zero]; exact CharP.cast_eq_zero_iff Ω p n⟩

theorem coe_pMonomial (K : Subfield Ω) {s : ℕ} (t : Fin s → K) (I : Fin s → Fin p) :
    ((PBasisAndFrobeniusFiniteness.pMonomial p t I : K) : Ω) = ∏ k, ((t k : K) : Ω) ^ (I k : ℕ) := by
  simp [PBasisAndFrobeniusFiniteness.pMonomial]

theorem exists_sub_lt_one_of_mem_adicCompletion {R : Subring Ω} {f : Ω} (hf : f ∈ adicCompletion w R) : ∃ r : R, w (f - r) < 1 := by
  obtain ⟨r, -, hr⟩ := hf
  obtain ⟨N, hN⟩ := hr 1 one_pos
  exact ⟨r N, hN N le_rfl⟩

theorem valuation_sum_mul_pow_sub_lt_one {ι : Type*} [Fintype ι] (m a b : ι → Ω) (hm : ∀ i, w (m i) ≤ 1) (hab : ∀ i, w (a i - b i) < 1) :
    w (∑ i, m i * a i ^ p - ∑ i, m i * b i ^ p) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w one_ne_zero (fun i _ => ?_)
  rw [← mul_sub, ← sub_pow_char, map_mul, map_pow]
  refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hm i)) ?_
  exact pow_lt_one₀ zero_le (hab i) hp.out.ne_zero

theorem isPBasis_residueCoord {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (κS : Subfield Ω)
    (hTV : IsTriviallyValued w κS) (hκS : ∀ x ∈ κS, x ∈ adicCompletion w S.ambientSubring) (hW : ∀ k, ((S.W k : S.S) : Ω) ∈ κS)
    (hres : ∀ f ∈ adicCompletion w S.ambientSubring, ∃ g ∈ κS, w (f - g) < 1) :
    PBasisAndFrobeniusFiniteness.IsPBasis p (fun k => (⟨((S.W k : S.S) : Ω), hW k⟩ : κS)) := by
  classical
  haveI := charP_subfield (p := p) κS
  obtain ⟨_, _, _, hle, _, _, _⟩ := S.regm
  have hS1 : ∀ x : S.S, w (((x : S.S) : l) : Ω) ≤ 1 := fun x => hle x
  have hW1 : ∀ k, w (((S.W k : S.S) : l) : Ω) ≤ 1 := fun k => hS1 _
  have hmon1 : ∀ I : Fin S.s → Fin p, w (∏ k, (((S.W k : S.S) : l) : Ω) ^ (I k : ℕ)) ≤ 1 := fun I => by
    rw [map_prod]; exact Finset.prod_le_one₀ (fun _ _ => zero_le) (fun k _ => by rw [map_pow]; exact pow_le_one₀ zero_le (hW1 k))
  have hK1 : ∀ x : κS, (x : Ω) ≠ 0 → w (x : Ω) = 1 := hTV
  have hzero : ∀ x : κS, w (x : Ω) < 1 → x = 0 := by
    intro x hx; by_contra h
    have := hK1 x (fun h' => h (Subtype.ext h'))
    rw [this] at hx; exact lt_irrefl _ hx
  intro f
  obtain ⟨r, hr⟩ := exists_sub_lt_one_of_mem_adicCompletion (hκS f f.2)
  obtain ⟨g, hgS, hg⟩ := Subalgebra.mem_map.1 r.2
  obtain ⟨aa, haa⟩ := S.resSpan ⟨g, hgS⟩
  have happ : ∀ I, ∃ b ∈ κS, w ((((aa I : S.S) : l) : Ω) - b) < 1 := fun I =>
    hres _ (AdicCompletionMembership.mem_adicCompletion_of_mem w S.ambientSubring (Subalgebra.mem_map.2 ⟨_, (aa I).2, rfl⟩))
  choose b hbS hbl using happ
  let bK : (Fin S.s → Fin p) → κS := fun I => ⟨b I, hbS I⟩
  have hsum : w ((f : Ω) - ∑ I, (∏ k, (((S.W k : S.S) : l) : Ω) ^ (I k : ℕ)) * b I ^ p) < 1 := by
    have e : (f : Ω) - ∑ I, (∏ k, (((S.W k : S.S) : l) : Ω) ^ (I k : ℕ)) * b I ^ p =
        ((f : Ω) - r) + (((r : Ω)) - ∑ I, (∏ k, (((S.W k : S.S) : l) : Ω) ^ (I k : ℕ)) * (((aa I : S.S) : l) : Ω) ^ p)
        + (∑ I, (∏ k, (((S.W k : S.S) : l) : Ω) ^ (I k : ℕ)) * (((aa I : S.S) : l) : Ω) ^ p -
          ∑ I, (∏ k, (((S.W k : S.S) : l) : Ω) ^ (I k : ℕ)) * b I ^ p) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt hr ?_)) (valuation_sum_mul_pow_sub_lt_one _ _ _ hmon1 hbl))
    have h2 : ((r : Ω)) = ((g : l) : Ω) := by rw [← hg]; rfl
    rw [h2]
    refine lt_of_eq_of_lt ?_ haa
    simp only [Desingularization.restrict, Valuation.comap_apply, IntermediateField.algebraMap_apply]
    push_cast
    rfl
  set t : Fin S.s → κS := fun k => (⟨((S.W k : S.S) : Ω), hW k⟩ : κS) with ht
  have hex : f = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * bK I ^ p := by
    apply Subtype.ext
    have h0 := hzero (f - ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * bK I ^ p) (by
      convert hsum using 2
      push_cast
      simp only [coe_pMonomial]
      rfl)
    rw [sub_eq_zero] at h0
    rw [h0]
  refine ⟨bK, hex, fun a' ha' => ?_⟩
  have hsame : ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * a' I ^ p = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * bK I ^ p := ha'.symm.trans hex
  set d : (Fin S.s → Fin p) → κS := fun I => a' I - bK I with hd
  have hd0 : ((∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * d I ^ p : κS) : Ω) = 0 := by
    have : ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * d I ^ p = 0 := by
      simp only [hd, sub_pow_char, mul_sub, Finset.sum_sub_distrib, hsame, sub_self]
    rw [this]; rfl
  have hex_e : ∀ I, ∃ e : S.S, (d I = 0 → e = 0) ∧ w (((d I : κS) : Ω) - (((e : S.S) : l) : Ω)) < 1 := by
    intro I
    by_cases h0 : d I = 0
    · exact ⟨0, fun _ => rfl, by rw [h0]; simp⟩
    · obtain ⟨r', hr'⟩ := exists_sub_lt_one_of_mem_adicCompletion (hκS _ (d I).2)
      obtain ⟨g', hg'S, hg'⟩ := Subalgebra.mem_map.1 r'.2
      refine ⟨⟨g', hg'S⟩, fun h => absurd h h0, ?_⟩
      have : (((⟨g', hg'S⟩ : S.S) : l) : Ω) = (r' : Ω) := by rw [← hg']; rfl
      rw [this]; exact hr'
  choose e he0 hel using hex_e
  funext I0
  by_contra hne
  have hdI0 : d I0 ≠ 0 := fun h => hne (sub_eq_zero.1 h)
  have hwd : w ((d I0 : κS) : Ω) = 1 := hK1 _ (fun h => hdI0 (Subtype.ext h))
  have hwe : Desingularization.restrict w l ((e I0 : S.S) : l) = 1 := by
    show w (((e I0 : S.S) : l) : Ω) = 1
    rw [← hwd]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hwd]; exact hel I0
  have h1 := S.resInd e ⟨I0, hwe⟩
  have h2 : w (∑ I, (∏ k, (((S.W k : S.S) : l) : Ω) ^ (I k : ℕ)) * (((e I : S.S) : l) : Ω) ^ p) < 1 := by
    have hsm := valuation_sum_mul_pow_sub_lt_one (w := w) _ (fun I => (((e I : S.S) : l) : Ω)) (fun I => ((d I : κS) : Ω)) hmon1
      (fun I => by rw [Valuation.map_sub_swap]; exact hel I)
    have hd0' : ∑ I, (∏ k, (((S.W k : S.S) : l) : Ω) ^ (I k : ℕ)) * ((d I : κS) : Ω) ^ p = 0 := by
      rw [← hd0]; push_cast; simp only [coe_pMonomial]; rfl
    rw [hd0', sub_zero] at hsm
    exact hsm
  have h3 : Desingularization.restrict w l (∑ I, (∏ k, ((S.W k : S.S) : l) ^ (I k : ℕ)) * ((e I : S.S) : l) ^ p) =
      w (∑ I, (∏ k, (((S.W k : S.S) : l) : Ω) ^ (I k : ℕ)) * (((e I : S.S) : l) : Ω) ^ p) := by
    simp only [Desingularization.restrict, Valuation.comap_apply, IntermediateField.algebraMap_apply]
    push_cast; rfl
  rw [h3] at h1
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem hasPDegree_numResidueCoords {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (κS : Subfield Ω)
    (hTV : IsTriviallyValued w κS) (hκS : ∀ x ∈ κS, x ∈ adicCompletion w S.ambientSubring) (hW : ∀ k, ((S.W k : S.S) : Ω) ∈ κS)
    (hres : ∀ f ∈ adicCompletion w S.ambientSubring, ∃ g ∈ κS, w (f - g) < 1) : PBasisAndFrobeniusFiniteness.HasPDegree p κS S.s :=
  ⟨_, isPBasis_residueCoord S κS hTV hκS hW hres⟩

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem exists_eq_sum_pMonomial_residueCoord_mul_pow {κ : Subfield Ω} {l : IntermediateField κ Ω} (Sp : CoordinateChart p w κ l) (κS : Subfield Ω)
    (hκS : ∀ x ∈ κS, x ∈ adicCompletion w Sp.ambientSubring) (hWMemKappaS : ∀ k, ((Sp.W k : Sp.S) : Ω) ∈ κS)
    (hres : ∀ f ∈ adicCompletion w Sp.ambientSubring, ∃ g ∈ κS, w (f - g) < 1) {x : Ω} (hx : x ∈ κS) :
    ∃ b : (Fin Sp.s → Fin p) → Ω, (∀ I, b I ∈ κS) ∧
      x = ∑ I, (∏ k, (((Sp.W k : Sp.S) : l) : Ω) ^ (I k : ℕ)) * b I ^ p := by
  have hS1 : ∀ g ∈ Sp.ambientSubring, w g ≤ 1 := fun g hg => Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart.valuation_le_one_of_mem_ambientSubring Sp hg
  have hK1 : ∀ y ∈ κS, w y ≤ 1 := fun y hy => ExchangeFieldConditions.valuation_le_one_of_mem_adicCompletion Sp.ambientSubring hS1 (hκS y hy)
  obtain ⟨r, -, hr⟩ := hκS x hx
  obtain ⟨N, hN⟩ := hr 1 one_pos
  have hxf := hN N le_rfl
  obtain ⟨f, hfS, hf⟩ := Subalgebra.mem_map.1 (r N).2
  obtain ⟨aa, haa⟩ := Sp.resSpan ⟨f, hfS⟩
  have haR : ∀ I, (((aa I : Sp.S) : l) : Ω) ∈ Sp.ambientSubring := fun I =>
    Subalgebra.mem_map.2 ⟨_, (aa I).2, rfl⟩
  have hb : ∀ I, ∃ g ∈ κS, w ((((aa I : Sp.S) : l) : Ω) - g) < 1 := fun I =>
    hres _ (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart.mem_adicCompletion_of_mem _ (haR I))
  choose b hbS hbl using hb
  refine ⟨b, hbS, ?_⟩
  have hWl : ∀ k, w ((((Sp.W k : Sp.S) : l) : Ω)) ≤ 1 := fun k =>
    hS1 _ (Subalgebra.mem_map.2 ⟨_, (Sp.W k).2, rfl⟩)
  set Y := x - ∑ I, (∏ k, (((Sp.W k : Sp.S) : l) : Ω) ^ (I k : ℕ)) * b I ^ p with hY
  have hYK : Y ∈ κS := sub_mem hx (sum_mem fun I _ => mul_mem (prod_mem fun k _ => pow_mem (hWMemKappaS k) _)
    (pow_mem (hbS I) _))
  have hf' : ((f : l) : Ω) = ((r N : Sp.ambientSubring) : Ω) := by rw [← hf]; rfl
  have haa' : w (((f : l) : Ω) - ∑ I, (∏ k, (((Sp.W k : Sp.S) : l) : Ω) ^ (I k : ℕ)) *
      (((aa I : Sp.S) : l) : Ω) ^ p) < 1 := by
    have := haa
    simp only [Desingularization.restrict, Valuation.comap_apply, IntermediateField.algebraMap_apply] at this
    push_cast at this
    exact this
  have e : Y = (x - ((r N : Sp.ambientSubring) : Ω)) +
      ((((f : l) : Ω) - ∑ I, (∏ k, (((Sp.W k : Sp.S) : l) : Ω) ^ (I k : ℕ)) *
        (((aa I : Sp.S) : l) : Ω) ^ p) +
      ∑ I, (∏ k, (((Sp.W k : Sp.S) : l) : Ω) ^ (I k : ℕ)) *
        ((((aa I : Sp.S) : l) : Ω) - b I) ^ p) := by
    rw [hY, hf']
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    ring
  have hlast : w (∑ I, (∏ k, (((Sp.W k : Sp.S) : l) : Ω) ^ (I k : ℕ)) *
      ((((aa I : Sp.S) : l) : Ω) - b I) ^ p) < 1 := by
    refine Valuation.map_sum_lt w one_ne_zero (fun I _ => ?_)
    rw [map_mul, map_prod, map_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (by positivity)
      (Finset.prod_le_one₀ (fun _ _ => by positivity) (fun k _ => by rw [map_pow]; exact pow_le_one₀ (by positivity) (hWl k)))) ?_
    exact pow_lt_one₀ (by positivity) (hbl I) hp.out.pos.ne'
  have hYlt : w Y < 1 := by
    rw [e]
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt hxf (lt_of_le_of_lt (w.map_add _ _) (max_lt haa' hlast)))
  have := NextFieldConditions.eq_zero_of_valuation_lt_one hK1 hYK hYlt
  rw [hY] at this
  exact sub_eq_zero.1 this

theorem exists_hasPDegree_adjoin_le_rationalRank_add {κ : Subfield Ω} {l : IntermediateField κ Ω} (Sp : CoordinateChart p w κ l) (κS κ1 : Subfield Ω)
    (l1 : IntermediateField κ1 Ω) (xn : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → Ω)
    (hκS : ∀ x ∈ κS, x ∈ adicCompletion w Sp.ambientSubring) (hWMemKappaS : ∀ k, ((Sp.W k : Sp.S) : Ω) ∈ κS)
    (hres : ∀ f ∈ adicCompletion w Sp.ambientSubring, ∃ g ∈ κS, w (f - g) < 1) (hκ1S : κ1 ≤ κS)
    (hl1 : (l1 : Set Ω) = (IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪
      Set.range (fun i => ((Sp.y i : Sp.S) : Ω))) : Set Ω)) :
    ∃ j0 ≤ Desingularization.rationalRank (Desingularization.restrict w l) + Sp.c + Sp.s, PBasisAndFrobeniusFiniteness.HasPDegree p l1.toSubfield j0 := by
  classical
  set L : Subfield Ω := l1.toSubfield with hL
  have hgen : ∀ x ∈ (κS : Set Ω) ∪ Set.range xn ∪ Set.range (fun i => ((Sp.y i : Sp.S) : Ω)), x ∈ L := by
    intro x hx
    show x ∈ (l1 : Set Ω)
    rw [hl1]; exact IntermediateField.subset_adjoin _ _ hx
  let g : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + Sp.c + Sp.s) → Ω :=
    Fin.append (Fin.append xn (fun i => ((Sp.y i : Sp.S) : Ω))) (fun k => (((Sp.W k : Sp.S) : l) : Ω))
  have hSL : ∀ x ∈ κS, x ∈ L := fun x hx => hgen x (Or.inl (Or.inl hx))
  have hxR : ∀ k, xn k ∈ Set.range g := fun k => ⟨Fin.castAdd _ (Fin.castAdd _ k), by simp [g]⟩
  have hyR : ∀ k, ((Sp.y k : Sp.S) : Ω) ∈ Set.range g := fun k => ⟨Fin.castAdd _ (Fin.natAdd _ k), by simp [g]⟩
  have hWR : ∀ k, (((Sp.W k : Sp.S) : l) : Ω) ∈ Set.range g := fun k => ⟨Fin.natAdd _ k, by simp [g]⟩
  have hRL : ∀ z ∈ Set.range g, z ∈ L := by
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun i' => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) i'
      · simp only [g, Fin.append_left]
        exact hgen _ (Or.inl (Or.inr ⟨k, rfl⟩))
      · simp only [g, Fin.append_left, Fin.append_right]
        exact hgen _ (Or.inr ⟨k, rfl⟩)
    · simp only [g, Fin.append_right]
      exact hSL _ (hWMemKappaS k)
  have hgL : ∀ i, g i ∈ L := fun i => hRL _ ⟨i, rfl⟩
  have hκS' : ∀ y ∈ κS, y ∈ IntermediateField.adjoin (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan.frobeniusImage p L) (Set.range g) := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := exists_eq_sum_pMonomial_residueCoord_mul_pow Sp κS hκS hWMemKappaS hres hy
    refine sum_mem fun I _ => mul_mem (prod_mem fun k _ => pow_mem (IntermediateField.subset_adjoin _ _ (hWR k)) _) ?_
    exact IntermediateField.algebraMap_mem _ (⟨b I ^ p, pow_mem_frobeniusImage (hSL _ (hb I))⟩ : Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan.frobeniusImage p L)
  have hLA : ∀ x ∈ L, x ∈ IntermediateField.adjoin (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan.frobeniusImage p L) (Set.range g) := by
    intro x hx
    have hx' : x ∈ (l1 : Set Ω) := hx
    rw [hl1, coe_adjoin_eq_closure_union] at hx'
    refine (Subfield.closure_le (t := (IntermediateField.adjoin (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan.frobeniusImage p L) (Set.range g)).toSubfield)).2 ?_ hx'
    rintro y (hy | ((hy | ⟨k, rfl⟩) | ⟨k, rfl⟩))
    · exact hκS' y (hκ1S hy)
    · exact hκS' y hy
    · exact IntermediateField.subset_adjoin _ _ (hxR k)
    · exact IntermediateField.subset_adjoin _ _ (hyR k)
  exact exists_hasPDegree_le_of_span L g hgL (fun f hf => mem_span_pMonomial_of_mem_adjoin (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan.frobeniusImage p L) g (fun i => pow_mem_frobeniusImage (hgL i)) f (hLA f hf))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

noncomputable def nearbyRingEquiv {k k' : Subfield Ω} (hk : IsTriviallyValued w k) (hk' : IsTriviallyValued w k')
    (h : ∀ a ∈ k, ∃ b ∈ k', w (a - b) < 1) (h' : ∀ b ∈ k', ∃ a ∈ k, w (a - b) < 1) : k ≃+* k' :=
  RingEquiv.ofBijective (nearbyRingHom hk hk' h) ⟨(nearbyRingHom hk hk' h).injective, fun b => by
    obtain ⟨a, ha, hab⟩ := h' b b.2
    refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
    exact eq_of_valuation_sub_lt_one hk' (nearbyRingHom hk hk' h ⟨a, ha⟩).2 b.2 (valuation_sub_nearbyRingHom_lt_one hk hk' h ⟨a, ha⟩) hab⟩

theorem mem_of_mem_algebra_adjoin_of_subset {A : Subfield Ω} (κS : Subfield Ω) (hκ : ∀ x ∈ κS, x ∈ A) (s : Set Ω) (hs : s ⊆ A)
    {g : Ω} (hg : g ∈ Algebra.adjoin κS s) : g ∈ A := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact hs hx
  | algebraMap r => exact hκ _ r.2
  | add x y _ _ hx hy => exact A.add_mem hx hy
  | mul x y _ _ hx hy => exact A.mul_mem hx hy

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem isRankOneFunctionFieldValuation_isThick_trdeg_hasPDegree (hΩ : ThickLocalUniformization.IsCompleteValuation w) (hK : ∃ F : Subfield Ω, (F : Set Ω) = K₀)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (Sp : CoordinateChart p w σ.κ σ.l) (c ζ : Ω) (xn : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → Ω)
    (κS κ1 : Subfield Ω) (l1 : IntermediateField κ1 Ω) (G : Finset Ω)
    (hcl : c ∈ σ.l) (hζL : ζ ∈ (σ.l ⊔ σ.κ⟮σ.U⟯ : IntermediateField σ.κ Ω))
    (hxI : Desingularization.MultiplicativelyIndependentValues w xn) (hxlt : ∀ k, w (xn k) < 1)
    (hxnL : ∀ k, xn k ∈ (σ.l ⊔ σ.κ⟮σ.U⟯ : IntermediateField σ.κ Ω))
    (hbd : ∀ i, ∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ) (B : ℕ), Sp.boundary p w i = (∏ k, xn k ^ A k) * ζ ^ B)
    (hU : ∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ) (B : ℕ), σ.U - c = (∏ k, xn k ^ A k) * ζ ^ B)
    (hκS : ∀ x ∈ κS, x ∈ adicCompletion w Sp.ambientSubring) (hWMemKappaS : ∀ k, ((Sp.W k : Sp.S) : Ω) ∈ κS)
    (hres : ∀ f ∈ adicCompletion w Sp.ambientSubring, ∃ g ∈ κS, w (f - g) < 1)
    (hκ1S : κ1 ≤ κS) (htv1 : IsTriviallyValued w κ1) (hg1 : ∀ a ∈ σ.κ, ∃ b ∈ κ1, w (a - b) < 1)
    (hg2 : ∀ b ∈ κ1, ∃ a ∈ σ.κ, w (a - b) < 1)
    (hG : (κS : Set Ω) = (IntermediateField.adjoin κ1 (G : Set Ω) : Set Ω))
    (hl1 : (l1 : Set Ω) = (IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪
      Set.range (fun i => ((Sp.y i : Sp.S) : Ω))) : Set Ω))
    (hApproxByAdjoin : ∀ f ∈ adicCompletion w Sp.ambientSubring, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ Algebra.adjoin κS (Set.range (Sp.boundary p w) ∪
      Set.range (fun i => ((Sp.y i : Sp.S) : Ω))), w (f - g) < ε) :
    Desingularization.IsRankOneFunctionFieldValuation κ1 (Desingularization.restrict w l1) ∧ ThickLocalUniformization.IsThick p (Desingularization.restrict w l1) ∧ Algebra.trdeg κ1 l1 + 1 = (n₀ : Cardinal) ∧
      PBasisAndFrobeniusFiniteness.HasPDegree p l1.toSubfield (Desingularization.rationalRank (Desingularization.restrict w σ.l) + Sp.c + Sp.s) := by
  classical
  obtain ⟨K0, hK0⟩ := hK
  set F := valuationClosure w K0 with hFdef
  set M : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯ with hM
  set y : Fin Sp.c → Ω := fun i => ((Sp.y i : Sp.S) : Ω) with hy
  set L : Subfield Ω := l1.toSubfield with hL
  have hmemF : ∀ x : Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ K₀, w (x - c) < ε) → x ∈ F := fun x hx =>
    (mem_valuationClosure w).2 fun ε hε => by
      obtain ⟨c, hc, h⟩ := hx ε hε
      exact ⟨c, by rw [← SetLike.mem_coe, hK0]; exact hc, h⟩
  have hlF : ∀ x ∈ σ.l, x ∈ F := fun x hx => hmemF x fun ε hε => σ.inF x hx ε hε
  have hUF : σ.U ∈ F := hmemF _ σ.Uin
  have hκF : ∀ x : σ.κ, algebraMap σ.κ Ω x ∈ F := fun x => hlF _ (σ.l.algebraMap_mem x)
  have hMSubF : ∀ x ∈ M, x ∈ F := by
    have : M ≤ F.toIntermediateField hκF := sup_le (fun x hx => hlF x hx)
      (IntermediateField.adjoin_simple_le_iff.2 hUF)
    exact fun x hx => this hx
  have hhat : adicCompletion w Sp.ambientSubring ⊆ F :=
    ExchangeFieldConditions.adicCompletion_subset_valuationClosure K0 Sp.ambientSubring (fun g hg => hlF g (ExchangeFieldConditions.mem_of_mem_ambientSubring Sp hg))
  have hgen : ∀ x ∈ (κS : Set Ω) ∪ Set.range xn ∪ Set.range y, x ∈ l1 := by
    intro x hx
    rw [← SetLike.mem_coe, hl1]; exact IntermediateField.subset_adjoin _ _ hx
  have hκ1F : ∀ x : κ1, algebraMap κ1 Ω x ∈ F := fun x => hhat (hκS _ (hκ1S x.2))
  have hl1F : ∀ x ∈ l1, x ∈ F := by
    have : IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪ Set.range y) ≤ F.toIntermediateField hκ1F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x ((hx | ⟨k, rfl⟩) | ⟨i, rfl⟩)
      · exact hhat (hκS x hx)
      · exact hMSubF _ (hxnL k)
      · exact hlF _ ((Sp.y i : Sp.S) : σ.l).2
    intro x hx
    have hx' : x ∈ (l1 : Set Ω) := hx
    rw [hl1] at hx'
    exact this hx'
  have hζF : ζ ∈ F := hMSubF _ hζL
  set LL : IntermediateField κ1 Ω := l1 ⊔ κ1⟮ζ⟯ with hLL
  have hl1LL : ∀ x ∈ l1, x ∈ LL := fun x hx => (le_sup_left : l1 ≤ LL) hx
  have hζLL : ζ ∈ LL := (le_sup_right : κ1⟮ζ⟯ ≤ LL) (IntermediateField.mem_adjoin_simple_self _ _)
  have hxLL : ∀ k, xn k ∈ LL := fun k => hl1LL _ (hgen _ (Or.inl (Or.inr ⟨k, rfl⟩)))
  have hyLL : ∀ i, y i ∈ LL := fun i => hl1LL _ (hgen _ (Or.inr ⟨i, rfl⟩))
  have hbdLL : ∀ i, Sp.boundary p w i ∈ LL := fun i => by
    obtain ⟨A, B, h⟩ := hbd i
    rw [h]; exact mul_mem (prod_mem fun k _ => pow_mem (hxLL k) _) (pow_mem hζLL _)
  have hpolyLL : ∀ g ∈ Algebra.adjoin κS (Set.range (Sp.boundary p w) ∪ Set.range y), g ∈ LL.toSubfield := by
    intro g hg
    refine mem_of_mem_algebra_adjoin_of_subset κS (fun x hx => hl1LL _ (hgen _ (Or.inl (Or.inl hx)))) _ ?_ hg
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hbdLL i
    · exact hyLL i
  have hringLL : ∀ g ∈ Sp.ambientSubring, g ∈ valuationClosure w LL.toSubfield := by
    intro g hg
    refine (mem_valuationClosure w).2 fun ε hε => ?_
    obtain ⟨q, hq, hgq⟩ := hApproxByAdjoin g (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart.mem_adicCompletion_of_mem _ hg) ε hε
    exact ⟨q, hpolyLL q hq, hgq⟩
  have hTay : ∀ x ∈ σ.l, x ∈ valuationClosure w LL.toSubfield := by
    intro x hx
    obtain ⟨_, _, hfr, -⟩ := Sp.regm
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Sp.S) (⟨x, hx⟩ : σ.l)
    have e : x = (((a : Sp.S) : σ.l) : Ω) / (((b : Sp.S) : σ.l) : Ω) := by
      have := congrArg (fun z : σ.l => (z : Ω)) hab
      simp only [IntermediateField.coe_div] at this
      exact this.symm
    rw [e]
    exact div_mem (hringLL _ (Subalgebra.mem_map.2 ⟨_, a.2, rfl⟩)) (hringLL _ (Subalgebra.mem_map.2 ⟨_, b.2, rfl⟩))
  have hULL : σ.U ∈ valuationClosure w LL.toSubfield := by
    obtain ⟨A, B, hUc⟩ := hU
    have e : σ.U = c + (∏ k, xn k ^ A k) * ζ ^ B := by rw [← hUc]; ring
    rw [e]
    exact add_mem (hTay c hcl) (le_valuationClosure w _ (mul_mem (prod_mem fun k _ => pow_mem (hxLL k) _) (pow_mem hζLL _)))
  have hκLL : ∀ x : σ.κ, algebraMap σ.κ Ω x ∈ valuationClosure w LL.toSubfield := fun x =>
    hTay _ (IntermediateField.algebraMap_mem σ.l x)
  have hMLL : ∀ x ∈ M, x ∈ valuationClosure w LL.toSubfield := by
    have : M ≤ (valuationClosure w LL.toSubfield).toIntermediateField hκLL :=
      sup_le (fun x hx => hTay x hx) (IntermediateField.adjoin_simple_le_iff.2 hULL)
    exact fun x hx => this hx
  have hMemValuationClosure : ∀ x ∈ K0, x ∈ valuationClosure w M.toSubfield := fun x hx => by
    have hx' : x ∈ K₀ := by rw [← hK0]; exact hx
    exact (mem_valuationClosure w).2 (σ.dense x hx')
  have hFLL : ∀ x ∈ F, x ∈ valuationClosure w LL.toSubfield := fun x hx =>
    ExchangeFieldConditions.mem_valuationClosure_trans M.toSubfield LL.toSubfield hMLL x (ExchangeFieldConditions.mem_valuationClosure_trans K0 M.toSubfield hMemValuationClosure x hx)
  have hfl : Algebra.EssFiniteType σ.κ σ.l := σ.vff.1
  obtain ⟨e, he⟩ := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p σ.κ σ.ffin).1
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat σ.l
  have hlp : PBasisAndFrobeniusFiniteness.HasPDegree p σ.l (e + d) := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p σ.κ σ.l e d he hd
  have hN := NextFieldConditions.rationalRank_add_numParams_add_numResidueCoords_le σ Sp hlp
  have hn : PBasisAndFrobeniusFiniteness.HasPDegree p F (e + d + 1) := NextFieldConditions.hasPDegree_valuationClosure_add_trdeg hΩ K0 hK0 σ he hd
  obtain ⟨j0, hj0, hm⟩ := exists_hasPDegree_adjoin_le_rationalRank_add Sp κS κ1 l1 xn hκS hWMemKappaS hres hκ1S hl1
  set C : Subfield Ω := Subfield.closure ((L : Set Ω) ∪ {ζ}) with hCdef
  have hkC : ∀ x : κ1, algebraMap κ1 Ω x ∈ C := fun x =>
    Subfield.subset_closure (Or.inl (IntermediateField.algebraMap_mem _ x))
  have hLC : LL ≤ C.toIntermediateField hkC :=
    sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
      (IntermediateField.adjoin_simple_le_iff.2 (Subfield.subset_closure (Or.inr rfl)))
  have hCL : C = LL.toSubfield := by
    refine le_antisymm ?_ (fun x hx => hLC hx)
    rw [hCdef, Subfield.closure_le]
    rintro x (hx | hx)
    · exact hl1LL x hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact hζLL
  have hdense : ThickLocalUniformization.InValuationClosure w ((valuationClosure w F : Subfield Ω) : Set Ω) (C : Set Ω) := fun x hx =>
    (mem_valuationClosure w).1 (ExchangeFieldConditions.mem_valuationClosure_trans F C (fun z hz => by rw [hCL]; exact hFLL z hz) x hx)
  have hLF : L ≤ valuationClosure w F := fun x hx => le_valuationClosure w F (hl1F x hx)
  have hFF : F = valuationClosure w F := le_antisymm (le_valuationClosure w F) (valuationClosure_le w F F (fun x hx => hx) (isClosedForValuation_valuationClosure w K0))
  have hn' : PBasisAndFrobeniusFiniteness.HasPDegree p (valuationClosure w F) (e + d + 1) := hFF ▸ hn
  have hb := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.pDegreeEqAndTranscendentalOfDense_of_prime p Ω w hΩ L (valuationClosure w F) ζ (e + d + 1) j0 hLF (le_valuationClosure w F hζF)
    (isClosedForValuation_valuationClosure w F) hdense hn' hm (by omega)
  have hc := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.thickOfDenseAdjoin_of_prime p Ω w hΩ L (valuationClosure w F) ζ (e + d + 1) j0 hLF (le_valuationClosure w F hζF)
    (isClosedForValuation_valuationClosure w F) hdense hn' hm hb.1
  have hj0e : j0 = Desingularization.rationalRank (Desingularization.restrict w σ.l) + Sp.c + Sp.s := by omega
  have hSL : ∀ x ∈ κS, x ∈ l1 := fun x hx => hgen _ (Or.inl (Or.inl hx))
  have hxL : ∀ k, xn k ∈ l1 := fun k => hgen _ (Or.inl (Or.inr ⟨k, rfl⟩))
  have hyL : ∀ i, y i ∈ l1 := fun i => hgen _ (Or.inr ⟨i, rfl⟩)
  have hvff : Desingularization.IsRankOneFunctionFieldValuation κ1 (Desingularization.restrict w l1) := by
    set s : Finset Ω := G ∪ Finset.univ.image xn ∪ Finset.univ.image y with hs
    refine ⟨?_, ?_, ?_⟩
    · refine IntermediateField.essFiniteType_iff.2 ⟨s, le_antisymm ?_ ?_⟩
      · rw [IntermediateField.adjoin_le_iff]
        intro x hx
        simp only [hs, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_union,
          Finset.mem_coe, Set.mem_range] at hx
        rcases hx with (hx | ⟨k, rfl⟩) | ⟨i, rfl⟩
        · apply hSL
          have : x ∈ (κS : Set Ω) := by rw [hG]; exact IntermediateField.subset_adjoin _ _ hx
          exact this
        · exact hxL k
        · exact hyL i
      · intro x hx
        have hx' : x ∈ (l1 : Set Ω) := hx
        rw [hl1] at hx'
        revert hx'
        refine fun hx' => (IntermediateField.adjoin_le_iff.2 ?_) hx'
        rintro x ((hx | ⟨k, rfl⟩) | ⟨i, rfl⟩)
        · have hx' : x ∈ (κS : Set Ω) := hx
          rw [hG, coe_adjoin_eq_closure_union] at hx'
          refine (Subfield.closure_le (t := (IntermediateField.adjoin κ1 (s : Set Ω)).toSubfield)).2
            (Set.union_subset ?_ ?_) hx'
          · intro z hz
            exact IntermediateField.algebraMap_mem (IntermediateField.adjoin κ1 (s : Set Ω)) (⟨z, hz⟩ : κ1)
          · intro z hz
            apply IntermediateField.subset_adjoin
            simp [hs, hz]
        · apply IntermediateField.subset_adjoin
          simp [hs]
        · apply IntermediateField.subset_adjoin
          simp [hs]
    · intro c hc
      show w (c : Ω) = 1
      exact htv1 c (fun h => hc (Subtype.ext h))
    · have hr := NextFieldConditions.rationalRank_pos σ.l σ.vff
      refine ⟨⟨xn ⟨0, hr⟩, hxL _⟩, ?_, ?_⟩
      · show w (xn ⟨0, hr⟩) ≠ 0
        exact (Valuation.ne_zero_iff w).2 (hxI.1 _)
      · show w (xn ⟨0, hr⟩) ≠ 1
        exact (hxlt _).ne
  have htr : Algebra.trdeg κ1 l1 + 1 = (n₀ : Cardinal) := by
    have : Algebra.EssFiniteType κ1 l1 := hvff.1
    have : CharP κ1 p := κ1.subtype.charP κ1.subtype.injective p
    have : CharP l1 p := (algebraMap l1 Ω).charP (algebraMap l1 Ω).injective p
    let φ : σ.κ ≃+* κ1 := nearbyRingEquiv σ.triv htv1 hg1 (fun b hb => by
      obtain ⟨a, ha, h⟩ := hg2 b hb
      exact ⟨a, ha, h⟩)
    have hke : PBasisAndFrobeniusFiniteness.HasPDegree p κ1 e := AbsoluteCoordinatePBasis.hasPDegree_of_ringEquiv φ he
    obtain ⟨d', hd'⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat l1
    have h1 : PBasisAndFrobeniusFiniteness.HasPDegree p l1 (e + d') := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p _ _ e d' hke hd'
    have hm2 : j0 = e + d := by omega
    have h2 : PBasisAndFrobeniusFiniteness.HasPDegree p l1 (e + d) := hm2 ▸ hm
    have heq := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p l1 (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.frobeniusFiniteOfHasPDegree p _ _ h1)).2 _ _ h1 h2
    have hdd : d' = d := by omega
    rw [hd', hdd]
    have htr := σ.trdeg
    rw [hd] at htr
    exact htr
  exact ⟨hvff, hc.1, htr, hj0e ▸ hm⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem toSubfield_eq_adjoin_append (κS κ1 : Subfield Ω) (l1 : IntermediateField κ1 Ω) (hκ1S : κ1 ≤ κS) {r c : ℕ}
    (xn : Fin r → Ω) (y : Fin c → Ω)
    (hl1 : (l1 : Set Ω) = (IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪ Set.range y) : Set Ω)) :
    l1.toSubfield = (IntermediateField.adjoin κS (Set.range (Fin.append xn y))).toSubfield := by
  apply SetLike.coe_injective
  show (l1 : Set Ω) = ((IntermediateField.adjoin κS (Set.range (Fin.append xn y)) : IntermediateField κS Ω) : Set Ω)
  rw [hl1, coe_adjoin_eq_closure_union, coe_adjoin_eq_closure_union]
  have hr : Set.range (Fin.append xn y) = Set.range xn ∪ Set.range y := by
    ext f; constructor
    · rintro ⟨j, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left]; exact Or.inl ⟨i, rfl⟩
      · rw [Fin.append_right]; exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Fin.castAdd c i, by rw [Fin.append_left]⟩
      · exact ⟨Fin.natAdd _ i, by rw [Fin.append_right]⟩
  rw [hr]
  congr 1
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro x (hx | ((hx | hx) | hx))
    · exact Subfield.subset_closure (Or.inl (hκ1S hx))
    · exact Subfield.subset_closure (Or.inl hx)
    · exact Subfield.subset_closure (Or.inr (Or.inl hx))
    · exact Subfield.subset_closure (Or.inr (Or.inr hx))
  · rw [Subfield.closure_le]
    rintro x (hx | hx | hx)
    · exact Subfield.subset_closure (Or.inr (Or.inl (Or.inl hx)))
    · exact Subfield.subset_closure (Or.inr (Or.inl (Or.inr hx)))
    · exact Subfield.subset_closure (Or.inr (Or.inr hx))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ChartCompletionApproxByPolynomials : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → IsTriviallyValued w κ → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) →
    ThickLocalUniformization.IsThick p (Desingularization.restrict w l) →
  ∀ (S : CoordinateChart p w κ l) (κS : Subfield Ω), (∀ x ∈ κS, x ∈ adicCompletion w S.ambientSubring) →
    (∀ f ∈ adicCompletion w S.ambientSubring, ∃ g ∈ κS, w (f - g) < 1) →
    ∀ f ∈ adicCompletion w S.ambientSubring, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ Algebra.adjoin κS (Set.range (S.boundary p w) ∪
      Set.range (fun i => ((S.y i : S.S) : Ω))), w (f - g) < ε

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime]

theorem chartCompletionApproxByPolynomials : ChartCompletionApproxByPolynomials.{u} p := by
  intro Ω _ _ _ w hc κ l hFF _ hvff hth S κS hκS happ f hf ε hε
  exact exists_mem_adjoin_lt_of_mem_adicCompletion hc hFF hvff hth S κS hκS happ f hf ε hε

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
