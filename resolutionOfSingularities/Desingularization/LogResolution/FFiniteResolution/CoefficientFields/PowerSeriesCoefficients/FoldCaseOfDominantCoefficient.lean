import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StepListRecords
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.DominantCoefficient
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TwistedCaseAbsoluteCoordinates
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.LaurentMonomialsPerronTransform
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.WeierstrassPreparationDivision
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseDerivationChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartRingEquiv
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.BoundedHigherDerivation
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.NewtonUniqueRootOnDisc
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationSummation
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RefinedChartWithMonomials
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExpansionInPowers
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldedNextChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.DominantCoefficientInCompletion
open scoped NNReal IntermediateField
open Polynomial

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.DominantCoeffExpansion
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem exists_mem_valuation_zeta_pow_sub_lt_one {κ : Subfield Ω} {l : IntermediateField κ Ω} (Sp : CoordinateChart p w κ l) (U c a ζ : Ω) (j e : ℕ)
    (ν : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℤ) (hq : w (U ^ p ^ j - a) < w (U - c) ^ p ^ j) (he : ∃ i : ℕ, e = p ^ i)
    (hζ : ζ = (U - c) ^ e / ∏ i, Sp.boundary p w i ^ ν i) (hζ1 : w ζ = 1) (hmono : IsMonomialInChart p w Sp (a - c ^ p ^ j)) :
    ∃ g ∈ Sp.ambientSubring, w (ζ ^ p ^ j - g) < 1 := by
  obtain ⟨gl, hgl, u, m, hm⟩ := hmono
  obtain ⟨i, rfl⟩ := he
  set q := p ^ j with hqdef
  set g : Ω := (((u : Sp.S) : l) : Ω) with hgdef
  have hgR : g ∈ Sp.ambientSubring := ⟨((u : Sp.S) : l), (u : Sp.S).2, rfl⟩
  have hg1 : w g = 1 := restrict_localization_unit_eq_one Sp u
  have ha0 : a - c ^ q = g * ∏ k, Sp.boundary p w k ^ m k := by
    rw [← hgl, hm]
    push_cast
    rfl
  have hxt : ∀ (t : ℕ) (z : ℤ) (x : Ω), x ^ ((t : ℤ) * z) = (x ^ z) ^ t := fun t z x => by
    rw [mul_comm, zpow_mul, zpow_natCast]
  have hζ' : ζ ^ q = (U - c) ^ (p ^ i * q) / ∏ k, Sp.boundary p w k ^ ((q : ℤ) * ν k) := by
    rw [hζ, div_pow, ← pow_mul, Finset.prod_congr rfl fun k _ => hxt q (ν k) _, Finset.prod_pow]
  have hζ1' : w (ζ ^ q) = 1 := by rw [map_pow, hζ1, one_pow]
  have hdiff : ((U - c) ^ q) ^ p ^ i - (a - c ^ q) ^ p ^ i = (U ^ q - a) ^ p ^ i := by
    rw [← sub_pow_char_pow, sub_pow_char_pow (U) c]; congr 1; ring
  have hsmall : w ((U - c) ^ (p ^ i * q * 1) - (a - c ^ q) ^ p ^ i) < w ((U - c) ^ (p ^ i * q * 1)) := by
    have e1 : (U - c) ^ (p ^ i * q * 1) = ((U - c) ^ q) ^ p ^ i := by rw [mul_one, mul_comm, pow_mul]
    rw [e1, hdiff, map_pow, map_pow, map_pow]
    exact pow_lt_pow_left₀ hq zero_le (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have ha' : (a - c ^ q) ^ p ^ i = g ^ p ^ i * ∏ k, Sp.boundary p w k ^ ((p ^ i : ℕ) * m k : ℤ) := by
    rw [ha0, mul_pow, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun k _ => (hxt _ _ _).symm
  have hg' : w (g ^ p ^ i) = 1 := by rw [map_pow, hg1, one_pow]
  have h := valuation_pow_sub_unit_lt_one_of_monomial_approx (Sp.boundary p w) (multiplicativelyIndependentValues_boundary Sp) (U - c) ((a - c ^ q) ^ p ^ i) (ζ ^ q) (g ^ p ^ i) (p ^ i * q) 1
    (fun k => (q : ℤ) * ν k) (fun k => ((p ^ i : ℕ) : ℤ) * m k) hζ' hζ1' hsmall ha' hg'
  rw [pow_one] at h
  exact ⟨g ^ p ^ i, Subring.pow_mem _ hgR _, h⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.DominantCoeffExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.DominantCoeffExpansion
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

omit [Fact p.Prime] [CharP Ω p] in
theorem tendsto_valuation_of_valuationHasSum {a : ℕ → Ω} {s : Ω} (h : ValuationHasSum w a s) :
    Filter.Tendsto (fun k => w (a k)) Filter.atTop (nhds 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb => absurd hb (not_lt_zero (a := b)), fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h ε hε
  refine Filter.eventually_atTop.2 ⟨N, fun k hk => ?_⟩
  have e : a k = (s - ∑ i ∈ Finset.range k, a i) - (s - ∑ i ∈ Finset.range (k + 1), a i) := by
    rw [Finset.sum_range_succ]; ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans_lt (max_lt (hN k hk) (hN (k + 1) (by omega)))

theorem exists_weierstrassExpansion_of_dominantCoeff [IsAlgClosed Ω] (hc : ThickLocalUniformization.IsCompleteValuation w) {κ : Subfield Ω} {l : IntermediateField κ Ω}
    (hffin : ThickLocalUniformization.IsFFinite κ p) (hV : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l)) (hT : ThickLocalUniformization.IsThick p (Desingularization.restrict w l)) (S : CoordinateChart p w κ l)
    (Ψ : ℕ → Ω) (hT0 : Filter.Tendsto (fun k => w (Ψ k)) Filter.atTop (nhds 0)) (m : ℕ) (hm0 : Ψ m ≠ 0)
    (hdiv : ∀ k, ∃ g ∈ adicCompletion w S.ambientSubring, Ψ k = g * Ψ m) (a1 : Ω) (ha1 : a1 ∈ S.ambientSubring) (j1 : ℕ) :
    ∃ (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω),
      (∀ i, uu i ∈ adicCompletion w S.ambientSubring) ∧ w (uu 0) = 1 ∧ (∀ i, 1 ≤ i → w (uu i) < 1) ∧
      Filter.Tendsto (fun i => w (uu i)) Filter.atTop (nhds 0) ∧
      (∀ k i, (Pk k).coeff i ∈ adicCompletion w S.ambientSubring) ∧ (∀ k, (Pk k).natDegree < p ^ j1) ∧
      (∀ k, K < k → Pk k = 0) ∧ (Pk K).Monic ∧
      (∀ z : Ω, w z ≤ 1 → ∃ sU : Ω, ValuationHasSum w (fun i => uu i * z ^ i) sU ∧
        ValuationHasSum w (fun i => Ψ i * z ^ i)
          (Ψ m * sU * ∑ k ∈ Finset.range (K + 1), (Pk k).eval z * (z ^ p ^ j1 - a1) ^ k)) := by
  obtain ⟨hL, hN, hprop, hinj0⟩ := chartRingLocalNoetherianAdicFiner p Ω w hc κ l hffin hV hT S
    (chartCoordsArePBasis p Ω w κ l hffin hV S)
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
  let g : ℕ → Ω := fun k => Ψ k / Ψ m
  have hgA : ∀ k, g k ∈ A := fun k => by
    obtain ⟨g', hg', he⟩ := hdiv k
    show Ψ k / Ψ m ∈ adicCompletion w S.ambientSubring
    rw [he, mul_div_assoc, div_self hm0, mul_one]; exact hg'
  have hgT : Filter.Tendsto (fun k => w (g k)) Filter.atTop (nhds 0) := by
    have := hT0.div_const (w (Ψ m))
    simp only [zero_div] at this
    refine this.congr fun k => ?_
    simp only [g, map_div₀]
  have hg1 : ∃ k, w (g k) = 1 := ⟨m, by simp [g, div_self hm0]⟩
  obtain ⟨uu, PiA, huA, hu0, hu1, huT, hPim, hid⟩ := tate_weierstrass_preparation Ω w hc A hAle hAinv hAcl g hgA hgT hg1
  have ha1A : a1 ∈ A := AdicCompletionMembership.mem_adicCompletion_of_mem w S.ambientSubring ha1
  have hq : p ^ j1 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  let GA : Polynomial A := X ^ p ^ j1 - C ⟨a1, ha1A⟩
  have hGm : GA.Monic := monic_X_pow_sub_C _ hq
  have hGd : GA.natDegree = p ^ j1 := natDegree_X_pow_sub_C _
  obtain ⟨K, PkA, hd, hz, hKm, hsum⟩ :=
    AdicExpansion.exists_adicExpansion_of_monic GA hGm (by rw [hGd]; exact Nat.one_le_iff_ne_zero.2 hq) _ PiA rfl hPim
  refine ⟨uu, K, fun k => (PkA k).map A.subtype, huA, hu0, hu1, huT, ?_, ?_, ?_, hKm.map _, ?_⟩
  · intro k i; rw [coeff_map]; exact ((PkA k).coeff i).2
  · intro k; exact natDegree_map_le.trans_lt (hGd ▸ hd k)
  · intro k hk; simp only [hz k hk, Polynomial.map_zero]
  · intro z hz1
    obtain ⟨sU, hsU, hgz⟩ := hid z hz1
    refine ⟨sU, hsU, ?_⟩
    have hPi : (PiA.map A.subtype).eval z = ∑ k ∈ Finset.range (K + 1),
        ((PkA k).map A.subtype).eval z * (z ^ p ^ j1 - a1) ^ k := by
      conv_lhs => rw [hsum]
      rw [Polynomial.map_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [GA, Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow]
    have h := AdicExpansion.valuationHasSum_mul_left w (Ψ m) hgz
    rw [hPi] at h
    refine AdicExpansion.valuationHasSum_congr w (fun k => ?_) (by rw [← mul_assoc] at h; exact h)
    simp only [g]; field_simp

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.DominantCoeffExpansion
