import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialTaylorExpansion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PerronMonomialCoordinates
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.LinkedStepRecords
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ZetaExpansionOfMonomialSeries
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldCaseOfZetaExpansion
open scoped NNReal IntermediateField
universe u


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.DominantMonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem exists_perron_coords_unitShift_nonneg {r : ℕ} (x : Fin r → Ω) (U0 ζ : Ω) (xn : Fin r → Ω) (e : ℕ) (ν : Fin r → ℤ)
    (hx0 : ∀ i, x i ≠ 0) (hx1 : ∀ i, w (x i) < 1) (hU0 : U0 ≠ 0) (hU1 : w U0 < 1) (hζ1 : w ζ = 1)
    (hζ : ζ = U0 ^ e / ∏ i, x i ^ ν i) (hVI : Desingularization.MultiplicativelyIndependentValues w xn) (hlt : ∀ k, w (xn k) < 1)
    (hxn : ∀ k, ∃ (a : Fin r → ℤ) (b : ℤ), xn k = (∏ i, x i ^ a i) * U0 ^ b)
    (hbd : ∀ i, ∃ (A : Fin r → ℕ) (B : ℤ), x i = (∏ k, xn k ^ A k) * ζ ^ B)
    (hU : ∃ (A : Fin r → ℕ) (B : ℤ), (∀ k, 1 ≤ A k) ∧ U0 = (∏ k, xn k ^ A k) * ζ ^ B)
    {ι : Type*} (T : Finset ι) (tv : ι → Ω) (Nf : ι → Fin r → ℕ) (Bf : ι → ℤ)
    (hT : ∀ t ∈ T, tv t = (∏ k, xn k ^ Nf t k) * ζ ^ Bf t) :
    ∃ (xn' : Fin r → Ω) (M : ℤ), Desingularization.MultiplicativelyIndependentValues w xn' ∧ (∀ k, w (xn' k) < 1) ∧
      (∀ k, ∃ (a : Fin r → ℤ) (b : ℤ), xn' k = (∏ i, x i ^ a i) * U0 ^ b) ∧
      (∀ i, ∃ (A : Fin r → ℕ) (B : ℕ), x i = (∏ k, xn' k ^ A k) * ζ ^ B) ∧
      (∃ (A : Fin r → ℕ) (B : ℕ), (∀ k, 1 ≤ A k) ∧ U0 = (∏ k, xn' k ^ A k) * ζ ^ B) ∧
      (∀ t ∈ T, tv t = (∏ k, xn' k ^ Nf t k) * ζ ^ (Bf t + M * ∑ k, (Nf t k : ℤ))) ∧
      (∀ t ∈ T, 1 ≤ ∑ k, Nf t k → 0 ≤ Bf t + M * ∑ k, (Nf t k : ℤ)) := by
  classical
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, map_zero] at hζ1; exact zero_ne_one hζ1
  choose Ab Bb hAB using hbd
  obtain ⟨exponents, B0, hA0, hU0e⟩ := hU
  set M : ℕ := ∑ i, (Bb i).natAbs + B0.natAbs + ∑ t ∈ T, (Bf t).natAbs with hM
  let xn' : Fin r → Ω := fun k => xn k * ζ ^ (-(M : ℤ))
  have hsum_pos : ∀ i, 1 ≤ ∑ k, Ab i k := by
    intro i
    by_contra h
    push Not at h
    have h0 : ∀ k, Ab i k = 0 := fun k => by
      have := Finset.single_le_sum (f := Ab i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    have hp : (∏ k, xn k ^ Ab i k) = 1 := Finset.prod_eq_one fun k _ => by rw [h0 k, pow_zero]
    have h1 := hx1 i
    rw [hAB i, hp, one_mul, map_zpow₀, hζ1, one_zpow] at h1
    exact lt_irrefl _ h1
  have hBi : ∀ i, (Bb i).natAbs ≤ M := fun i => by
    have := Finset.single_le_sum (f := fun i => (Bb i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hB0 : B0.natAbs ≤ M := by omega
  have hBt : ∀ t ∈ T, (Bf t).natAbs ≤ M := fun t ht => by
    have := Finset.single_le_sum (f := fun t => (Bf t).natAbs) (fun _ _ => Nat.zero_le _) ht
    omega
  have hre : ∀ (A : Fin r → ℕ) (B : ℤ), (∏ k, xn k ^ A k) * ζ ^ B =
      (∏ k, xn' k ^ A k) * ζ ^ (B + (M : ℤ) * ∑ k, (A k : ℤ)) := by
    intro A B
    rw [prod_mul_zpow_pow xn ζ (-(M : ℤ)) A, mul_assoc, ← zpow_add₀ hζ0]
    congr 2; ring
  refine ⟨xn', M, ⟨fun k => mul_ne_zero (hVI.1 k) (zpow_ne_zero _ hζ0), fun a ha => hVI.2 a ?_⟩, fun k => ?_,
    fun k => ?_, fun i => ?_, ?_, fun t ht => ?_, fun t ht h1 => ?_⟩
  · rw [← ha]; refine Finset.prod_congr rfl fun k _ => ?_
    simp only [xn', map_mul, map_zpow₀, hζ1, one_zpow, mul_one]
  · simp only [xn', map_mul, map_zpow₀, hζ1, one_zpow, mul_one]; exact hlt k
  · obtain ⟨a, b, h⟩ := hxn k
    have hX : (∏ i, x i ^ ν i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i)
    refine ⟨fun i => a i + (M : ℤ) * ν i, b - (M : ℤ) * e, ?_⟩
    simp only [xn']
    rw [h, hζ, div_zpow, ← zpow_natCast, ← zpow_mul, ← Finset.prod_zpow]
    rw [zpow_sub₀ hU0]
    have e1 : ∀ i, x i ^ (a i + (M : ℤ) * ν i) = x i ^ a i * (x i ^ ν i) ^ (M : ℤ) := fun i => by
      rw [zpow_add₀ (hx0 i), ← zpow_mul, mul_comm (ν i)]
    rw [Finset.prod_congr rfl fun i _ => e1 i, Finset.prod_mul_distrib]
    have e2 : ∀ i, (x i ^ ν i) ^ (-(M : ℤ)) = ((x i ^ ν i) ^ (M : ℤ))⁻¹ := fun i => by rw [zpow_neg]
    rw [Finset.prod_congr rfl fun i _ => e2 i, Finset.prod_inv_distrib]
    have hP : (∏ i, (x i ^ ν i) ^ (M : ℤ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (zpow_ne_zero _ (hx0 i))
    have hUe : U0 ^ ((e : ℤ) * -(M : ℤ)) = (U0 ^ ((M : ℤ) * e))⁻¹ := by
      rw [← zpow_neg]; congr 1; ring
    rw [hUe]
    field_simp
  · refine ⟨Ab i, (Bb i + (M : ℤ) * ∑ k, (Ab i k : ℤ)).toNat, ?_⟩
    have hnn : 0 ≤ Bb i + (M : ℤ) * ∑ k, (Ab i k : ℤ) := by
      have h1 : (1 : ℤ) ≤ ∑ k, (Ab i k : ℤ) := by exact_mod_cast hsum_pos i
      have h2 : -(M : ℤ) ≤ Bb i := by have := hBi i; omega
      nlinarith
    rw [hAB i, hre, ← zpow_natCast, Int.toNat_of_nonneg hnn]
  · refine ⟨exponents, (B0 + (M : ℤ) * ∑ k, (exponents k : ℤ)).toNat, hA0, ?_⟩
    have hnn : 0 ≤ B0 + (M : ℤ) * ∑ k, (exponents k : ℤ) := by
      have h1 : (0 : ℤ) ≤ ∑ k, (exponents k : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
      rcases Nat.eq_zero_or_pos r with hr | hr
      · subst hr
        exfalso
        rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hU0e
        have := hU1
        rw [hU0e, map_zpow₀, hζ1, one_zpow] at this
        exact lt_irrefl _ this
      · have hk : (1 : ℤ) ≤ ∑ k, (exponents k : ℤ) := by
          have := Finset.single_le_sum (f := fun k => (exponents k : ℤ)) (fun _ _ => by positivity)
            (Finset.mem_univ (⟨0, hr⟩ : Fin r))
          have h3 : (1 : ℤ) ≤ exponents ⟨0, hr⟩ := by exact_mod_cast hA0 _
          omega
        have h2 : -(M : ℤ) ≤ B0 := by omega
        nlinarith
    rw [hU0e, hre, ← zpow_natCast, Int.toNat_of_nonneg hnn]
  · rw [hT t ht, hre]
  · have h1' : (1 : ℤ) ≤ ∑ k, (Nf t k : ℤ) := by exact_mod_cast h1
    have h2 : -(M : ℤ) ≤ Bf t := by have := hBt t ht; omega
    nlinarith

end



variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

def HasDominantMonomialTaylorExpansion {κ : Subfield Ω} {l : IntermediateField κ Ω} (Sp : CoordinateChart p w κ l) (Ψ : ℕ → Ω) (U c ζ : Ω)
    (xn : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → Ω) (e : ℕ) (ψ : Ω) : Prop :=
  ∃ (psc : ℕ → Ω) (J j0 : ℕ), (j0 ≤ J ∧
    (∀ j, ValuationHasSum w (fun i => ((i.choose j : ℕ) : Ω) * Ψ i * c ^ (i - j)) (psc j)) ∧
    (∀ j, j ≤ J → psc j = 0 ∨ IsMonomialInCompletion w Sp.ambientSubring (Sp.boundary p w) (psc j)) ∧ psc j0 ≠ 0 ∧
    (∀ j, J < j → ∃ g : Fin (J + 1) → Ω, (∀ i, g i ∈ adicCompletion w Sp.ambientSubring) ∧ psc j = ∑ i, g i * psc i) ∧
    ∀ j, j ≤ J → psc j ≠ 0 → ∃ (v : Ω) (N : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℕ) (B : ℤ),
      v ∈ adicCompletion w Sp.ambientSubring ∧ v ≠ 0 ∧ v⁻¹ ∈ adicCompletion w Sp.ambientSubring ∧
      psc j * (U - c) ^ j = psc j0 * (U - c) ^ j0 * v * (∏ k, xn k ^ N k) * ζ ^ B) ∧
  (∀ j, psc j ∈ adicCompletion w Sp.ambientSubring) ∧ ValuationHasSum w (fun j => psc j * (U - c) ^ j) ψ ∧
  ∃ (E : ℕ → Ω) (N : ℕ → Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℕ) (B : ℕ → ℕ),
    (∀ j, j ≤ J → psc j ≠ 0 → E j ∈ adicCompletion w Sp.ambientSubring ∧ E j ≠ 0 ∧ (E j)⁻¹ ∈ adicCompletion w Sp.ambientSubring ∧
      psc j * (U - c) ^ j = E j * (∏ k, xn k ^ N j k) * ζ ^ B j) ∧
    (∀ j, j ≤ J → w (psc j * (U - c) ^ j) ≤ w (psc j0 * (U - c) ^ j0)) ∧
    (∀ j, j ≤ J → w (psc j * (U - c) ^ j) = w (psc j0 * (U - c) ^ j0) →
      ((j : ℤ) - j0 = (e : ℤ) * ((B j : ℤ) - B j0)))

theorem exists_chart_hasDominantMonomialTaylorExpansion_of_isRamifiedCase [IsAlgClosed Ω] (hc : ThickLocalUniformization.IsCompleteValuation w)
    {κ₀ : Subfield Ω} {K₀ : Set Ω} {n r₀ d₀ : ℕ} {ψ : Ω} (hψ : ψ ≠ 0)
    (hE : ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n) (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (hP : IsPrepared p w σ.toUniformizationState j a) (hIsRamifiedCase : IsRamifiedCase p w σ) :
    ∃ (Sp : CoordinateChart p w σ.κ σ.l) (c : Ω) (e : ℕ) (ζ : Ω) (xn : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → Ω),
      RefinesMonomially p w σ.ch Sp ∧ c ∈ σ.l ∧ w (σ.U - c) = infDist w σ.U σ.l ∧ (∀ g ∈ σ.l, w (σ.U - c) ≠ w g) ∧
      (∃ i : ℕ, e = p ^ i ∧ 1 ≤ i) ∧ w ζ = 1 ∧
      (∃ ν : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ, ζ = (σ.U - c) ^ e / ∏ i, Sp.boundary p w i ^ ν i) ∧
      Desingularization.MultiplicativelyIndependentValues w xn ∧ (∀ i, w (xn i) < 1) ∧
      (∀ k, ∃ (a : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ) (b : ℤ), xn k = (∏ i, Sp.boundary p w i ^ a i) * (σ.U - c) ^ b) ∧
      (∀ i, ∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ) (B : ℕ), Sp.boundary p w i = (∏ k, xn k ^ A k) * ζ ^ B) ∧
      (∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ) (B : ℕ), (∀ k, 1 ≤ A k) ∧ σ.U - c = (∏ k, xn k ^ A k) * ζ ^ B) ∧
      (c ≠ 0 → w (σ.U - c) < w c) ∧ (c = 0 ∨ IsMonomialInChart p w Sp c) ∧ IsMonomialInChart p w Sp (a - c ^ p ^ j) ∧
      c ∈ Sp.ambientSubring ∧ HasDominantMonomialTaylorExpansion Sp σ.Ψ σ.U c ζ xn e ψ := by
  classical
  obtain ⟨c, hcl, hcd, hco, hcc, hc1, hU0, hU1⟩ := exists_center_of_isRamifiedCase σ hIsRamifiedCase
  obtain ⟨-, hal, hlt, -, -⟩ := hP
  have hfrob : (σ.U - c) ^ p ^ j - (a - c ^ p ^ j) = σ.U ^ p ^ j - a := by
    rw [sub_pow_char_pow]; ring
  have hwq : w ((σ.U - c) ^ p ^ j) = infDist w σ.U σ.l ^ p ^ j := by rw [map_pow, hcd]
  have hsmall : w ((σ.U - c) ^ p ^ j - (a - c ^ p ^ j)) < w ((σ.U - c) ^ p ^ j) := by
    rw [hfrob, hwq]; exact hlt
  have hwa₀ : w (a - c ^ p ^ j) = w ((σ.U - c) ^ p ^ j) := by
    have h2 : a - c ^ p ^ j = (σ.U - c) ^ p ^ j + (-((σ.U - c) ^ p ^ j - (a - c ^ p ^ j))) := by ring
    rw [h2, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg])]
  have ha0ne : a - c ^ p ^ j ≠ 0 := by
    intro h0; rw [h0, sub_zero] at hsmall; exact lt_irrefl _ hsmall
  have ha0l : a - c ^ p ^ j ∈ σ.l := sub_mem hal (pow_mem hcl _)
  have htr : Algebra.trdeg σ.κ σ.l = n := by
    have := σ.trdeg
    rw [Nat.cast_add, Nat.cast_one] at this
    exact Cardinal.add_one_inj.1 this
  have hMonomialChartUniformization : Desingularization.MonomialChartUniformization σ.κ (Desingularization.restrict w σ.l) := hE σ.κ σ.ffin σ.l (Desingularization.restrict w σ.l) σ.vff σ.thick htr
  obtain ⟨S0, hR0, hG0, -⟩ := existsRefinedChartWithMonomials p Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick hMonomialChartUniformization σ.ch {c} ∅
    (by simpa using ⟨hcl, hc1.le⟩) (by simp)
  have hc0S : c ∈ S0.ambientSubring := hG0 c (Finset.mem_singleton_self c)
  obtain ⟨hL0, hN0, hprop0, hinj00⟩ := chartRingLocalNoetherianAdicFiner p Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick S0
    (chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff S0)
  have hw0 : ∀ x : S0.ambientSubring, w (x : Ω) ≤ 1 := fun x => (hprop0 x).1
  have hinj0 : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : S0.ambientSubring, w (f : Ω) < ε →
      f ∈ (Ideal.span {x : S0.ambientSubring | w (x : Ω) < 1}) ^ k := by
    intro k
    obtain ⟨ε, hε, h⟩ := hinj00 k
    refine ⟨ε, hε, fun f hf => Ideal.pow_right_mono ?_ k (h f hf)⟩
    intro x hx
    exact Ideal.subset_span ((hprop0 x).2.1 hx)
  let exponents := AdicCompletionMembership.completionSubring w S0.ambientSubring hw0
  have hle0 : σ.ch.ambientSubring ≤ S0.ambientSubring := fun x hx => Subalgebra.map_mono hR0.1.1 hx
  have hΨA : ∀ i, σ.Ψ i ∈ adicCompletion w S0.ambientSubring := fun i => ClosedBallIdeal.adicCompletion_mono w hle0 (σ.hΨ i)
  have hΨ1 : ∀ i, w (σ.Ψ i) ≤ 1 := fun i => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S0.ambientSubring hw0 (hΨA i)
  have hcA : c ∈ adicCompletion w S0.ambientSubring := AdicCompletionMembership.mem_adicCompletion_of_mem w S0.ambientSubring hc0S
  choose psc hpsc using fun j => WeierstrassPreparation.exists_valuationHasSum_of_tendsto_zero w hc (exists_valuation_choose_mul_pow_lt w hΨ1 hc1 j)
  have hpscA : ∀ j, psc j ∈ adicCompletion w S0.ambientSubring := fun j => AdicExpansion.mem_adicCompletion_of_valuationHasSum w S0.ambientSubring hw0 hinj0
    (fun i => exponents.mul_mem (exponents.mul_mem (natCast_mem exponents _) (hΨA i)) (exponents.pow_mem hcA _)) (hpsc j)
  have hpsc1 : ∀ j, w (psc j) ≤ 1 := fun j => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S0.ambientSubring hw0 (hpscA j)
  have hser : ValuationHasSum w (fun j => psc j * (σ.U - c) ^ j) ψ :=
    valuationHasSum_taylorCoeff_mul_pow w hc hΨ1 hc1 hU1 psc hpsc hpsc1 (by simpa only [add_sub_cancel] using σ.hψ)
  obtain ⟨j1, hj1⟩ : ∃ j1, psc j1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hψ
    have h0 : ValuationHasSum w (fun j => psc j * (σ.U - c) ^ j) 0 := by
      simpa [h] using WeierstrassPreparation.valuationHasSum_zero w
    exact WeierstrassPreparation.valuationHasSum_unique w hser h0
  have : IsNoetherianRing exponents := isNoetherianRing_completionSubring hc S0.ambientSubring hw0 (fun f => (hprop0 f).2) hinj00
  obtain ⟨J1, hJ1⟩ := exists_forall_ge_eq_sum_mul_of_isNoetherianRing (fun j => (⟨psc j, hpscA j⟩ : exponents))
  set J := max J1 j1 with hJ
  have hj1J : j1 ≤ J := le_max_right _ _
  obtain ⟨Sp, hRef, hsub, hG, hMl, hMh⟩ := existsRefiningChartMonomial p Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick hMonomialChartUniformization σ.ch S0
    {c} (({a - c ^ p ^ j, c} : Finset Ω).filter (· ≠ 0)) (((Finset.range (J + 1)).image psc).filter (· ≠ 0)) hR0
    (by simpa using ⟨hcl, hc1.le⟩)
    (by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with ⟨rfl | rfl, h0⟩
      · exact ⟨ha0l, h0⟩
      · exact ⟨hcl, h0⟩)
    (by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_image] at hm
      obtain ⟨⟨k, -, rfl⟩, h0⟩ := hm
      exact ⟨hpscA k, h0⟩)
  have hcS : c ∈ Sp.ambientSubring := hG c (Finset.mem_singleton_self c)
  have hmono : adicCompletion w S0.ambientSubring ⊆ adicCompletion w Sp.ambientSubring := ClosedBallIdeal.adicCompletion_mono w hsub
  have hMa₀ : IsMonomialInChart p w Sp (a - c ^ p ^ j) := hMl _ (by simp [ha0ne])
  have hMc : c = 0 ∨ IsMonomialInChart p w Sp c := by
    by_cases h0 : c = 0
    · exact Or.inl h0
    · exact Or.inr (hMl c (by simp [h0]))
  have hMpsc : ∀ k, k ≤ J → psc k ≠ 0 → IsMonomialInCompletion w Sp.ambientSubring (Sp.boundary p w) (psc k) := fun k hk h0 =>
    hMh _ (by simp only [Finset.mem_filter, Finset.mem_image]; exact ⟨⟨k, Finset.mem_range.2 (by omega), rfl⟩, h0⟩)
  obtain ⟨hLp, hNp, hpropp, -⟩ := chartRingLocalNoetherianAdicFiner p Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick Sp
    (chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff Sp)
  have hwp : ∀ x : Sp.ambientSubring, w (x : Ω) ≤ 1 := fun x => (hpropp x).1
  let Ap := AdicCompletionMembership.completionSubring w Sp.ambientSubring hwp
  set Jn := (Finset.range (J + 1)).filter (fun k => psc k ≠ 0) with hJn
  have hj1n : j1 ∈ Jn := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj1⟩
  obtain ⟨j0, hj0n, hj0max⟩ := Jn.exists_max_image (fun k => w (psc k * (σ.U - c) ^ k)) ⟨j1, hj1n⟩
  have hj0J : j0 ≤ J := by have := (Finset.mem_filter.1 hj0n).1; rw [Finset.mem_range] at this; omega
  have hj00 : psc j0 ≠ 0 := (Finset.mem_filter.1 hj0n).2
  have hmonoE : ∀ k, ∃ (E : Ω) (m : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ), k ≤ J → psc k ≠ 0 →
      E ∈ adicCompletion w Sp.ambientSubring ∧ E ≠ 0 ∧ E⁻¹ ∈ adicCompletion w Sp.ambientSubring ∧ psc k = E * ∏ i, Sp.boundary p w i ^ m i := by
    intro k
    by_cases hk : k ≤ J ∧ psc k ≠ 0
    · obtain ⟨E, hE1, hE2, hE3, m, hm⟩ := hMpsc k hk.1 hk.2
      exact ⟨E, m, fun _ _ => ⟨hE1, hE2, hE3, hm⟩⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose E Mx hEM using hmonoE
  have hbd0 : ∀ i, Sp.boundary p w i ≠ 0 := (multiplicativelyIndependentValues_boundary Sp).1
  let tv : ℕ → Option (Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l))) → ℤ := fun k o =>
    Option.elim o ((k : ℤ) - j0) (fun i => Mx k i - Mx j0 i)
  have hmon_t : ∀ k, (σ.U - c) ^ tv k none * ∏ i, Sp.boundary p w i ^ tv k (some i) =
      (σ.U - c) ^ ((k : ℤ) - j0) * ∏ i, Sp.boundary p w i ^ (fun i => Mx k i - Mx j0 i) i := fun k => rfl
  have hid : ∀ k ∈ Jn, psc k * (σ.U - c) ^ k = psc j0 * (σ.U - c) ^ j0 * (E k / E j0) *
      ((σ.U - c) ^ tv k none * ∏ i, Sp.boundary p w i ^ tv k (some i)) := by
    intro k hk
    obtain ⟨hkJ, hk0⟩ := Finset.mem_filter.1 hk
    rw [Finset.mem_range] at hkJ
    obtain ⟨-, -, -, hk⟩ := hEM k (by omega) hk0
    obtain ⟨-, hE0, -, hk0'⟩ := hEM j0 hj0J hj00
    rw [hmon_t, hk, hk0']
    exact monomial_mul_pow_eq_mul_div_mul_zpow_sub _ hbd0 _ _ _ hU0 hE0 _ _ _ _
  have hEval : ∀ k ∈ Jn, w (E k) = 1 := by
    intro k hk
    obtain ⟨hkJ, hk0⟩ := Finset.mem_filter.1 hk
    rw [Finset.mem_range] at hkJ
    obtain ⟨h1, h2, h3, -⟩ := hEM k (by omega) hk0
    exact valuation_eq_one_of_mem_adicCompletion_of_inv_mem hwp h1 h2 h3
  have hT : ∀ t ∈ Jn.image tv, w ((σ.U - c) ^ t none * ∏ i, Sp.boundary p w i ^ t (some i)) ≤ 1 := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    have h1 : w (psc k * (σ.U - c) ^ k) = w (psc j0 * (σ.U - c) ^ j0) *
        w ((σ.U - c) ^ tv k none * ∏ i, Sp.boundary p w i ^ tv k (some i)) := by
      rw [hid k hk, map_mul w (psc j0 * (σ.U - c) ^ j0 * (E k / E j0)),
        map_mul w (psc j0 * (σ.U - c) ^ j0) (E k / E j0), map_div₀, hEval k hk, hEval j0 hj0n, div_one, mul_one]
    have h2 := hj0max k hk
    have hpos : 0 < w (psc j0 * (σ.U - c) ^ j0) := by
      rw [map_mul, map_pow]
      exact mul_pos (lt_of_le_of_ne zero_le (fun h => hj00 ((map_eq_zero w).1 h.symm)))
        (pow_pos (lt_of_le_of_ne zero_le (fun h => hU0 ((map_eq_zero w).1 h.symm))) _)
    by_contra hgt
    push Not at hgt
    have : w (psc j0 * (σ.U - c) ^ j0) < w (psc k * (σ.U - c) ^ k) := by
      rw [h1]; exact lt_mul_of_one_lt_right hpos hgt
    exact absurd h2 (not_le.2 this)
  obtain ⟨m, hm⟩ := exists_valuation_eq_boundary_monomial_of_isMonomialInChart Sp _ hMa₀
  have hout : ∀ m : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ, w (σ.U - c) ≠ w (∏ i, Sp.boundary p w i ^ m i) := fun m =>
    hco _ (prod_mem fun i _ => zpow_mem ((Sp.x i : Sp.S) : σ.l).2 _)
  let ta : ℕ → Option (Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l))) → ℤ := fun k o => Option.elim o (k : ℤ) (fun i => Mx k i)
  let mo : (Option (Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l))) → ℤ) → Ω := fun t =>
    (σ.U - c) ^ t none * ∏ i, Sp.boundary p w i ^ t (some i)
  have hta : ∀ k ∈ Jn, psc k * (σ.U - c) ^ k = E k * mo (ta k) := by
    intro k hk
    obtain ⟨hkJ, hk0⟩ := Finset.mem_filter.1 hk
    rw [Finset.mem_range] at hkJ
    obtain ⟨-, -, -, hkE⟩ := hEM k (by omega) hk0
    show _ = E k * ((σ.U - c) ^ (k : ℤ) * ∏ i, Sp.boundary p w i ^ Mx k i)
    rw [hkE, zpow_natCast]; ring
  have hwta : ∀ k ∈ Jn, w (mo (ta k)) = w (psc k * (σ.U - c) ^ k) := by
    intro k hk
    rw [hta k hk, map_mul w (E k), hEval k hk, one_mul]
  have hTa : ∀ t ∈ Jn.image tv ∪ Jn.image ta, w (mo t) ≤ 1 := by
    intro t ht
    rcases Finset.mem_union.1 ht with ht | ht
    · exact hT t ht
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
      rw [hwta k hk, map_mul, map_pow]
      exact mul_le_one' (hpsc1 k) (pow_le_one' hU1.le _)
  obtain ⟨e, ζ, xn, he, hζ1, ⟨ν, hζ⟩, hVI, hlt1, hxn, hbd, hU, -, Nf, Bf, hrep, hrel, hN0, hB00⟩ :=
    ChartRefinement.PerronMonomialCoordinates.exists_monomial_coordinates_of_pPow_valuation_eq_monomial p (Sp.boundary p w) (σ.U - c) (multiplicativelyIndependentValues_boundary Sp) (valuation_boundary_lt_one Sp) hU0 hU1 hout
      ⟨j, m, by rw [← map_pow, ← hwa₀, hm]⟩ (Jn.image tv ∪ Jn.image ta) hTa
  obtain ⟨xn', M, hVI', hlt', hxn', hbd', hU', hT', hTnn⟩ := exists_perron_coords_unitShift_nonneg (Sp.boundary p w) (σ.U - c) ζ xn e ν hbd0 (valuation_boundary_lt_one Sp)
    hU0 hU1 hζ1 hζ hVI hlt1 hxn hbd hU (Jn.image tv ∪ Jn.image ta) mo Nf Bf hrep
  have hμ0 : 0 < w (psc j0 * (σ.U - c) ^ j0) := by
    rw [map_mul, map_pow]
    exact mul_pos (lt_of_le_of_ne zero_le (fun h => hj00 ((map_eq_zero w).1 h.symm)))
      (pow_pos (lt_of_le_of_ne zero_le (fun h => hU0 ((map_eq_zero w).1 h.symm))) _)
  have htaT : ∀ k ∈ Jn, ta k ∈ Jn.image tv ∪ Jn.image ta := fun k hk =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)
  have hBnn : ∀ k ∈ Jn, 0 ≤ Bf (ta k) + M * ∑ i, (Nf (ta k) i : ℤ) := by
    intro k hk
    by_cases hs : 1 ≤ ∑ i, Nf (ta k) i
    · exact hTnn _ (htaT k hk) hs
    · push Not at hs
      have hN : ∀ i, Nf (ta k) i = 0 := fun i => by
        have := Finset.single_le_sum (f := Nf (ta k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have h1 : w (mo (ta k)) = 1 := by
        show w ((σ.U - c) ^ ta k none * ∏ i, Sp.boundary p w i ^ ta k (some i)) = 1
        rw [hrep _ (htaT k hk)]
        simp [hN, map_zpow₀, hζ1]
      obtain ⟨hkJ, hk0⟩ := Finset.mem_filter.1 hk
      rw [Finset.mem_range] at hkJ
      obtain ⟨-, -, -, hkE⟩ := hEM k (by omega) hk0
      have hb1 : w (∏ i, Sp.boundary p w i ^ Mx k i) ≤ 1 := by
        have := hpsc1 k
        rwa [hkE, map_mul, hEval k hk, one_mul] at this
      have hk0' : k = 0 := by
        by_contra hne
        have h2 : w (mo (ta k)) < 1 := by
          show w ((σ.U - c) ^ (k : ℤ) * ∏ i, Sp.boundary p w i ^ Mx k i) < 1
          rw [zpow_natCast, map_mul, map_pow]
          exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (pow_lt_one₀ zero_le hU1 hne) hb1
        rw [h1] at h2; exact lt_irrefl _ h2
      subst hk0'
      have hMx : Mx 0 = 0 := by
        refine (multiplicativelyIndependentValues_boundary Sp).2 _ ?_
        have h3 := h1
        simp only [mo, ta, Option.elim, Nat.cast_zero, zpow_zero, one_mul, map_prod, map_zpow₀] at h3
        exact h3
      have hta0 : ta 0 = 0 := by
        funext o; cases o with
        | none => simp [ta]
        | some i => simp [ta, hMx]
      rw [hta0, hB00, hN0]; simp
  refine ⟨Sp, c, e, ζ, xn', hRef, hcl, hcd, hco, he, hζ1, ⟨ν, hζ⟩, hVI', hlt', hxn', hbd', hU', hcc, hMc, hMa₀, hcS,
    psc, J, j0, ⟨hj0J, hpsc, fun k hk => ?_, hj00, fun k hk => ?_, fun k hk hk0 => ?_⟩, fun k => hmono (hpscA k),
    hser, E, fun k => Nf (ta k), fun k => (Bf (ta k) + M * ∑ i, (Nf (ta k) i : ℤ)).toNat, fun k hk hk0 => ?_,
    fun k hk => ?_, fun k hk hkd => ?_⟩
  · by_cases h0 : psc k = 0
    · exact Or.inl h0
    · exact Or.inr (hMpsc k hk h0)
  · obtain ⟨g, hg⟩ := hJ1 J (le_max_left _ _) k hk
    refine ⟨fun i => (g i : Ω), fun i => hmono (g i).2, ?_⟩
    have := congrArg Subtype.val hg
    simpa using this
  · have hkn : k ∈ Jn := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hk0⟩
    have hNB := hT' _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hkn))
    obtain ⟨h1, h2, h3, -⟩ := hEM k hk hk0
    obtain ⟨h1', h2', h3', -⟩ := hEM j0 hj0J hj00
    refine ⟨E k / E j0, Nf (tv k), Bf (tv k) + M * ∑ i, (Nf (tv k) i : ℤ), ?_, div_ne_zero h2 h2', ?_, ?_⟩
    · rw [div_eq_mul_inv]; exact Ap.mul_mem h1 h3'
    · rw [inv_div, div_eq_mul_inv]; exact Ap.mul_mem h1' h3
    · rw [hid k hkn]; rw [show (σ.U - c) ^ tv k none * ∏ i, Sp.boundary p w i ^ tv k (some i) = mo (tv k) from rfl, hNB]
      ring
  · have hkn : k ∈ Jn := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hk0⟩
    obtain ⟨h1, h2, h3, -⟩ := hEM k hk hk0
    refine ⟨h1, h2, h3, ?_⟩
    rw [hta k hkn, hT' _ (htaT k hkn), ← zpow_natCast ζ, Int.toNat_of_nonneg (hBnn k hkn)]
    ring
  · by_cases h0 : psc k = 0
    · rw [h0, zero_mul, map_zero]; exact zero_le
    · exact hj0max k (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h0⟩)
  · have hk0 : psc k ≠ 0 := by
      intro h0; rw [h0, zero_mul, map_zero] at hkd; exact absurd hkd.symm (ne_of_gt hμ0)
    have hkn : k ∈ Jn := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hk0⟩
    have hw : w (mo (ta k)) = w (mo (ta j0)) := by rw [hwta k hkn, hwta j0 hj0n, hkd]
    obtain ⟨hNe, hBe⟩ := hrel _ (htaT k hkn) _ (htaT j0 hj0n) hw
    rw [Int.toNat_of_nonneg (hBnn k hkn), Int.toNat_of_nonneg (hBnn j0 hj0n)]
    have e1 : ta k none - ta j0 none = (k : ℤ) - j0 := rfl
    rw [← e1, hBe, hNe]; ring


variable (p) in
theorem monomialCaseLinkedListRecordExists : MonomialCaseLinkedListRecordExists.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hK σ j a hP hIsRamifiedCase
  classical
  obtain ⟨Sp, c, e, ζ, xn, hRef, hcl, hcd, hco, he, hζ1, hν, hVI, hlt, hxn, hbd, hU, hcc, hMc, hMa0, hcS, hCenterBound⟩ :=
    exists_chart_hasDominantMonomialTaylorExpansion_of_isRamifiedCase hc hψ hE σ j a hP hIsRamifiedCase
  obtain ⟨κS, κ1, hκSh, hWκ, happ, hκ1S, hTV1, hFF1, hg1, hg2, G, hG⟩ :=
    existsCoefficientField p Ω w hc σ.κ σ.l Sp σ.ffin σ.triv (chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff Sp)
  obtain ⟨hLp, hNp, hpropp, -⟩ := chartRingLocalNoetherianAdicFiner p Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick Sp
    (chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff Sp)
  have hwp : ∀ x : Sp.ambientSubring, w (x : Ω) ≤ 1 := fun x => (hpropp x).1
  have hTVS : IsTriviallyValued w κS := isTriviallyValued_of_subset_adicCompletion hwp hκSh
  obtain ⟨y, hy⟩ : ∃ y : Fin Sp.c → Ω, y = fun i => ((Sp.y i : Sp.S) : Ω) := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ l1 : IntermediateField κ1 Ω,
      l1 = IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪ Set.range y) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField σ.κ Ω, L = σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} := ⟨_, rfl⟩
  have hUL : σ.U ∈ L := by
    rw [hL]; exact (le_sup_right : IntermediateField.adjoin σ.κ {σ.U} ≤ σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U})
      (IntermediateField.mem_adjoin_simple_self σ.κ σ.U)
  have hlL : ∀ x ∈ σ.l, x ∈ L := fun x hx => by
    rw [hL]; exact (le_sup_left : σ.l ≤ σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U}) hx
  have hxnL : ∀ k, xn k ∈ L := by
    intro k
    obtain ⟨a', b', h⟩ := hxn k
    rw [h]
    refine L.mul_mem (prod_mem fun i _ => zpow_mem (hlL _ ((Sp.x i : Sp.S) : σ.l).2) _) (zpow_mem ?_ _)
    exact L.sub_mem hUL (hlL _ hcl)
  have hcl1 : ThickLocalUniformization.InValuationClosure w (l1 : Set Ω)
      ((σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω) : Set Ω) := by
    rw [hl1, hy]; exact inValuationClosure_adjoin_coeffField_params σ Sp hκ1S hκSh xn (fun k => hL ▸ hxnL k)
  have hxn1 : ∀ k, xn k ∈ l1 := fun k => by
    rw [hl1]; exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨k, rfl⟩))
  have hrr : Desingularization.rationalRank (Desingularization.restrict w l1) = Desingularization.rationalRank (Desingularization.restrict w σ.l) := rationalRank_eq_of_inValuationClosure σ l1 hcl1 xn hxn1 hVI
  obtain ⟨-, -, Wc, hWc⟩ := Sp.chart
  have happW : ∀ i, ∃ g ∈ κS, w (((Wc i : Sp.S) : Ω) - g) < 1 := fun i =>
    happ _ (AdicCompletionMembership.mem_adicCompletion_of_mem w Sp.ambientSubring ⟨((Wc i : Sp.S) : σ.l), (Wc i).2, rfl⟩)
  choose g hgS hgW using happW
  have hg_l1 : ∀ i, g i ∈ l1 := fun i => by
    rw [hl1]; exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (hgS i)))
  have hg2' : ∀ a ∈ κ1, ∃ b ∈ σ.κ, w (a - b) < 1 := fun a ha => by
    obtain ⟨b, hb, h⟩ := hg2 a ha
    exact ⟨b, hb, by rw [Valuation.map_sub_swap]; exact h⟩
  have hgI : Desingularization.AlgebraicIndependentResidues κ1 (Desingularization.restrict w l1) (fun i => (⟨g i, hg_l1 i⟩ : l1)) :=
    algebraicIndependentResidues_of_valuation_sub_lt_one w (nearbyRingHom hTV1 σ.triv hg2') (valuation_sub_nearbyRingHom_lt_one hTV1 σ.triv hg2') (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion.valuation_le_one_of_isTriviallyValued σ.triv)
      (fun i => ((Wc i : Sp.S) : σ.l)) hWc g hg_l1 hgW
  have hrt : Desingularization.residueTrdeg κ1 (Desingularization.restrict w l1) = Desingularization.residueTrdeg σ.κ (Desingularization.restrict w σ.l) :=
    residueTrdeg_eq_of_inValuationClosure σ l1 hcl1 (nearbyRingHom σ.triv hTV1 hg1) (valuation_sub_nearbyRingHom_lt_one σ.triv hTV1 hg1) hTV1 g hg_l1 hgI
  have hζL : ζ ∈ L := by
    obtain ⟨ν', hν'⟩ := hν
    rw [hν']
    exact div_mem (pow_mem (L.sub_mem hUL (hlL _ hcl)) _)
      (prod_mem fun i _ => zpow_mem (hlL _ ((Sp.x i : Sp.S) : σ.l).2) _)
  have hU' : ∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ) (B : ℕ), σ.U - c = (∏ k, xn k ^ A k) * ζ ^ B := by
    obtain ⟨A, B, -, h⟩ := hU; exact ⟨A, B, h⟩
  have hTAY := chartCompletionApproxByPolynomials (p := p) Ω w hc σ.κ σ.l σ.ffin σ.triv σ.vff σ.thick Sp κS hκSh happ
  have hFl := isRankOneFunctionFieldValuation_isThick_trdeg_hasPDegree hc hK σ Sp c ζ xn κS κ1 l1 G hcl (hL ▸ hζL) hVI hlt (fun k => hL ▸ hxnL k) hbd hU'
    hκSh hWκ happ hκ1S hTV1 hg1 hg2 hG (by rw [hl1, hy]) hTAY
  have hAI : AlgebraicIndependent κS (Fin.append xn y) := by
    have hE := AbsoluteCoordinatePBasis.hasPDegree_of_ringEquiv (RingEquiv.subfieldCongr (toSubfield_eq_adjoin_append κS κ1 l1 hκ1S xn y (by rw [hl1])))
      hFl.2.2.2
    have hE' : PBasisAndFrobeniusFiniteness.HasPDegree p (IntermediateField.adjoin κS (Set.range (Fin.append xn y)))
        (Sp.s + (Desingularization.rationalRank (Desingularization.restrict w σ.l) + Sp.c)) := by
      rw [show Sp.s + (Desingularization.rationalRank (Desingularization.restrict w σ.l) + Sp.c) = Desingularization.rationalRank (Desingularization.restrict w σ.l) + Sp.c + Sp.s by omega]
      exact hE
    exact algebraicIndependent_of_hasPDegree_add κS (hasPDegree_numResidueCoords Sp κS hTVS hκSh hWκ happ) (Fin.append xn y) hE'
  have hy1 : ∀ i, w (y i) < 1 := fun i => by
    rw [hy]
    obtain ⟨_, _, _, _, hmax, hspan, _⟩ := Sp.regm
    have : (Fin.append Sp.x Sp.y (Fin.natAdd _ i)) ∈ IsLocalRing.maximalIdeal Sp.S := by
      rw [← hspan]; exact Ideal.subset_span ⟨_, rfl⟩
    rw [Fin.append_right] at this
    exact (hmax _).1 this
  have hWa : AlgebraicIndependent κ1 g := algebraicIndependent_of_algebraicIndependentResidues_of_mem g hg_l1 hgI
  obtain ⟨S1, hS1r, hS1b, hS1y⟩ := (existsToricChartWithParams (p := p)) Ω w κ1 κS l1 (Desingularization.rationalRank (Desingularization.restrict w σ.l)) Sp.c
    (Desingularization.residueTrdeg σ.κ (Desingularization.restrict w σ.l)) xn y G hκ1S hTVS hFF1 hG (by rw [hl1]) hVI hlt hy1 hAI hrr hrt
    ⟨g, hgS, hWa⟩
  obtain ⟨psc, J, j0, ⟨hj0J, hpsc, hpscM, hj00, htail, hdom⟩, hpscS, hser, E, N, B, hEr, hdomle, hrel⟩ := hCenterBound
  have he0 : (e : ℤ) ≠ 0 := by
    obtain ⟨i, rfl, -⟩ := he
    exact_mod_cast (pow_pos (Fact.out : p.Prime).pos i).ne'
  have hμ0 : 0 < w (psc j0 * (σ.U - c) ^ j0) := by
    rw [map_mul, map_pow]
    have hU0 : σ.U - c ≠ 0 := by
      intro h0
      obtain ⟨A, B', hA, h⟩ := hU
      rw [h0] at h
      have h1 : (∏ k, xn k ^ A k) * ζ ^ B' ≠ 0 := mul_ne_zero
        (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hVI.1 k))
        (pow_ne_zero _ (fun hz => by rw [hz, map_zero] at hζ1; exact zero_ne_one hζ1))
      exact h1 h.symm
    exact mul_pos (lt_of_le_of_ne zero_le (fun h => hj00 ((map_eq_zero w).1 h.symm)))
      (pow_pos (lt_of_le_of_ne zero_le (fun h => hU0 ((map_eq_zero w).1 h.symm))) _)
  have hPi : ∀ k, k ≤ J → w (psc k * (σ.U - c) ^ k) = w (psc j0 * (σ.U - c) ^ j0) → ∀ t : ℕ,
      ((k : ℤ) = j0 + (e : ℤ) * ((t : ℤ) - (B j0 : ℤ)) ↔ B k = t) := by
    intro k hk hkd t
    have h := hrel k hk hkd
    constructor
    · intro h2
      have h3 : (e : ℤ) * ((t : ℤ) - B j0) = (e : ℤ) * ((B k : ℤ) - B j0) := by linarith
      have h4 := mul_left_cancel₀ he0 h3
      omega
    · intro h2; subst h2; linarith
  obtain ⟨Ψζ, hΨh, hΨPK, hΨs, hΨap⟩ := exists_zetaExpansion_of_monomialSeries p Ω w hc σ.κ σ.l σ.ffin σ.triv σ.vff σ.thick Sp κS κ1 l1 S1
    ζ (σ.U - c) ψ (psc j0 * (σ.U - c) ^ j0) xn psc E J N B
    (fun t k => (k : ℤ) = j0 + (e : ℤ) * ((t : ℤ) - (B j0 : ℤ))) hζ1 hVI hlt hbd hU hκSh happ hTVS hκ1S
    (by rw [hl1, hy]) (by rw [← hy]; exact hS1r) hpscS hser htail hEr hμ0 hdomle hPi
  have key : ∀ (fold : Bool) (S1p : Option (CoordinateChart p w κ1 l1)) (c2 : Ω) (j1 : ℕ) (a1 h1 δ1 w1 : Ω)
      (DD1 : ℕ → Ω → Ω) (w1log : Bool) (sig1 : Ω → Ω),
      (fold = false → c2 ∈ l1 ∧ w (ζ - c2) < 1) →
      (fold = true → ∃ S1p' : CoordinateChart p w κ1 l1, S1p = some S1p' ∧ RefinesMonomially p w S1 S1p' ∧
        (∀ c ∈ l1, 1 ≤ w (ζ - c)) ∧ 1 ≤ j1 ∧ a1 ∈ l1 ∧ a1 ∈ S1p'.ambientSubring ∧
        w (ζ ^ p ^ j1 - a1) < 1 ∧ (∀ j < j1, ∀ b ∈ l1, 1 ≤ w (ζ ^ p ^ j - b)) ∧
        w1 ∈ S1p'.ambientSubring ∧ IsHasseDerivationAlong p w S1p' w1 w1log DD1 ∧ h1 = DD1 1 a1 ∧
        h1 ∈ S1p'.ambientSubring ∧ w h1 = 1 ∧
        (∀ g ∈ S1p'.ambientSubring, ValuationHasSum w (fun i => DD1 i g * δ1 ^ i) (sig1 g)) ∧
        (∀ f ∈ S1p'.ambientSubring, ∀ g ∈ S1p'.ambientSubring,
          sig1 (f * g) = sig1 f * sig1 g ∧ sig1 (f + g) = sig1 f + sig1 g) ∧
        sig1 1 = 1 ∧
        ValuationHasSum w (fun i => DD1 i a1 * δ1 ^ i) (ζ ^ p ^ j1) ∧ w δ1 < 1 ∧
        w δ1 * w h1 = w (ζ ^ p ^ j1 - a1) ∧
        ∃ Ψζ : ℕ → Ω, (∀ i, Ψζ i ∈ adicCompletion w S1.ambientSubring) ∧ ValuationHasSum w (fun i => Ψζ i * ζ ^ i) ψ ∧
          HasMonomialFrobeniusExpansion p w S1p' Ψζ 0 1 a1 j1) →
      (fold = true → ∀ S1p' : CoordinateChart p w κ1 l1, S1p = some S1p' → HasMonomialFrobeniusExpansion p w S1p' Ψζ 0 1 a1 j1) →
      ∃ rc : StepRecord p w σ.toUniformizationState, MonomialCaseLinkedListConditions w σ j a rc := by
    intro fold S1p c2 j1 a1 h1 δ1 w1 DD1 w1log sig1 hnf hf hfL
    refine ⟨{
        kind := 1, adj := false, Sp := Sp, c := c, b := 0, a := a, j := j, f := 0, β := 0, h := 0
        δ₀ := 0, DDw := fun _ g => g, sig := Sp.ambientSubring.subtype, wc := 0, wlog := false, e := e, ζ := ζ, xn := xn
        fold := fold, κS := κS, κ1 := κ1, l1 := l1, S1 := some S1, S1p := S1p, c2 := c2, j1 := j1, a1 := a1
        h1 := h1, δ1 := δ1, DD1 := DD1, w1 := w1, w1log := w1log, sig1 := sig1 }, ?_⟩
    refine ⟨⟨⟨⟨rfl, rfl, rfl, hRef, hP.2.1, hcl, hcd, hco, he, hζ1, hν, hVI, hlt, hxn, fun i => ?_, ?_, hκSh, hWκ,
      happ, hκ1S, hTV1, hFF1, hg1, hg2, ⟨G, hG⟩, by subst hl1; subst hy; rfl, S1, rfl, by rw [← hy]; exact hS1r,
      ⟨hS1b, by rw [hS1y, hy]⟩, hnf, ?_⟩, hcc, hMc, hMa0, ?_⟩, hcS, psc, J, j0, hj0J, hpsc, hpscM, hj00, htail, hdom⟩,
      S1, Ψζ, psc, J, j0, (B j0 : ℤ), rfl, ⟨hj0J, hpsc, hpscM, hj00, htail⟩, hΨh, hΨPK, hΨs, hdomle, ?_, ?_, ?_⟩
    · obtain ⟨A, B, h⟩ := hbd i
      exact ⟨A, B, by rw [h, zpow_natCast]⟩
    · obtain ⟨A, B, hA1, h⟩ := hU
      exact ⟨A, B, hA1, by rw [h, zpow_natCast]⟩
    · intro hft
      obtain ⟨S1p', hS1p', hrest⟩ := hf hft
      exact ⟨S1p', hS1p', hrest⟩
    · intro hft S1' hS1'
      obtain ⟨S1p', hS1p', hR', -, -, -, -, -, -, -, -, -, hh1, -⟩ := hf hft
      cases hS1'
      exact ⟨S1p', hS1p', hR', hh1⟩
    · intro k hk hkd
      exact ⟨B k, by linarith [hrel k hk hkd]⟩
    · intro t
      exact hΨap t
    · exact hfL
  by_cases hfold : ∀ c' ∈ l1, 1 ≤ w (ζ - c')
  · obtain ⟨S1p, j1, a1, w1, h1, δ1, w1log, DD1, sig1, hfd⟩ := foldCaseOfZetaExpansion Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hK σ j
      a hP hIsRamifiedCase Sp c e ζ xn κS κ1 l1 S1 hRef hcl hcS hcd hco he hζ1 hν hVI hlt hxn hbd hU hMa0 hκSh hWκ happ hTVS hκ1S
      hTV1 hFF1 hg1 hg2 ⟨G, hG⟩ (by rw [← hy]; exact hAI) (by rw [hl1, hy]) (by rw [← hy]; exact hS1r) hS1b
      (by rw [hS1y, hy]) hFl.1 hFl.2.1 (by exact_mod_cast hFl.2.2.1) Ψζ hΨh hΨs hfold
    obtain ⟨hR1, hj1, ha1l, ha1S, hζa, hmin, hw1, hH, hh1, hh1S, hwh1, hsig, hsigm, hsig1, hsum, hδ, hδh, hList⟩ := hfd
    exact key true (some S1p) 0 j1 a1 h1 δ1 w1 DD1 w1log sig1 (fun h => absurd h (by decide))
      (fun _ => ⟨S1p, rfl, hR1, hfold, hj1, ha1l, ha1S, hζa, hmin, hw1, hH, hh1, hh1S, hwh1, hsig, hsigm, hsig1,
        hsum, hδ, hδh, Ψζ, hΨh, hΨs, hList⟩)
      (fun _ S1p' h => by cases h; exact hList)
  · push Not at hfold
    obtain ⟨c2, hc2, hc2'⟩ := hfold
    exact key false none c2 0 0 0 0 0 (fun _ g => g) false id (fun _ => ⟨hc2, hc2'⟩)
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.DominantMonomialTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

theorem exists_monomialCaseLinkedListRecord (p : ℕ) [Fact p.Prime] : MonomialCaseLinkedListRecordExists.{u} p :=
  ChartRefinement.DominantMonomialTaylorExpansion.monomialCaseLinkedListRecordExists p

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
