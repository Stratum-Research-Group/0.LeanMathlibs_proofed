import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.UnitCoefficientSeriesValuation
open scoped NNReal
open Polynomial Finset
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldReexpansionIndex
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannPreparation

variable (p : ℕ) [Fact p.Prime]

def FoldReexpansionIndex : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch → rc.fold = true →
    ∀ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p → ∀ Ψζ : ℕ → Ω, (∀ t, Ψζ t ∈ adicCompletion w S1p.ambientSubring) →
    ValuationHasSum w (fun t => Ψζ t * rc.ζ ^ t) ψ →
    ∀ (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω), IsMonomialInCompletion w S1p.ambientSubring (S1p.boundary p w) ψ0 →
    (∀ i, uu i ∈ adicCompletion w S1p.ambientSubring) → w (uu 0) = 1 → (∀ i, 1 ≤ i → w (uu i) < 1) →
    Filter.Tendsto (fun i => w (uu i)) Filter.atTop (nhds 0) →
    (∀ k i, (Pk k).coeff i ∈ adicCompletion w S1p.ambientSubring) → (∀ k, (Pk k).natDegree < p ^ rc.j1) → (Pk K).Monic →
    (∀ z : Ω, w z ≤ 1 → ∃ sU : Ω, ValuationHasSum w (fun i => uu i * z ^ i) sU ∧
      ValuationHasSum w (fun i => Ψζ i * z ^ i) (ψ0 * sU * ∑ k ∈ range (K + 1), (Pk k).eval z * (z ^ p ^ rc.j1 - rc.a1) ^ k)) →
    (∀ k i, (hasseDeriv i ((Pk k).map (iterateFrobenius Ω p rc.j1))).eval rc.a1 = 0 ∨
      IsMonomialInCompletion w S1p.ambientSubring (S1p.boundary p w) ((hasseDeriv i ((Pk k).map (iterateFrobenius Ω p rc.j1))).eval rc.a1)) →
    (∀ k z, w (z - rc.ζ) < 1 → ∀ i, w ((Pk k).coeff i) ≤ w ((Pk k).eval z)) →
    ∃ (Ψ' : ℕ → Ω) (k : ℕ), (∀ i, Ψ' i ∈ adicCompletion w ch.ambientSubring) ∧ ValuationHasSum w (fun i => Ψ' i * nextCoord σ.toUniformizationState rc ^ i) ψ ∧
      IsStrassmannIndex w Ψ' (w (nextCoord σ.toUniformizationState rc)) k ∧ ∀ k' < k, w ((Pk k').eval rc.ζ) < 1

variable {p}

theorem reexpansionReductionOrderOfLink_true_of_foldReexpansionIndex (h : FoldReexpansionIndex.{u} p) : ReexpansionReductionOrderOfLink.{u} p true := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF ch hCh hf S1 Ψζ psc J j0 s hL
  obtain ⟨hS1, -, hmem, -, hsum, hdom, -, hlink, hfo⟩ := hL
  have hζ : w rc.ζ = 1 := hHy.2.2.1.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S1', hS1', -, -, -, hfd⟩ :=
    hHy.2.2.1.1
  obtain rfl : S1' = S1 := Option.some.inj (hS1'.symm.trans hS1)
  obtain ⟨S1p, hS1p, hRef, -, -, hal, -, hza, hmin, -⟩ := hfd hf
  obtain ⟨-, -, ψ0, uu, K, Pk, h1, h2, h3, h4, h5, h6, h7, -, h9, h10, h11⟩ := hfo hf S1p hS1p
  have hq : 0 < p ^ rc.j1 := pow_pos (Fact.out : p.Prime).pos _
  have e0 : (rc.a1 - 0 ^ p ^ rc.j1) / 1 ^ p ^ rc.j1 = rc.a1 := by
    rw [zero_pow hq.ne', one_pow, sub_zero, div_one]
  rw [e0] at h10 h11
  simp only [zero_add, one_mul] at h10
  have hg : ∀ k z, w (z - rc.ζ) < 1 → ∀ i, w ((Pk k).coeff i) ≤ w ((Pk k).eval z) := fun k z hz i =>
    valuation_coeff_le_valuation_eval_of_near w rc.l1.toSubfield hζ.le rc.j1 hal hza hmin (Pk k) (h7 k) (fun i ε hε => by
      obtain ⟨r, -, hr⟩ := h6 k i
      obtain ⟨N, hN⟩ := hr ε hε
      obtain ⟨x, -, hx⟩ := (show (r N : Ω) ∈ S1p.S.map rc.l1.val from (r N).2)
      exact ⟨r N, hx ▸ x.2, hN N le_rfl⟩) hz i
  obtain ⟨Ψ', k, g1, g2, g3, g4⟩ := h Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF ch hCh hf S1p hS1p Ψζ
    (fun t => ClosedBallIdeal.adicCompletion_mono w (fun x hx => StepCompletionInclusions.ambientSubring_subset_of_isDenRefinement hRef.1 hx) (hmem t)) hsum ψ0 uu K Pk
    h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 hg
  have hψ0 : ψ0 ≠ 0 := by
    rintro rfl
    obtain ⟨sU, -, h12⟩ := h10 rc.ζ hζ.le
    exact hψ (by simpa using ValuationSummation.valuationHasSum_unique w hsum h12)
  have hU0 : 0 < w (nextCoord σ.toUniformizationState rc) := by
    have htr := hF.2.2.2.2.2.2.2.2.2.2.2
    rw [pos_iff_ne_zero]
    intro h0
    rw [Valuation.zero_iff] at h0
    rw [h0] at htr
    exact htr isAlgebraic_zero
  refine ⟨Ψ', k, g1, g2, g3, valuation_lt_of_hasSum_choose_mul_of_factorization w p hΩ Ψζ uu ψ0 hψ0 K _ hq Pk hζ hza h3 h4
    (fun k i => TaylorShiftSummability.valuation_le_one_of_mem_adicCompletion S1p (h6 k i)) h7 h9 k
    (fun k' hk' i => (hg k' rc.ζ (by simp) i).trans_lt (g4 k' hk')) h10 (fun t => ?_)
    ⟨_, hU0, valuation_nextCoord_lt_one σ j a rc hHy.2.2⟩⟩
  have h1 := hlink t
  set Q := ∑ j ∈ (Finset.range (J + 1)).filter (fun j : ℕ => (j : ℤ) = j0 + rc.e * ((t : ℤ) - s)),
    psc j * (σ.U - rc.c) ^ j
  have hQ : w Q ≤ w (psc j0 * (σ.U - rc.c) ^ j0) :=
    w.map_sum_le fun j hj => hdom j (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hj).1))
  have h2 : w (Ψζ t * rc.ζ ^ t) ≤ w (psc j0 * (σ.U - rc.c) ^ j0) := by
    rw [show Ψζ t * rc.ζ ^ t = (Ψζ t * rc.ζ ^ t - Q) + Q by ring]
    exact (w.map_add _ _).trans (max_le h1.le hQ)
  rwa [map_mul, map_pow, hζ, one_pow, mul_one] at h2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldReexpansionIndex
