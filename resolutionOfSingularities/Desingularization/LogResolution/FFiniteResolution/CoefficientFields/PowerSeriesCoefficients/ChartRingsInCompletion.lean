import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldedNextChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialInChartToCompletion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRingsInCompletion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

noncomputable abbrev chartSupAdjoin (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (nextGround σ rc) (nextField σ rc)) :
    Subalgebra (nextGround σ rc) Ω :=
  (ch.S.map (nextField σ rc).val) ⊔ Algebra.adjoin (nextGround σ rc) {nextCoord σ rc}

theorem mem_nextRing_of_mem_chartSupAdjoin (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (nextGround σ rc) (nextField σ rc))
    {f : Ω} (hf : f ∈ chartSupAdjoin σ rc ch) : f ∈ nextRing σ rc ch :=
  Subring.subset_closure ⟨f, hf, 1, Subalgebra.one_mem _, map_one w, (div_one f).symm⟩

theorem mem_chartSupAdjoin_of_mem_ambientSubring (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (nextGround σ rc) (nextField σ rc))
    {f : Ω} (hf : f ∈ ch.ambientSubring) : f ∈ chartSupAdjoin σ rc ch :=
  (le_sup_left : ch.S.map (nextField σ rc).val ≤ chartSupAdjoin σ rc ch) hf

theorem nextCoord_mem_chartSupAdjoin (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (nextGround σ rc) (nextField σ rc)) :
    nextCoord σ rc ∈ chartSupAdjoin σ rc ch :=
  (le_sup_right : Algebra.adjoin (nextGround σ rc) {nextCoord σ rc} ≤ chartSupAdjoin σ rc ch) (Algebra.subset_adjoin rfl)

theorem inv_mem_nextRing_of_valuation_eq_one (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (nextGround σ rc) (nextField σ rc))
    {g : Ω} (hg : g ∈ chartSupAdjoin σ rc ch) (h1 : w g = 1) : g⁻¹ ∈ nextRing σ rc ch :=
  Subring.subset_closure ⟨1, Subalgebra.one_mem _, g, hg, h1, (one_div g).symm⟩

theorem valuation_nextRing_le_one (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (nextGround σ rc) (nextField σ rc))
    (hU : w (nextCoord σ rc) ≤ 1) : ∀ y : nextRing σ rc ch, w (y : Ω) ≤ 1 := by
  let A : Subalgebra (nextGround σ rc) Ω :=
    { w.integer with
      algebraMap_mem' := fun r => (Valuation.mem_integer_iff _ _).2 (ExchangeNextChart.valuation_le_one_of_mem_ambientSubring ch (ground_mem_ambientSubring ch r)) }
  have hD : chartSupAdjoin σ rc ch ≤ A := by
    refine sup_le ?_ ?_
    · intro f hf; exact (Valuation.mem_integer_iff _ _).2 (ExchangeNextChart.valuation_le_one_of_mem_ambientSubring ch hf)
    · rw [Algebra.adjoin_le_iff]
      rintro _ rfl
      exact (Valuation.mem_integer_iff _ _).2 hU
  have hcl : nextRing σ rc ch ≤ w.integer := by
    rw [nextRing, Subring.closure_le]
    rintro _ ⟨g, hg, h, -, hh, rfl⟩
    show w (g / h) ≤ 1
    rw [map_div₀, hh, div_one]
    exact hD hg
  exact fun y => hcl y.2

theorem isMonomialInCompletion_coord (R : Subring Ω) {r : ℕ} (x : Fin r → Ω) (i : Fin r) : IsMonomialInCompletion w R x (x i) := by
  classical
  refine ⟨1, AdicCompletionMembership.mem_adicCompletion_of_mem w R R.one_mem, one_ne_zero, by simpa using AdicCompletionMembership.mem_adicCompletion_of_mem w R R.one_mem,
    Pi.single i 1, ?_⟩
  rw [one_mul, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem isMonomialInCompletion_of_valuation_eq_one (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (nextGround σ rc) (nextField σ rc))
    (hU : w (nextCoord σ rc) ≤ 1) {g : Ω} (hg : g ∈ chartSupAdjoin σ rc ch) (h1 : w g = 1) :
    IsMonomialInCompletion w (nextRing σ rc ch) (ch.boundary p w) g := by
  have hg0 : g ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
  have := AdicCompletionMembership.isMonomialInCompletion_unit_mul w (nextRing σ rc ch) (valuation_nextRing_le_one σ rc ch hU) (ch.boundary p w)
    (AdicCompletionMembership.isMonomialInCompletion_one w (nextRing σ rc ch) (ch.boundary p w)) (AdicCompletionMembership.mem_adicCompletion_of_mem w _ (mem_nextRing_of_mem_chartSupAdjoin σ rc ch hg)) hg0
    (AdicCompletionMembership.mem_adicCompletion_of_mem w _ (inv_mem_nextRing_of_valuation_eq_one σ rc ch hg h1))
  simpa using this

theorem isMonomialInCompletion_of_isMonomialInChart (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (nextGround σ rc) (nextField σ rc))
    (hU : w (nextCoord σ rc) ≤ 1) {g : Ω} (hg : IsMonomialInChart p w ch g) : IsMonomialInCompletion w (nextRing σ rc ch) (ch.boundary p w) g :=
  Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivationMonomialClosure.BoundaryCoordinates.isMonomialInCompletion_of_isMonomialInChart ch (nextRing σ rc ch) (valuation_nextRing_le_one σ rc ch hU) (ch.boundary p w) (HasseDerivationMonomialClosure.BoundaryCoordinates.boundary_ne_zero ch)
    (fun f hf => AdicCompletionMembership.mem_adicCompletion_of_mem w _ (mem_nextRing_of_mem_chartSupAdjoin σ rc ch (mem_chartSupAdjoin_of_mem_ambientSubring σ rc ch hf)))
    (fun i => isMonomialInCompletion_coord _ _ i) hg

theorem isMonomialInCompletion_refinedChart_boundary (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : MonomialCaseListConditions p w σ j a rc) (ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc))
    (hCh : IsNextChart σ.toUniformizationState rc ch)
    (hS1p : rc.fold = true → ∀ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p →
      (S1p.ambientSubring : Set Ω) ⊆ adicCompletion w (nextRing σ.toUniformizationState rc ch)) :
    ∀ i, IsMonomialInCompletion w (nextRing σ.toUniformizationState rc ch) (ch.boundary p w) (rc.Sp.boundary p w i) := by
  have hU1 := valuation_nextCoord_lt_one σ j a rc hC
  have hU := hU1.le
  have hw := valuation_nextRing_le_one σ.toUniformizationState rc ch hU
  have hx0 := HasseDerivationMonomialClosure.BoundaryCoordinates.boundary_ne_zero ch
  obtain ⟨-, -, -, -, -, -, -, -, -, hζ1, -, -, -, -, hbd, -, -, -, -, -, -, -, -, -, -, -, S1, hS1, -, hrange, -, hfd⟩ :=
    hC.1.1
  have key : IsMonomialInCompletion w (nextRing σ.toUniformizationState rc ch) (ch.boundary p w) rc.ζ ∧
      ∀ k, IsMonomialInCompletion w (nextRing σ.toUniformizationState rc ch) (ch.boundary p w) (rc.xn k) := by
    cases hf : rc.fold with
    | false =>
      obtain ⟨hc2, -, -, hbd1, -, -⟩ := hCh.1 hf S1 hS1
      refine ⟨?_, fun k => ?_⟩
      · have hz : rc.ζ = rc.c2 + nextCoord σ.toUniformizationState rc := by rw [nextCoord, if_neg (by simp [hf])]; ring
        rw [hz] at hζ1 ⊢
        exact isMonomialInCompletion_of_valuation_eq_one σ.toUniformizationState rc ch hU ((chartSupAdjoin _ _ _).add_mem (mem_chartSupAdjoin_of_mem_ambientSubring _ _ _ hc2) (nextCoord_mem_chartSupAdjoin _ _ _)) hζ1
      · obtain ⟨i, hi⟩ : rc.xn k ∈ Set.range (S1.boundary p w) := hrange.1 ▸ ⟨k, rfl⟩
        rw [← hi]
        exact isMonomialInCompletion_of_isMonomialInChart σ.toUniformizationState rc ch hU (hbd1 i)
    | true =>
      obtain ⟨S1p, hS1p', hRef, -, -, -, -, -, -, -, hHa, -, -, -, hsig, -, -, -, -, -⟩ := hfd hf
      obtain ⟨-, hζR, -, hsbd, -, -⟩ := hCh.2 hf S1p hS1p'
      have hHat := hS1p hf S1p hS1p'
      have hbdp : ∀ i, IsMonomialInCompletion w (nextRing σ.toUniformizationState rc ch) (ch.boundary p w) (S1p.boundary p w i) := by
        intro i
        have hm := isMonomialInCompletion_of_isMonomialInChart σ.toUniformizationState rc ch hU (hsbd i)
        by_cases ht : S1p.boundary p w i = rc.w1
        · rcases hHa.2.2.2.1 with ⟨hlog, -⟩ | ⟨-, ⟨k, hk⟩ | ⟨k, hk⟩⟩
          · rw [ht] at hm ⊢
            have hs0 : rc.sig1 rc.w1 ≠ 0 := AdicCompletionMembership.ne_zero_of_isMonomialInCompletion w _ (ch.boundary p w) hx0 hm
            have hU' : nextCoord σ.toUniformizationState rc = rc.w1 / rc.sig1 rc.w1 - 1 := by rw [nextCoord, if_pos hf, if_pos hlog]
            have h1U : w (1 + nextCoord σ.toUniformizationState rc) = 1 := by
              rw [add_comm, Valuation.map_add_eq_of_lt_right w (by rw [map_one]; exact hU1), map_one]
            have heq : rc.w1 = rc.sig1 rc.w1 * (1 + nextCoord σ.toUniformizationState rc) := by
              rw [hU']; field_simp; ring
            rw [heq]
            exact AdicCompletionMembership.isMonomialInCompletion_mul w _ hw (ch.boundary p w) hx0 hm (isMonomialInCompletion_of_valuation_eq_one σ.toUniformizationState rc ch hU
              ((chartSupAdjoin _ _ _).add_mem (chartSupAdjoin _ _ _).one_mem (nextCoord_mem_chartSupAdjoin _ _ _)) h1U)
          · exact absurd (ht.trans hk) (HasseDerivationMonomialClosure.BoundaryCoordinates.boundary_ne_param S1p i k)
          · exact absurd (ht.trans hk) (HasseDerivationMonomialClosure.BoundaryCoordinates.boundary_ne_residueCoord S1p i k)
        · have hmem : S1p.boundary p w i ∈ S1p.ambientSubring := HasseDerivationMonomialClosure.BoundaryCoordinates.boundary_mem_ambientSubring S1p i
          have hfix : rc.sig1 (S1p.boundary p w i) = S1p.boundary p w i := by
            have h := ExchangeNextChart.eq_sum_range_of_valuationHasSum 1
              (fun n hn => by rw [hHa.2.2.2.2.1 n hn _ ht (Or.inl ⟨i, rfl⟩), zero_mul]) (hsig _ hmem)
            rw [h, Finset.sum_range_one, hHa.1 _ (ExchangeNextChart.mem_adicCompletion_of_mem _ hmem), pow_zero, mul_one]
          rw [← hfix]; exact hm
      refine ⟨isMonomialInCompletion_of_valuation_eq_one σ.toUniformizationState rc ch hU (mem_chartSupAdjoin_of_mem_ambientSubring _ _ _ hζR) hζ1, fun k => ?_⟩
      obtain ⟨i, hi⟩ : rc.xn k ∈ Set.range (S1.boundary p w) := hrange.1 ▸ ⟨k, rfl⟩
      rw [← hi]
      exact HasseDerivationMonomialClosure.BoundaryCoordinates.isMonomialInCompletion_of_isMonomialInChart S1p _ hw (ch.boundary p w) hx0 (fun _f hf => hHat hf) hbdp
        ⟨_, rfl, hRef.1.2.2 i⟩
  intro i
  obtain ⟨A, B, hAB⟩ := hbd i
  rw [hAB]
  exact AdicCompletionMembership.isMonomialInCompletion_mul w _ hw _ hx0 (HasseDerivationMonomialClosure.BoundaryCoordinates.isMonomialInCompletion_prod_pow w _ hw _ hx0 _ key.2 A)
    (HasseDerivationMonomialClosure.BoundaryCoordinates.isMonomialInCompletion_zpow w _ hw _ hx0 key.1 B)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRingsInCompletion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRingsInCompletion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable (p : ℕ) [Fact p.Prime]

def ChartRingsSubsetCompletion : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    (rc.Sp.ambientSubring : Set Ω) ⊆ adicCompletion w (nextRing σ.toUniformizationState rc ch) ∧
    (rc.fold = true → ∀ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p →
      (S1p.ambientSubring : Set Ω) ⊆ adicCompletion w (nextRing σ.toUniformizationState rc ch))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRingsInCompletion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRingsInCompletion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable (p : ℕ) [Fact p.Prime]

def ChartRingSubsetCompletionOfCoefficientField : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω) (l : IntermediateField κ Ω)
    (S : CoordinateChart p w κ l) (κS : Subfield Ω), ThickLocalUniformization.IsCompleteValuation w → (∀ x ∈ κS, x ∈ adicCompletion w S.ambientSubring) →
    (∀ f ∈ adicCompletion w S.ambientSubring, ∃ g ∈ κS, w (f - g) < 1) →
    (S.ambientSubring : Set Ω) ⊆ adicCompletion w (Subring.closure ((κS : Set Ω) ∪ Set.range (S.boundary p w) ∪
      Set.range (fun i => ((S.y i : S.S) : Ω))))

variable {p} {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem zpow_mem_of_inv_mem (R : Subring Ω) {z : Ω} (hz : z ∈ R) (hzi : z⁻¹ ∈ R) (B : ℤ) : z ^ B ∈ R := by
  cases B with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem hz n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact pow_mem hzi _

theorem refinedChart_subset_adicCompletion_of_not_folded (hChartSubsetCompletion : ChartRingSubsetCompletionOfCoefficientField.{u} p) (hΩ : ThickLocalUniformization.IsCompleteValuation w) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : MonomialCaseListConditions p w σ j a rc) (ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc))
    (hCh : IsNextChart σ.toUniformizationState rc ch) (hf : rc.fold = false) :
    (rc.Sp.ambientSubring : Set Ω) ⊆ adicCompletion w (nextRing σ.toUniformizationState rc ch) := by
  have hU := (valuation_nextCoord_lt_one σ j a rc hC).le
  obtain ⟨-, -, -, -, -, -, -, -, -, hζ1, -, -, -, -, hbd, -, hκS, -, hres, -, -, -, -, -, -, -, S1, hS1, hring, -⟩ :=
    hC.1.1
  obtain ⟨hc2, hS1ch, -, -, -, -⟩ := hCh.1 hf S1 hS1
  have hS1R : ∀ f ∈ S1.ambientSubring, f ∈ nextRing σ.toUniformizationState rc ch := fun f hf' => mem_nextRing_of_mem_chartSupAdjoin _ _ _ (mem_chartSupAdjoin_of_mem_ambientSubring _ _ _ (hS1ch hf'))
  have hadj : ∀ g ∈ Algebra.adjoin rc.κS (Set.range rc.xn ∪ Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))),
      g ∈ nextRing σ.toUniformizationState rc ch := fun g hg =>
    hS1R g ((hring g).2 ⟨g, hg, 1, Subalgebra.one_mem _, map_one w, (div_one g).symm⟩)
  have hz : rc.ζ = rc.c2 + nextCoord σ.toUniformizationState rc := by rw [nextCoord, if_neg (by simp [hf])]; ring
  have hζD : rc.ζ ∈ chartSupAdjoin σ.toUniformizationState rc ch := hz ▸ (chartSupAdjoin _ _ _).add_mem (mem_chartSupAdjoin_of_mem_ambientSubring _ _ _ hc2) (nextCoord_mem_chartSupAdjoin _ _ _)
  have hzp : ∀ B : ℤ, rc.ζ ^ B ∈ nextRing σ.toUniformizationState rc ch :=
    zpow_mem_of_inv_mem _ (mem_nextRing_of_mem_chartSupAdjoin _ _ _ hζD) (inv_mem_nextRing_of_valuation_eq_one _ _ _ hζD hζ1)
  have hP : Subring.closure ((rc.κS : Set Ω) ∪ Set.range (rc.Sp.boundary p w) ∪
      Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) ≤ nextRing σ.toUniformizationState rc ch := by
    rw [Subring.closure_le]
    rintro x ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hadj x (Subalgebra.algebraMap_mem _ (⟨x, hx⟩ : rc.κS))
    · obtain ⟨A, B, hAB⟩ := hbd i
      rw [hAB]
      exact mul_mem (prod_mem fun k _ => pow_mem (hadj _ (Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩))) _) (hzp B)
    · exact hadj _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  intro g hg
  exact ClosedBallIdeal.adicCompletion_mono w hP (hChartSubsetCompletion Ω w σ.κ σ.l rc.Sp rc.κS hΩ hκS hres hg)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRingsInCompletion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRingsInCompletion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable (p : ℕ) [Fact p.Prime]

def ChartRingsSubsetCompletionOfFold : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    rc.fold = true → (rc.Sp.ambientSubring : Set Ω) ⊆ adicCompletion w (nextRing σ.toUniformizationState rc ch) ∧
      ∀ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p → (S1p.ambientSubring : Set Ω) ⊆ adicCompletion w (nextRing σ.toUniformizationState rc ch)

variable {p}

theorem chartRingsSubsetCompletion_of_coefficientField (hChartSubsetCompletion : ChartRingSubsetCompletionOfCoefficientField.{u} p) (hFH : ChartRingsSubsetCompletionOfFold.{u} p) : ChartRingsSubsetCompletion.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF ch hCh
  cases hf : rc.fold with
  | false => exact ⟨refinedChart_subset_adicCompletion_of_not_folded hChartSubsetCompletion hΩ σ j a rc hHy.2.2 ch hCh hf, fun h => absurd h (by simp)⟩
  | true =>
    have h := hFH Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF ch hCh hf
    exact ⟨h.1, fun _ => h.2⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRingsInCompletion
