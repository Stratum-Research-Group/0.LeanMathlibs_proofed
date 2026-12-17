import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartRingsInCompletion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.DominantIndexAndPotential
open scoped NNReal
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RootCount

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannPreparation

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

noncomputable def rootCountInDisc {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (psc : ℕ → Ω) (J : ℕ) (u : Ω) : ℕ := by
  classical
  exact Multiset.card ((∑ j ∈ Finset.range (J + 1), C (psc j) * X ^ j).roots.filter (fun z => w (z - u) < w u))

noncomputable def rootCountShifted (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) (psc : ℕ → Ω) (J : ℕ) : ℕ :=
  rootCountInDisc w psc J (σ.U - rc.c)

def IsTruncatedTaylorCoeffs (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) (psc : ℕ → Ω) (J j0 : ℕ) : Prop :=
  j0 ≤ J ∧ (∀ j, ValuationHasSum w (fun i => ((i.choose j : ℕ) : Ω) * σ.Ψ i * rc.c ^ (i - j)) (psc j)) ∧
    (∀ j, j ≤ J → psc j = 0 ∨ IsMonomialInCompletion w rc.Sp.ambientSubring (rc.Sp.boundary p w) (psc j)) ∧ psc j0 ≠ 0 ∧
    (∀ j, J < j → ∃ g : Fin (J + 1) → Ω, (∀ i, g i ∈ adicCompletion w rc.Sp.ambientSubring) ∧ psc j = ∑ i, g i * psc i)

end

variable (p : ℕ) [Fact p.Prime]

def RootCountLePotential : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc →
    ∀ (psc : ℕ → Ω) (J j0 : ℕ), IsTruncatedTaylorCoeffs w σ rc psc J j0 → ((rootCountShifted w σ rc psc J : ℕ) : ℕ∞) ≤ σ.potential

def NonarchimedeanRouche : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (Ψ : ℕ → Ω) (c u : Ω) (psc : ℕ → Ω) (J : ℕ), (∀ i, w (Ψ i) ≤ 1) → w c < 1 → 0 < w u → w u < 1 →
    (∀ j, ValuationHasSum w (fun i => ((i.choose j : ℕ) : Ω) * Ψ i * c ^ (i - j)) (psc j)) →
    (∃ i, i ≤ J ∧ psc i ≠ 0) → (∀ k, J < k → ∃ i, i ≤ J ∧ w (psc k) ≤ w (psc i)) →
    ∃ (Z : Finset Ω) (m : Ω → ℕ), (∀ z ∈ Z, w (z - (c + u)) < w u ∧ IsZeroOfOrderAtLeast w Ψ z (m z)) ∧
      rootCountInDisc w psc J u ≤ ∑ z ∈ Z, m z

variable {p}

theorem rootCountLePotential_of_nonarchimedeanRouche (hR : NonarchimedeanRouche.{u}) : RootCountLePotential.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy psc J j0 hP
  obtain ⟨hj0, hsum, -, hne, htail⟩ := hP
  obtain ⟨hStepData, hcU, -⟩ := hHy.2.2.1
  have hdist : w (σ.U - rc.c) = infDist w σ.U σ.l := hStepData.2.2.2.2.2.2.1
  have hne0 : ∀ g ∈ σ.l, w (σ.U - rc.c) ≠ w g := hStepData.2.2.2.2.2.2.2.1
  have hu0 : 0 < w (σ.U - rc.c) := by
    have h := hne0 0 (zero_mem _)
    rw [map_zero] at h
    exact lt_of_le_of_ne zero_le (Ne.symm h)
  have hUl : w σ.U < 1 := σ.hU
  have hc1 : w rc.c < 1 := by
    by_cases hc0 : rc.c = 0
    · rw [hc0, map_zero]; exact zero_lt_one
    · have h := hcU hc0
      have e : rc.c + (σ.U - rc.c) = σ.U := by ring
      have h2 := Valuation.map_add_eq_of_lt_left w h
      rw [e] at h2
      rw [← h2]; exact hUl
  have hu1 : w (σ.U - rc.c) < 1 := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt hUl hc1)
  have hΨ : ∀ i, w (σ.Ψ i) ≤ 1 := fun i => TaylorShiftSummability.valuation_le_one_of_mem_adicCompletion σ.ch (σ.hΨ i)
  have htl : ∀ k, J < k → ∃ i, i ≤ J ∧ w (psc k) ≤ w (psc i) := by
    intro k hk
    obtain ⟨g, hg, hpk⟩ := htail k hk
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin (J + 1) => w (psc i)) Finset.univ_nonempty
    refine ⟨i, Nat.lt_succ_iff.1 i.2, ?_⟩
    rw [hpk]
    refine Valuation.map_sum_le w (fun i' _ => ?_)
    rw [map_mul]
    calc w (g i') * w (psc i') ≤ 1 * w (psc i) :=
          mul_le_mul' (TaylorShiftSummability.valuation_le_one_of_mem_adicCompletion rc.Sp (hg i')) (hi i' (Finset.mem_univ _))
      _ = w (psc i) := one_mul _
  obtain ⟨Z, m, hZ, hcnt⟩ := hR Ω w hΩ σ.Ψ rc.c (σ.U - rc.c) psc J hΨ hc1 hu0 hu1 hsum ⟨j0, hj0, hne⟩ htl
  have hreg : ∀ z ∈ Z, InPotentialRegion w (σ.l : Set Ω) σ.U z ∧ IsZeroOfOrderAtLeast w σ.Ψ z (m z) := by
    intro z hz
    obtain ⟨hzd, hzo⟩ := hZ z hz
    have e : rc.c + (σ.U - rc.c) = σ.U := by ring
    rw [e] at hzd
    refine ⟨⟨?_, fun c' hc' => ?_⟩, hzo⟩
    · have ez : z = σ.U + (z - σ.U) := by ring
      rw [ez]
      exact lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt hUl (lt_trans hzd hu1))
    · rw [Valuation.map_sub_swap]
      exact lt_of_lt_of_le hzd (by rw [hdist]; exact DominantIndex.infDist_le_valuation_sub (w := w) σ.U _ hc')
  have hle : ((∑ z ∈ Z, m z : ℕ) : ℕ∞) ≤ σ.potential := by
    unfold UniformizationState.potential potential
    exact le_iSup_of_le Z (le_iSup_of_le m (le_iSup_of_le hreg le_rfl))
  exact le_trans (Nat.cast_le.2 hcnt) hle

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RootCount
