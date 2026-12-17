import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LeftInverseSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma SubstZeroRight.rp_sumElim_equivMapDomain_sumComm {σ σ' : Type} (ρ : σ → ℝ) (ρ' : σ' → ℝ) (d : (σ ⊕ σ') →₀ ℕ) :
    radiusPow (Sum.elim ρ' ρ) (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d) = radiusPow (Sum.elim ρ ρ') d := by
  unfold radiusPow
  rw [Finsupp.prod_equivMapDomain]
  apply Finsupp.prod_congr
  intro s _
  cases s <;> rfl

theorem RhoCharacterization.weightedBoundCommutes_of_weightedBoundProperties (hWeightedBoundProperties : WeightedBoundProperties vk) (hB : PowerSeriesExtensionProperties vk) : RhoCharacterization.WeightedBoundCommutes vk := by
  intro K _ _ σ σ' _ _ R w τ₁ τ₂ f r t hw hr0 hr1 _ _ _ _ _ hC hbd
  obtain ⟨g, hg1, hg2, hQ⟩ := hC
  obtain ⟨c', hc'0, hinv, hl, hvan⟩ := SubstZeroRight.exists_leftInverse_subst hB R g hg1 hg2
  set ρ : σ ⊕ σ' → ℝ := Sum.elim (fun _ => 1) (fun _ => r) with hρdef
  have hρ : ∀ s, 0 ≤ ρ s := by intro s; cases s <;> simp [ρ, hr0]
  set Q : MvPowerSeries (σ ⊕ σ') K :=
    fun d => composeExpansions τ₂ τ₁ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d) with hQdef
  have hQbd : IsBoundedOnPolydisc w ρ Q t := by
    refine ⟨fun d => hbd.1 (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d), fun d => ?_⟩
    have h := hbd.2 (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)
    rw [SubstZeroRight.rp_sumElim_equivMapDomain_sumComm (fun _ : σ => (1 : ℝ)) (fun _ : σ' => r) d] at h
    exact h
  have hc' : ∀ s, constantCoeff (c' s) = 0 ∧ IsBoundedOnPolydisc w ρ (c' s) (ρ s) := by
    intro s
    refine ⟨(hc'0 s).2, ?_⟩
    cases s with
    | inl j => rw [hl j]; exact (hWeightedBoundProperties.const hρ).2 (Sum.inl j)
    | inr i =>
      have h1 : IsBoundedOnPolydisc w (Sum.elim (fun _ : σ => (1 : ℝ)) (fun _ : σ' => (1 : ℝ))) (c' (Sum.inr i)) 1 :=
        hWeightedBoundProperties.keeps hw (by intro s; cases s <;> simp) (hc'0 _).1
      have h2 := hWeightedBoundProperties.schwarz (ρ := fun _ : σ => (1 : ℝ)) (ρ' := fun _ : σ' => (1 : ℝ)) (c := r)
        (by simp) (by simp) hr0 hr1 h1 (hvan i)
      simp only [mul_one] at h2
      simpa [ρ] using h2
  have hP := hWeightedBoundProperties.subst (ρ := ρ) (ρ' := ρ) hρ hρ hQbd hc'
  have hQ' : Q = subst (Sum.elim (fun i => X (Sum.inl i)) g) (composeExpansions τ₁ τ₂ f) := hQ f
  rw [hQ', hinv] at hP
  exact hP

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
