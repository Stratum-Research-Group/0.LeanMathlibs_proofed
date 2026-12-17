import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.SubstLeftInverse
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma PartialZeroSubstitution.radiusPow_equivMapDomain_sumComm {σ σ' : Type} (ρ : σ → ℝ) (ρ' : σ' → ℝ) (d : (σ ⊕ σ') →₀ ℕ) :
    radiusPow (Sum.elim ρ' ρ) (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d) = radiusPow (Sum.elim ρ ρ') d := by
  unfold radiusPow
  rw [Finsupp.prod_equivMapDomain]
  apply Finsupp.prod_congr
  intro s _
  cases s <;> rfl

theorem RhoCriteria.commuteMovesBounded (hGaussBoundRules : GaussBoundRules k) (hB : PowerSeriesHomExtensionLaws k) : RhoCriteria.CommuteMovesBounded k := by
  intro K _ _ σ σ' _ _ R w τ₁ τ₂ f r t hw hr0 hr1 _ _ _ _ _ hC hbd
  obtain ⟨g, hg1, hg2, hQ⟩ := hC
  obtain ⟨c', hc'0, hinv, hl, hvan⟩ := PartialZeroSubstitution.exists_subst_leftInverse_of_coeff_eq_X hB R g hg1 hg2
  set ρ : σ ⊕ σ' → ℝ := Sum.elim (fun _ => 1) (fun _ => r) with hρdef
  have hρ : ∀ s, 0 ≤ ρ s := by intro s; cases s <;> simp [ρ, hr0]
  set Q : MvPowerSeries (σ ⊕ σ') K :=
    fun d => compExpansion τ₂ τ₁ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d) with hQdef
  have hQbd : IsBoundedOnPolydisc w ρ Q t := by
    refine ⟨fun d => hbd.1 (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d), fun d => ?_⟩
    have h := hbd.2 (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)
    rw [PartialZeroSubstitution.radiusPow_equivMapDomain_sumComm (fun _ : σ => (1 : ℝ)) (fun _ : σ' => r) d] at h
    exact h
  have hc' : ∀ s, constantCoeff (c' s) = 0 ∧ IsBoundedOnPolydisc w ρ (c' s) (ρ s) := by
    intro s
    refine ⟨(hc'0 s).2, ?_⟩
    cases s with
    | inl j => rw [hl j]; exact (hGaussBoundRules.const hρ).2 (Sum.inl j)
    | inr i =>
      have h1 : IsBoundedOnPolydisc w (Sum.elim (fun _ : σ => (1 : ℝ)) (fun _ : σ' => (1 : ℝ))) (c' (Sum.inr i)) 1 :=
        hGaussBoundRules.keeps hw (by intro s; cases s <;> simp) (hc'0 _).1
      have h2 := hGaussBoundRules.schwarz (ρ := fun _ : σ => (1 : ℝ)) (ρ' := fun _ : σ' => (1 : ℝ)) (c := r)
        (by simp) (by simp) hr0 hr1 h1 (hvan i)
      simp only [mul_one] at h2
      simpa [ρ] using h2
  have hP := hGaussBoundRules.subst (ρ := ρ) (ρ' := ρ) hρ hρ hQbd hc'
  have hQ' : Q = subst (Sum.elim (fun i => X (Sum.inl i)) g) (compExpansion τ₁ τ₂ f) := hQ f
  rw [hQ', hinv] at hP
  exact hP

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
