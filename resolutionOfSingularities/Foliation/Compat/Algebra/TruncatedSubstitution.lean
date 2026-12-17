import Foliation.Compat.Algebra.LogChartLocalStructure
import Foliation.Compat.Families.DeformationDefs
import Desingularization.SemistableReduction.LogChartAlgebra.TruncatedSubstitution
import Desingularization.Statements
import Batteries.Tactic.Alias
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyPrincipalIdeals
import Desingularization.SemistableReduction.CubeCharts.RescaledSubstitution
import Desingularization.SemistableReduction.PolydiscInvariance.LocalSubalgebraNonUnits
import Desingularization.LogResolution.ContractionFlows.CompletedTaylorSeriesMap

set_option autoImplicit false
noncomputable section

end

namespace Foliation.Compat.Algebra.LogOrder
open MvPowerSeries Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra
universe u
theorem coeff_mem_nonU_of_mem_spanIn_of_degree_le {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R)
    {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (hτ : ∀ r ∈ R, HasCoeffsIn (R : Set K) (τ r))
    (n : ℕ) (S : Set K) (hS : ∀ g ∈ S, ∀ d : σ →₀ ℕ, d.degree ≤ n → coeff d (τ g) ∈ nonUnits R) :
    ∀ f ∈ spanIn R S, ∀ d : σ →₀ ℕ, d.degree ≤ n → coeff d (τ f) ∈ nonUnits R := by
  classical
  have h0 : (0 : K) ∈ nonUnits R := ⟨R.zero_mem, fun h => h.2.1 rfl⟩
  have hadd : ∀ {a b : K}, a ∈ nonUnits R → b ∈ nonUnits R → a + b ∈ nonUnits R := fun ha hb =>
    Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties.add_mem_nonUnits hB hR ha hb
  have hmul : ∀ {a b : K}, a ∈ R → b ∈ nonUnits R → a * b ∈ nonUnits R := fun ha hb =>
    Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties.mul_mem_nonUnits hB hR ha hb
  have hsum : ∀ (s : Finset ((σ →₀ ℕ) × (σ →₀ ℕ))) (g : (σ →₀ ℕ) × (σ →₀ ℕ) → K),
      (∀ i ∈ s, g i ∈ nonUnits R) → ∑ i ∈ s, g i ∈ nonUnits R := by
    intro s g hg
    induction s using Finset.cons_induction with
    | empty => simpa using h0
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact hadd (hg a (Finset.mem_cons_self a s)) (ih fun i hi => hg i (Finset.mem_cons_of_mem hi))
  intro f hf
  have hf' : f ∈ Submodule.span R S := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => intro d _; simpa using h0
  | add x y _ _ hx hy =>
    intro d hd
    rw [map_add, map_add]
    exact hadd (hx d hd) (hy d hd)
  | smul r x _ hx =>
    intro d hd
    change coeff d (τ ((r : K) * x)) ∈ nonUnits R
    rw [map_mul, coeff_mul]
    refine hsum _ _ fun p hp => hmul (hτ _ r.2 p.1) (hx p.2 ?_)
    have h2 : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have h3 : p.2.degree ≤ d.degree := by
      rw [← h2]
      first
      | (rw [map_add]; exact Nat.le_add_left _ _)
      | simp
      | (rw [Finsupp.degree_add]; exact Nat.le_add_left _ _)
    exact h3.trans hd

theorem coeff_subst_mem_nonU_of_degree_le {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R)
    (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {σ σ' : Type} [Finite σ] (c : σ → MvPowerSeries σ' K)
    (hc : ∀ i, HasCoeffsIn (R : Set K) (c i) ∧ constantCoeff (c i) = 0) (n : ℕ) (F : MvPowerSeries σ K)
    (hF : ∀ e : σ →₀ ℕ, e.degree ≤ n → coeff e F ∈ nonUnits R) (d : σ' →₀ ℕ) (hd : d.degree ≤ n) :
    coeff d (subst c F) ∈ nonUnits R := by
  rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder.coeff_subst_eq_coeff_subst_truncLe c
    (fun i => (hc i).2) n F d hd]
  have hF' : ∀ e, coeff e (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder.truncLe n F) ∈ nonUnits R := by
    intro e
    rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder.coeff_truncLe]
    split_ifs with he
    · exact hF e he
    · exact ⟨R.zero_mem, fun h => h.2.1 rfl⟩
  by_cases hd0 : d = 0
  · subst hd0
    haveI := Fintype.ofFinite σ
    have e := Desingularization.LogResolution.ArtinSchreierFlows.HasseExpansion.constantCoeff_subst_of_constantCoeff_eq_zero
      (fun s => (hc s).2) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder.truncLe n F)
    have h0 := hF' 0
    first
    | (rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, e, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact h0)
    | (rw [← MvPowerSeries.constantCoeff_eq_coeff_zero] at h0 ⊢ ; rw [e]; exact h0)
    | (simpa [MvPowerSeries.coeff_zero_eq_constantCoeff, e] using h0)
  · exact Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube.coeff_subst_mem_nonunits_of_noConst
      hSA (Desingularization.SemistableReduction.CubeTranslations.ScaledDirectionDictionary.spanIn_nonUnits hR) hc
      (fun e _ => hF' e) d hd0
end Foliation.Compat.Algebra.LogOrder
