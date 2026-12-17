import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.Patching.LaurentMonomialRatios
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TruncatedSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem coeff_subst_mem_span_coeff (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) {S : Subalgebra vk.integer K} {σ σ' : Type} [Finite σ]
    (c : σ → MvPowerSeries σ' K) (hc : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (S : Set K) (c i) ∧ constantCoeff (c i) = 0)
    (F : MvPowerSeries σ K) (n : ℕ) (d : σ' →₀ ℕ) (hd : d.degree ≤ n) :
    coeff d (subst c F) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e F} := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TruncatedSubstitution.coeff_subst_eq_coeff_subst_trunc c (fun i => (hc i).2) n F d hd]
  have hlow : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e F}) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TruncatedSubstitution.truncTotalDegree n F) := by
    intro e
    rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TruncatedSubstitution.coeff_trunc]
    split_ifs with h
    · exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators.subset_span S _ ⟨e, h, rfl⟩
    · exact (Submodule.span S _).zero_mem
  exact hSA.coefIn_subst (R := S) hc hlow d

theorem coeff_map_mem_span_coeff_of_mem_span {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) {S : Subalgebra vk.integer K}
    (hτ : ∀ r ∈ S, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (S : Set K) (τ r)) (n : ℕ) (G : Set K) :
    ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S G, ∀ d : σ →₀ ℕ, d.degree ≤ n →
      coeff d (τ f) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {x | ∃ g ∈ G, ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e (τ g)} := by
  intro f hf
  change f ∈ Submodule.span S G at hf
  induction hf using Submodule.span_induction with
  | mem x hx => intro d hd; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators.subset_span S _ ⟨x, hx, d, hd, rfl⟩
  | zero => intro d _; rw [map_zero, map_zero]; exact (Submodule.span S _).zero_mem
  | add x y _ _ hx hy =>
    intro d hd
    rw [map_add, map_add]
    exact (Submodule.span S _).add_mem (hx d hd) (hy d hd)
  | smul a x _ hx =>
    intro d hd
    classical
    have : a • x = (a : K) * x := by simp [Algebra.smul_def]
    rw [this, map_mul, coeff_mul]
    refine (Submodule.span S _).sum_mem fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hdeg : p.2.degree ≤ n := by
      have : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp']
      omega
    have := (Submodule.span S _).smul_mem (⟨_, hτ a a.2 p.1⟩ : S) (hx p.2 hdeg)
    simpa [Algebra.smul_def] using this

theorem toFun_mul_le_of_mem_span {w : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} {S : Subalgebra vk.integer K} (h : w.HasCenter S) {Y : Set K} (hY : Y ⊆ S) {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (hb : ∀ y ∈ Y, w.v y * ρ ≤ t) : ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S Y, w.v x * ρ ≤ t := by
  intro x hx
  rcases hρ.lt_or_eq with hρ | hρ
  · have := (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.toFun_le_of_mem_span h hY (div_nonneg ht hρ.le) (fun y hy => (le_div_iff₀ hρ).2 (hb y hy)) x hx).2
    exact (le_div_iff₀ hρ).1 this
  · rw [← hρ, mul_zero]; exact ht

theorem span_subset_span_of_subset_span {S : Subalgebra vk.integer K} {Y Z : Set K} (h : Y ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S Z) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S Y ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S Z :=
  fun _ hx => Submodule.span_le.2 h hx

theorem toFun_coeff_subst_mul_le_of_mem_span (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) {w : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} {S : Subalgebra vk.integer K} (cS : w.HasCenter S) {σ σ' : Type} [Finite σ]
    (τ1 : K →ₐ[k] MvPowerSeries σ' K) (τ2 : K →ₐ[k] MvPowerSeries σ K) (c : σ → MvPowerSeries σ' K)
    (hc : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (S : Set K) (c i) ∧ constantCoeff (c i) = 0) (h12 : ∀ f ∈ S, τ1 f = subst c (τ2 f))
    (hτ2 : ∀ r ∈ S, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (S : Set K) (τ2 r)) {G : Set K} (hGS : G ⊆ S) (n : ℕ) {ρ t : ℝ} (hρ : 0 ≤ ρ)
    (ht : 0 ≤ t) (hb : ∀ g ∈ G, ∀ e : σ →₀ ℕ, e.degree ≤ n → w.v (coeff e (τ2 g)) * ρ ≤ t) :
    ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S G, ∀ d : σ' →₀ ℕ, d.degree ≤ n → w.v (coeff d (τ1 f)) * ρ ≤ t := by
  intro f hf d hd
  have hfS : f ∈ S := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_of_mem_span_of_subset hGS f hf
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.coeff_subst_mem_span_coeff hSA c hc (τ2 f) n d hd
  rw [← h12 f hfS] at h1
  have h2 : {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e (τ2 f)} ⊆
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {x | ∃ g ∈ G, ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e (τ2 g)} := by
    rintro _ ⟨e, he, rfl⟩
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.coeff_map_mem_span_coeff_of_mem_span τ2 hτ2 n G f hf e he
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.toFun_mul_le_of_mem_span cS ?_ hρ ht ?_ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.span_subset_span_of_subset_span h2 h1)
  · rintro _ ⟨g, hg, e, -, rfl⟩; exact hτ2 g (hGS hg) e
  · rintro _ ⟨g, hg, e, he, rfl⟩; exact hb g hg e he

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints
