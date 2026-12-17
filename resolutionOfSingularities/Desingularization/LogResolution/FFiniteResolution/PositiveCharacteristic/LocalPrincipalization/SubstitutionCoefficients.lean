import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LaurentMonomials
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TruncatedSubstitution
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem coeff_subst_mem_spanIn_coeff_of_degree_le (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) {S : Subalgebra k K} {σ σ' : Type} [Finite σ]
    (c : σ → MvPowerSeries σ' K) (hc : ∀ i, HasCoeffsIn (S : Set K) (c i) ∧ constantCoeff (c i) = 0)
    (F : MvPowerSeries σ K) (n : ℕ) (d : σ' →₀ ℕ) (hd : d.degree ≤ n) :
    coeff d (subst c F) ∈ spanIn S {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e F} := by
  rw [LogOrder.coeff_subst_eq_coeff_subst_trunc c (fun i => (hc i).2) n F d hd]
  have hlow : HasCoeffsIn (spanIn S {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e F}) (LogOrder.truncTotalDegree n F) := by
    intro e
    rw [LogOrder.coeff_trunc]
    split_ifs with h
    · exact subset_spanIn S _ ⟨e, h, rfl⟩
    · exact (Submodule.span S _).zero_mem
  exact hSA.coefIn_subst (R := S) hc hlow d

theorem coeff_apply_mem_spanIn_of_mem_spanIn {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {S : Subalgebra k K}
    (hτ : ∀ r ∈ S, HasCoeffsIn (S : Set K) (τ r)) (n : ℕ) (G : Set K) :
    ∀ f ∈ spanIn S G, ∀ d : σ →₀ ℕ, d.degree ≤ n →
      coeff d (τ f) ∈ spanIn S {x | ∃ g ∈ G, ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e (τ g)} := by
  intro f hf
  change f ∈ Submodule.span S G at hf
  induction hf using Submodule.span_induction with
  | mem x hx => intro d hd; exact subset_spanIn S _ ⟨x, hx, d, hd, rfl⟩
  | zero => intro d _; rw [map_zero, map_zero]; exact (Submodule.span S _).zero_mem
  | add x y _ _ hx hy =>
    intro d hd
    rw [map_add, map_add]
    exact (Submodule.span S _).add_mem (hx d hd) (hy d hd)
  | smul a x _ hx =>
    intro d hd
    classical
    have hax : a • x = (a : K) * x := by simp [Algebra.smul_def]
    rw [hax, map_mul, coeff_mul]
    refine (Submodule.span S _).sum_mem fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hdeg : p.2.degree ≤ n := by
      have hsum : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp']
      omega
    have hm := (Submodule.span S _).smul_mem (⟨_, hτ a a.2 p.1⟩ : S) (hx p.2 hdeg)
    simpa [Algebra.smul_def] using hm

theorem toFun_mul_le_of_mem_spanIn {w : SeminormPoint k K} {S : Subalgebra k K} (h : w.HasCenterOn S) {Y : Set K} (hY : Y ⊆ S) {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (hb : ∀ y ∈ Y, w.v y * ρ ≤ t) : ∀ x ∈ spanIn S Y, w.v x * ρ ≤ t := by
  intro x hx
  rcases hρ.lt_or_eq with hρ | hρ
  · have hv := (mem_and_toFun_le_of_mem_span h hY (div_nonneg ht hρ.le) (fun y hy => (le_div_iff₀ hρ).2 (hb y hy)) x hx).2
    exact (le_div_iff₀ hρ).1 hv
  · rw [← hρ, mul_zero]; exact ht

theorem spanIn_subset_of_subset_spanIn {S : Subalgebra k K} {Y Z : Set K} (h : Y ⊆ spanIn S Z) : spanIn S Y ⊆ spanIn S Z :=
  fun _ hx => Submodule.span_le.2 h hx

theorem toFun_coeff_mul_le_of_eq_subst (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) {w : SeminormPoint k K} {S : Subalgebra k K} (cS : w.HasCenterOn S) {σ σ' : Type} [Finite σ]
    (τ1 : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ' K) (τ2 : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (c : σ → MvPowerSeries σ' K)
    (hc : ∀ i, HasCoeffsIn (S : Set K) (c i) ∧ constantCoeff (c i) = 0) (h12 : ∀ f ∈ S, τ1 f = subst c (τ2 f))
    (hτ2 : ∀ r ∈ S, HasCoeffsIn (S : Set K) (τ2 r)) {G : Set K} (hGS : G ⊆ S) (n : ℕ) {ρ t : ℝ} (hρ : 0 ≤ ρ)
    (ht : 0 ≤ t) (hb : ∀ g ∈ G, ∀ e : σ →₀ ℕ, e.degree ≤ n → w.v (coeff e (τ2 g)) * ρ ≤ t) :
    ∀ f ∈ spanIn S G, ∀ d : σ' →₀ ℕ, d.degree ≤ n → w.v (coeff d (τ1 f)) * ρ ≤ t := by
  intro f hf d hd
  have hfS : f ∈ S := mem_of_mem_span_of_subset hGS f hf
  have h1 := coeff_subst_mem_spanIn_coeff_of_degree_le hSA c hc (τ2 f) n d hd
  rw [← h12 f hfS] at h1
  have h2 : {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e (τ2 f)} ⊆
      spanIn S {x | ∃ g ∈ G, ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e (τ2 g)} := by
    rintro _ ⟨e, he, rfl⟩
    exact coeff_apply_mem_spanIn_of_mem_spanIn τ2 hτ2 n G f hf e he
  refine toFun_mul_le_of_mem_spanIn cS ?_ hρ ht ?_ _ (spanIn_subset_of_subset_spanIn h2 h1)
  · rintro _ ⟨g, hg, e, -, rfl⟩; exact hτ2 g (hGS hg) e
  · rintro _ ⟨g, hg, e, he, rfl⟩; exact hb g hg e he

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints
