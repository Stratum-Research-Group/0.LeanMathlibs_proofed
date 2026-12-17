import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.StrictStabilityFamilies
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

lemma hasCoeffsIn_mul_submodule {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {R : Subalgebra k K} {P P' Q Q' : Submodule R K}
    (h1 : ∀ f ∈ P, HasCoeffsIn (Q : Set K) (τ f)) (h2 : ∀ f ∈ P', HasCoeffsIn (Q' : Set K) (τ f)) :
    ∀ f ∈ P * P', HasCoeffsIn ((Q * Q' : Submodule R K) : Set K) (τ f) := by
  classical
  intro f hf
  refine Submodule.mul_induction_on (C := fun f => HasCoeffsIn ((Q * Q' : Submodule R K) : Set K) (τ f)) hf ?_ ?_
  · intro m hm n hn d
    rw [map_mul, MvPowerSeries.coeff_mul]
    exact Submodule.sum_mem _ fun e _ => Submodule.mul_mem_mul (h1 m hm e.1) (h2 n hn e.2)
  · intro x y hx hy d
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hx d) (hy d)

lemma mulIdeal_apply_eq_span_mul (I J : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  show ((Submodule.span R _ : Submodule R K) : Set K) = _
  rw [Submodule.span_mul_span]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor <;> rintro ⟨a, ha, b, hb, h⟩ <;> exact ⟨a, ha, b, hb, h.symm⟩

lemma span_integralClosureIdeal_mul_subset (hI : IntegralClosureProperties k) {R : Subalgebra k K} {S S' : Set K} :
    ((Submodule.span R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S) * Submodule.span R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S') : Submodule R K) : Set K) ⊆
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R S * Submodule.span R S' : Submodule R K) : Set K) := by
  rw [Submodule.span_mul_span]
  intro x hx
  have hsub : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S * Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S' ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R S * Submodule.span R S' : Submodule R K) : Set K) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hI.mul ha hb
  rw [← hI.span.1]
  exact Submodule.span_mono hsub hx

lemma mem_one_submodule_iff {R : Subalgebra k K} {x : K} : x ∈ (1 : Submodule R K) ↔ x ∈ R := by
  rw [Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

lemma hasCoeffsIn_pow_of_preserves {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {R : Subalgebra k K} {P : Submodule R K}
    (hR : Preserves τ R) (hP : ∀ f ∈ P, HasCoeffsIn (P : Set K) (τ f)) :
    ∀ n : ℕ, ∀ f ∈ P ^ n, HasCoeffsIn ((P ^ n : Submodule R K) : Set K) (τ f) := by
  intro n
  induction n with
  | zero =>
    intro f hf d
    rw [pow_zero] at hf ⊢
    exact mem_one_submodule_iff.2 (hR f (mem_one_submodule_iff.1 hf) d)
  | succ n ih =>
    rw [pow_succ]
    exact hasCoeffsIn_mul_submodule τ ih hP

lemma hasCoeffsIn_integralClosureIdeal_pow (hI : IntegralClosureProperties k) {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {R : Subalgebra k K} {S : Set K}
    (hR : Preserves τ R) (hP : ∀ f ∈ Submodule.span R S, HasCoeffsIn (Submodule.span R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S) : Set K) (τ f)) :
    ∀ n : ℕ, ∀ f ∈ Submodule.span R S ^ n,
      HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R S ^ n : Submodule R K) : Set K)) (τ f) := by
  intro n
  induction n with
  | zero =>
    intro f hf d
    rw [pow_zero] at hf ⊢
    exact subset_integralClosureIdeal hI (mem_one_submodule_iff.2 (hR f (mem_one_submodule_iff.1 hf) d))
  | succ n ih =>
    intro f hf d
    rw [pow_succ] at hf ⊢
    have ih' : ∀ f ∈ Submodule.span R S ^ n, HasCoeffsIn
        (Submodule.span R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R S ^ n : Submodule R K) : Set K)) : Set K) (τ f) := by
      intro f hf d
      show _ ∈ spanIn R _
      rw [hI.span.1]
      exact ih f hf d
    have := span_integralClosureIdeal_mul_subset hI (R := R) (S := ((Submodule.span R S ^ n : Submodule R K) : Set K)) (S' := S)
      (hasCoeffsIn_mul_submodule τ ih' hP f hf d)
    rwa [Submodule.span_eq] at this
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability
