import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ConvexEnvelope
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  (θ : K →ₐ[k] PowerSeries K) (ρ : ℝ≥0) (A : Subalgebra k K) (W : K)

structure CoefficientHypotheses : Prop where
  pos : 0 < ρ
  const : ∀ g, coeffMap θ 0 g = g
  conv : ∀ g ∈ A, convexEnvelope v ρ (θ g)
  unit : ∀ g ∈ A, initialIndex v θ ρ g → g⁻¹ ∈ A
  WA : W ∈ A
  Wlt : v W < generator v θ ρ W
  div : ∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ A, generator v θ ρ (W * x) ≤ generator v θ ρ g ∧
    (generator v θ ρ (g - W * x) ≤ ε ∨ initialIndex v θ ρ (g - W * x))

variable {v θ ρ A W}

theorem generatorBound_eq (r : ℝ≥0) (g : K) : generator v θ r g = G v r (θ g) := rfl

theorem coeff_eq (m : ℕ) (g : K) : coeffMap θ m g = PowerSeries.coeff m (θ g) := rfl

theorem term_eq_coeff_mul_pow (r : ℝ≥0) (g : K) (m : ℕ) : term v r (θ g) m = v (coeffMap θ m g) * r ^ m := rfl

theorem generatorBound_minIndex {r : ℝ≥0} (hc : ∀ g, coeffMap θ 0 g = g) {γ : K} (hr : r ≤ ρ) (hγ : initialIndex v θ ρ γ) :
    generator v θ r γ = v γ := by
  refine le_antisymm (bound_le fun m => ?_) ?_
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [term_eq_coeff_mul_pow, hc, pow_zero, mul_one]
    · exact (bound_mono_radius (f := θ γ) hr m).trans (hγ.2 m hm).le
  · have hb : BddAbove (Set.range fun m => v (coeffMap θ m γ) * r ^ m) := by
      refine ⟨v γ, ?_⟩
      rintro _ ⟨m, rfl⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [hc]
      · exact (bound_mono_radius (f := θ γ) hr m).trans (hγ.2 m hm).le
    calc v γ = v (coeffMap θ 0 γ) * r ^ 0 := by simp [hc]
      _ ≤ generator v θ r γ := le_ciSup (f := fun m => v (coeffMap θ m γ) * r ^ m) hb 0

theorem valuation_le_generatorBound {r : ℝ≥0} (hc : ∀ g, coeffMap θ 0 g = g) {g : K} (hg : convexEnvelope v r (θ g)) :
    v g ≤ generator v θ r g := by
  have := valuation_zero_le_bound hg; rwa [← coeff_eq, hc] at this

theorem coeff_valuation_lt (hc : ∀ g, coeffMap θ 0 g = g) {r : ℝ≥0} (hr0 : 0 < r) (hr : r ≤ ρ)
    (hconv : ∀ g ∈ A, convexEnvelope v r (θ g)) (hWA : W ∈ A) (hW : v W < generator v θ r W)
    {γ x : K} (hγA : γ ∈ A) (hγ : initialIndex v θ ρ γ) (hx : x ∈ A) :
    v γ ≤ generator v θ r (γ + W * x) := by
  have hγr : ∀ m, 0 < m → v (coeffMap θ m γ) * r ^ m < v γ := fun m hm =>
    lt_of_le_of_lt (bound_mono_radius (f := θ γ) hr m) (hγ.2 m hm)
  have hWx : W * x ∈ A := A.mul_mem hWA hx
  have hsum : γ + W * x ∈ A := A.add_mem hγA hWx
  by_cases hx0 : x = 0
  · subst hx0; simpa using valuation_le_generatorBound hc (hconv γ hγA)
  have hvx : 0 < v x := by rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff v).2 hx0
  have hlow : v (W * x) < generator v θ r (W * x) := by
    have e1 : generator v θ r (W * x) = generator v θ r W * generator v θ r x := by
      rw [generatorBound_eq, generatorBound_eq, generatorBound_eq, show θ (W * x) = θ W * θ x from map_mul θ W x]
      exact bound_mul (hconv W hWA) (hconv x hx) (by rw [← map_mul]; exact hconv _ hWx) hr0
    rw [e1, map_mul]
    calc v W * v x < generator v θ r W * v x := mul_lt_mul_of_pos_right hW hvx
      _ ≤ generator v θ r W * generator v θ r x := mul_le_mul' le_rfl (valuation_le_generatorBound hc (hconv x hx))
  by_cases hc1 : generator v θ r (W * x) < v γ
  · have h1 : v (W * x) < v γ := lt_of_le_of_lt (valuation_le_generatorBound hc (hconv _ hWx)) hc1
    have := valuation_le_generatorBound hc (hconv _ hsum)
    rwa [v.map_add_eq_of_lt_left h1] at this
  · push Not at hc1
    obtain ⟨m, hm⟩ := (hconv _ hWx).exists_attains
    have hm0 : m ≠ 0 := by
      rintro rfl; rw [← generatorBound_eq, term_eq_coeff_mul_pow, hc, pow_zero, mul_one] at hm; exact hlow.ne hm.symm
    have hlt : v (coeffMap θ m γ) * r ^ m < v (coeffMap θ m (W * x)) * r ^ m :=
      lt_of_lt_of_le (hγr m (Nat.pos_of_ne_zero hm0)) (hc1.trans (by rw [← term_eq_coeff_mul_pow, ← hm]; rfl))
    have hlt' : v (coeffMap θ m γ) < v (coeffMap θ m (W * x)) := lt_of_mul_lt_mul_right hlt zero_le
    have : v (coeffMap θ m (γ + W * x)) * r ^ m = v (coeffMap θ m (W * x)) * r ^ m := by
      rw [coeff_eq, map_add, map_add, ← coeff_eq, ← coeff_eq, v.map_add_eq_of_lt_right hlt']
    calc v γ ≤ generator v θ r (W * x) := hc1
      _ = v (coeffMap θ m (W * x)) * r ^ m := hm
      _ = v (coeffMap θ m (γ + W * x)) * r ^ m := this.symm
      _ ≤ generator v θ r (γ + W * x) := le_bound (hconv _ hsum) m

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds
