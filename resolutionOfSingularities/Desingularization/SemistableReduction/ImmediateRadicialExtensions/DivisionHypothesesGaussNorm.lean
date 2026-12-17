import Desingularization.SemistableReduction.ImmediateRadicialExtensions.GaussNorm

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  (θ : K →ₐ[k] PowerSeries K) (ρ : ℝ≥0) (A : Subalgebra k K) (W : K)

structure DivisionHypotheses : Prop where
  pos : 0 < ρ
  const : ∀ g, familyCoeff θ 0 g = g
  conv : ∀ g ∈ A, ConvergesOnClosedBall v ρ (θ g)
  unit : ∀ g ∈ A, IsIndexZero v θ ρ g → g⁻¹ ∈ A
  WA : W ∈ A
  Wlt : v W < Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ W
  div : ∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ A, Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (W * x) ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ g ∧
    (Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (g - W * x) ≤ ε ∨ IsIndexZero v θ ρ (g - W * x))

variable {v θ ρ A W}

theorem gaussNorm_eq_gaussNorm_apply (r : ℝ≥0) (g : K) : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r g = gaussNorm v r (θ g) := rfl

theorem familyCoeff_eq_coeff (m : ℕ) (g : K) : familyCoeff θ m g = PowerSeries.coeff m (θ g) := rfl

theorem gaussNormTerm_apply_eq (r : ℝ≥0) (g : K) (m : ℕ) : gaussNormTerm v r (θ g) m = v (familyCoeff θ m g) * r ^ m := rfl

theorem gaussNorm_of_isIndexZero {r : ℝ≥0} (hc : ∀ g, familyCoeff θ 0 g = g) {γ : K} (hr : r ≤ ρ) (hγ : IsIndexZero v θ ρ γ) :
    Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r γ = v γ := by
  refine le_antisymm (gaussNorm_le_of_forall_gaussNormTerm_le fun m => ?_) ?_
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [gaussNormTerm_apply_eq, hc, pow_zero, mul_one]
    · exact (gaussNormTerm_le_of_radius_le (f := θ γ) hr m).trans (hγ.2 m hm).le
  · have hb : BddAbove (Set.range fun m => v (familyCoeff θ m γ) * r ^ m) := by
      refine ⟨v γ, ?_⟩
      rintro _ ⟨m, rfl⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [hc]
      · exact (gaussNormTerm_le_of_radius_le (f := θ γ) hr m).trans (hγ.2 m hm).le
    calc v γ = v (familyCoeff θ 0 γ) * r ^ 0 := by simp [hc]
      _ ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r γ := le_ciSup (f := fun m => v (familyCoeff θ m γ) * r ^ m) hb 0

theorem valuation_le_gaussNorm {r : ℝ≥0} (hc : ∀ g, familyCoeff θ 0 g = g) {g : K} (hg : ConvergesOnClosedBall v r (θ g)) :
    v g ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r g := by
  have := valuation_constantCoeff_le_gaussNorm hg; rwa [← familyCoeff_eq_coeff, hc] at this

theorem valuation_le_gaussNorm_add_mul_of_isIndexZero (hc : ∀ g, familyCoeff θ 0 g = g) {r : ℝ≥0} (hr0 : 0 < r) (hr : r ≤ ρ)
    (hconv : ∀ g ∈ A, ConvergesOnClosedBall v r (θ g)) (hWA : W ∈ A) (hW : v W < Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r W)
    {γ x : K} (hγA : γ ∈ A) (hγ : IsIndexZero v θ ρ γ) (hx : x ∈ A) :
    v γ ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r (γ + W * x) := by
  have hγr : ∀ m, 0 < m → v (familyCoeff θ m γ) * r ^ m < v γ := fun m hm =>
    lt_of_le_of_lt (gaussNormTerm_le_of_radius_le (f := θ γ) hr m) (hγ.2 m hm)
  have hWx : W * x ∈ A := A.mul_mem hWA hx
  have hsum : γ + W * x ∈ A := A.add_mem hγA hWx
  by_cases hx0 : x = 0
  · subst hx0; simpa using valuation_le_gaussNorm hc (hconv γ hγA)
  have hvx : 0 < v x := by rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff v).2 hx0
  have hlow : v (W * x) < Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r (W * x) := by
    have e1 : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r (W * x) = Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r W * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r x := by
      rw [gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, gaussNorm_eq_gaussNorm_apply, show θ (W * x) = θ W * θ x from map_mul θ W x]
      exact gaussNorm_mul_of_convergesOnClosedBall (hconv W hWA) (hconv x hx) (by rw [← map_mul]; exact hconv _ hWx) hr0
    rw [e1, map_mul]
    calc v W * v x < Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r W * v x := mul_lt_mul_of_pos_right hW hvx
      _ ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r W * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r x := mul_le_mul' le_rfl (valuation_le_gaussNorm hc (hconv x hx))
  by_cases hc1 : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r (W * x) < v γ
  · have h1 : v (W * x) < v γ := lt_of_le_of_lt (valuation_le_gaussNorm hc (hconv _ hWx)) hc1
    have := valuation_le_gaussNorm hc (hconv _ hsum)
    rwa [v.map_add_eq_of_lt_left h1] at this
  · push Not at hc1
    obtain ⟨m, hm⟩ := (hconv _ hWx).exists_gaussNorm_eq_gaussNormTerm
    have hm0 : m ≠ 0 := by
      rintro rfl; rw [← gaussNorm_eq_gaussNorm_apply, gaussNormTerm_apply_eq, hc, pow_zero, mul_one] at hm; exact hlow.ne hm.symm
    have hlt : v (familyCoeff θ m γ) * r ^ m < v (familyCoeff θ m (W * x)) * r ^ m :=
      lt_of_lt_of_le (hγr m (Nat.pos_of_ne_zero hm0)) (hc1.trans (by rw [← gaussNormTerm_apply_eq, ← hm]; rfl))
    have hlt' : v (familyCoeff θ m γ) < v (familyCoeff θ m (W * x)) := lt_of_mul_lt_mul_right hlt zero_le
    have : v (familyCoeff θ m (γ + W * x)) * r ^ m = v (familyCoeff θ m (W * x)) * r ^ m := by
      rw [familyCoeff_eq_coeff, map_add, map_add, ← familyCoeff_eq_coeff, ← familyCoeff_eq_coeff, v.map_add_eq_of_lt_right hlt']
    calc v γ ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r (W * x) := hc1
      _ = v (familyCoeff θ m (W * x)) * r ^ m := hm
      _ = v (familyCoeff θ m (γ + W * x)) * r ^ m := this.symm
      _ ≤ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ r (γ + W * x) := gaussNormTerm_le_gaussNorm (hconv _ hsum) m

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
