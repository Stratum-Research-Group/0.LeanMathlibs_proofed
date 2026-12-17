import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.AdjoinedPrime
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem mul_mem_spanIn {R : Subalgebra k L} {S : Set L} {r x : L} (hr : r ∈ R) (hx : x ∈ spanIn R S) :
    r * x ∈ spanIn R S := by
  have h : (⟨r, hr⟩ : R) • x ∈ Submodule.span R S := Submodule.smul_mem _ _ hx
  rwa [Subalgebra.smul_def] at h

theorem subset_spanIn {R : Subalgebra k L} {S : Set L} : S ⊆ spanIn R S := Submodule.subset_span

theorem spanIn_subset_of_subset_spanIn {R : Subalgebra k L} {S T : Set L} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := by
  intro x hx
  exact (Submodule.span_le.2 h) hx

theorem spanIn_subset_spanIn_of_le {B R : Subalgebra k L} (h : B ≤ R) (S : Set L) : spanIn B S ⊆ spanIn R S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_spanIn hx
  | zero => exact zero_mem (Submodule.span R S)
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact mul_mem_spanIn (h a.2) hx

theorem spanIn_eq_of_le_of_spanIn_eq {B R : Subalgebra k L} (h : B ≤ R) {S S' : Set L} (e : spanIn B S = spanIn B S') :
    spanIn R S = spanIn R S' := by
  apply subset_antisymm
  · apply spanIn_subset_of_subset_spanIn
    intro x hx
    exact spanIn_subset_spanIn_of_le h S' (e ▸ (subset_spanIn hx : x ∈ spanIn B S))
  · apply spanIn_subset_of_subset_spanIn
    intro x hx
    exact spanIn_subset_spanIn_of_le h S (e.symm ▸ (subset_spanIn hx : x ∈ spanIn B S'))

theorem mem_spanIn_of_isUnitIn_mul {R : Subalgebra k L} {S : Set L} {a x : L} (ha : IsUnitIn R a) (h : a * x ∈ spanIn R S) :
    x ∈ spanIn R S := by
  have h' := mul_mem_spanIn ha.2.2 h
  rwa [← mul_assoc, inv_mul_cancel₀ ha.2.1, one_mul] at h'

theorem spanIn_eq_of_isUnitIn_mul_mem {R : Subalgebra k L} {S Γ : Set L} (hS : ∀ s ∈ S, ∃ a, IsUnitIn R a ∧ a * s ∈ spanIn R Γ)
    (hΓ : ∀ γ ∈ Γ, ∃ a, IsUnitIn R a ∧ a * γ ∈ spanIn R S) : spanIn R S = spanIn R Γ := by
  apply subset_antisymm
  · apply spanIn_subset_of_subset_spanIn
    intro s hs
    obtain ⟨a, ha, h⟩ := hS s hs
    exact mem_spanIn_of_isUnitIn_mul ha h
  · apply spanIn_subset_of_subset_spanIn
    intro γ hγ
    obtain ⟨a, ha, h⟩ := hΓ γ hγ
    exact mem_spanIn_of_isUnitIn_mul ha h

theorem isUnitIn_inv {R : Subalgebra k L} {a : L} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_left_of_isUnitIn_mul {R : Subalgebra k L} {a b : L} (ha : a ∈ R) (hb : b ∈ R) (h : IsUnitIn R (a * b)) : IsUnitIn R a := by
  have hb0 : b ≠ 0 := fun h0 => h.2.1 (by rw [h0, mul_zero])
  have ha0 : a ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_mul])
  refine ⟨ha, ha0, ?_⟩
  have e : a⁻¹ = (a * b)⁻¹ * b := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
  rw [e]
  exact R.mul_mem h.2.2 hb

theorem spanIn_eq_spanIn_image_of_eq_unit_mul {R : Subalgebra k L} {T : Set L} (χ u : L → L) (hχ : ∀ m ∈ T, χ m ∈ R)
    (hu : ∀ m ∈ T, IsUnitIn R (u m) ∧ m = u m * χ m) : spanIn R T = spanIn R (χ '' T) := by
  apply spanIn_eq_of_isUnitIn_mul_mem
  · intro m hm
    refine ⟨(u m)⁻¹, isUnitIn_inv (hu m hm).1, ?_⟩
    have e : (u m)⁻¹ * m = χ m := by
      rw [inv_mul_eq_iff_eq_mul₀ (hu m hm).1.2.1]
      exact (hu m hm).2
    rw [e]
    exact subset_spanIn ⟨m, hm, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    refine ⟨u m, (hu m hm).1, ?_⟩
    rw [← (hu m hm).2]
    exact subset_spanIn hm
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
