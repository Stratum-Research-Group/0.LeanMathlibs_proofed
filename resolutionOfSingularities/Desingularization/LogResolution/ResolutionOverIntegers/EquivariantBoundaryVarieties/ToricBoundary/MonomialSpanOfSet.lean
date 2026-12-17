import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ExposedFaces
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp [unitMonomial, zpow_add, Finset.prod_mul_distrib]

theorem unitMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by
  simp [unitMonomial]

theorem unitMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 := by
  unfold unitMonomial
  exact Units.ne_zero _

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simp⟩

theorem isUnitIn_mul_iff {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    IsUnitIn R (x * y) ↔ IsUnitIn R x ∧ IsUnitIn R y := by
  constructor
  · rintro ⟨-, h0, hi⟩
    have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
    have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
    refine ⟨⟨hx, hx0, ?_⟩, ⟨hy, hy0, ?_⟩⟩
    · have e1 : x⁻¹ = y * (x * y)⁻¹ := by field_simp
      rw [e1]
      exact R.mul_mem hy hi
    · have e2 : y⁻¹ = x * (x * y)⁻¹ := by field_simp
      rw [e2]
      exact R.mul_mem hx hi
  · rintro ⟨⟨-, hx0, hxi⟩, ⟨-, hy0, hyi⟩⟩
    refine ⟨R.mul_mem hx hy, mul_ne_zero hx0 hy0, ?_⟩
    rw [mul_inv]
    exact R.mul_mem hxi hyi

theorem mem_monomialSpanOfSet_of_mem_span {R : Subalgebra k K} {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ)
    (F : Set (Fin r → ℤ)) {x : R}
    (hx : x ∈ Ideal.span {x : R | ∃ a ∈ Q, a ∉ F ∧ (x : K) = unitMonomial e a}) :
    (x : K) ∈ monomialSpanOfSet R e {a | a ∈ Q ∧ a ∉ F} := by
  unfold monomialSpanOfSet spanIn
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, haF, hya⟩ := hy
    exact Submodule.subset_span ⟨a, ⟨ha, haF⟩, hya⟩
  | zero => simp
  | add y z _ _ hy hz => simpa using Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    have h := Submodule.smul_mem _ c hy
    simpa [Subalgebra.smul_def] using h

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
