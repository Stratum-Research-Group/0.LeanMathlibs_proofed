import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitFace
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialHullFaces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact ToricChart.ConvexFaceDuality.unitMonomial_zero e
  | succ n ih => rw [succ_nsmul, ToricChart.ConvexFaceDuality.unitMonomial_add, ih, pow_succ]

theorem localizationAt_le_of_le {A : Subalgebra k K} {P1 P2 : Ideal A} (h : P1 ≤ P2) : localizationAt A P2 ≤ localizationAt A P1 := by
  unfold localizationAt
  apply Algebra.adjoin_mono
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨b, fun h' => hb (h h'), rfl⟩

theorem le_localizationAt_of_eq_of_le {A R : Subalgebra k K} {p P : Ideal A} (hR : R = localizationAt A p) (h : P ≤ p) : R ≤ localizationAt A P := by
  subst hR
  exact localizationAt_le_of_le h

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialHullFaces
