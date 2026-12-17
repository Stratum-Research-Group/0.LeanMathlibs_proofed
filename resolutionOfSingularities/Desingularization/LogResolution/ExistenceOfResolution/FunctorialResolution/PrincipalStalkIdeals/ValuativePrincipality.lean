import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.ValuationRingSpans
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.ValuativePrincipality
open IsLocalRing

universe u

section

variable {B : Type u} [CommRing B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pow_succ_mem_jacobianIdeal {M n : ℕ} (m h : ℕ) (AA : Matrix (Fin M) (Fin n) B) (τ : B) : τ ^ (h + 1) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal m h AA τ :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.borderedDets_subset_minorIdeal {M n : ℕ} (m h N : ℕ) (AA : Matrix (Fin M) (Fin n) B) (gv : Fin M → B) (τ : B) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedMinors m AA gv ⊆ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal m h N AA gv τ : Set B) :=
  fun _ hr => Ideal.subset_span (Or.inl hr)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pow_mul_pow_mem_minorIdeal {M n : ℕ} (m h N : ℕ) (AA : Matrix (Fin M) (Fin n) B) (gv : Fin M → B) (τ : B) :
    τ ^ N * τ ^ (h + 1) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal m h N AA gv τ :=
  Ideal.subset_span (Or.inr ⟨_, Set.mem_insert _ _, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.map_borderedDets_eq_zero {R : Type*} [CommRing R] {M n : ℕ} (m : ℕ) (AA : Matrix (Fin M) (Fin n) B) (gv : Fin M → B)
    (φ : B →+* R) (hg : ∀ a, φ (gv a) = 0) : ∀ r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedMinors m AA gv, φ r = 0 := by
  rintro r ⟨f, k, -, -, rfl⟩
  rw [RingHom.map_det]
  apply Matrix.det_eq_zero_of_column_eq_zero 0
  intro a
  simp [RingHom.mapMatrix_apply, hg]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.mem_maximalIdeal_mul_of_map_eq [IsLocalRing B] {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] (φ : B →+* R)
    {I : Ideal B} {r d u : B} {z : R} (hr : r = u * d) (hdI : d ∈ I) (hz : z ∈ maximalIdeal R)
    (hφ : φ r = z * φ d) (hd : φ d ≠ 0) : r ∈ maximalIdeal B * I := by
  have hφu : φ u = z := by
    apply mul_right_cancel₀ hd
    rw [← map_mul, ← hr, hφ]
  have hu : u ∈ maximalIdeal B := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := hu.map φ
    rw [hφu] at h1
    exact (IsLocalRing.mem_maximalIdeal z).mp hz h1
  rw [hr]
  exact Ideal.mul_mem_mul hu hdI

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.principal_of_valuative_principal [IsDomain B] [IsIntegrallyClosed B] [IsLocalRing B] {M n : ℕ} (m h N : ℕ)
    (AA : Matrix (Fin M) (Fin n) B) (gv : Fin M → B) (τ : B)
    (hA : ∃ d1 d2 : B, d1 ≠ 0 ∧ d2 ≠ 0 ∧ ∀ (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R] (φ : B →+* R),
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal m h AA τ).map φ = (Ideal.span {d1}).map φ ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal m h N AA gv τ).map φ = (Ideal.span {d2}).map φ)
    (hP : ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : ValuationRing R) (φ : B →+* R),
      (∀ a, φ (gv a) = 0) ∧ φ τ ≠ 0 ∧ φ (τ ^ (h + 1)) ∈ maximalIdeal R * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal m h AA τ).map φ) :
    (∃ d ∈ nonZeroDivisors B, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal m h AA τ = Ideal.span {d}) ∧
    (∃ d ∈ nonZeroDivisors B, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal m h N AA gv τ = Ideal.span {d}) ∧
    τ ^ (h + 1) ∈ maximalIdeal B * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal m h AA τ ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedMinors m AA gv ⊆ (maximalIdeal B * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal m h N AA gv τ : Set B) := by
  obtain ⟨d1, d2, h1, h2, hv⟩ := hA
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal m h AA τ = Ideal.span {d1} :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.eq_span_of_forall_valuationRing _ d1 h1 (fun R _ _ _ φ => (hv R φ).1)
  have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal m h N AA gv τ = Ideal.span {d2} :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.eq_span_of_forall_valuationRing _ d2 h2 (fun R _ _ _ φ => (hv R φ).2)
  obtain ⟨R, _, _, _, φ, hg, hτ, hm⟩ := hP
  have hm1 : ∀ (d : B) (x : B), x ∈ Ideal.span {d} → φ x ≠ 0 → φ d ≠ 0 := by
    intro d x hx hx0 hd
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact hx0 (by rw [map_mul, hd, mul_zero])
  have hd1 : φ d1 ≠ 0 :=
    hm1 d1 _ (e1 ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pow_succ_mem_jacobianIdeal m h AA τ) (by rw [map_pow]; exact pow_ne_zero _ hτ)
  have hd2 : φ d2 ≠ 0 :=
    hm1 d2 _ (e2 ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pow_mul_pow_mem_minorIdeal m h N AA gv τ)
      (by rw [map_mul, map_pow, map_pow]; exact mul_ne_zero (pow_ne_zero _ hτ) (pow_ne_zero _ hτ))
  have hd1J : d1 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal m h AA τ := e1 ▸ Ideal.mem_span_singleton_self d1
  have hd2J : d2 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal m h N AA gv τ := e2 ▸ Ideal.mem_span_singleton_self d2
  refine ⟨⟨d1, mem_nonZeroDivisors_of_ne_zero h1, e1⟩, ⟨d2, mem_nonZeroDivisors_of_ne_zero h2, e2⟩, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (e1 ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pow_succ_mem_jacobianIdeal m h AA τ)
    rw [e1, Ideal.map_span, Set.image_singleton] at hm
    obtain ⟨z, hz, hz'⟩ := Ideal.mem_mul_span_singleton.mp hm
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.mem_maximalIdeal_mul_of_map_eq φ hu.symm hd1J hz hz'.symm hd1
  · intro r hr
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (e2 ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.borderedDets_subset_minorIdeal m h N AA gv τ hr)
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.mem_maximalIdeal_mul_of_map_eq φ hu.symm hd2J (Ideal.zero_mem _)
      (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.map_borderedDets_eq_zero m AA gv φ hg r hr, zero_mul]) hd2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.ValuativePrincipality
