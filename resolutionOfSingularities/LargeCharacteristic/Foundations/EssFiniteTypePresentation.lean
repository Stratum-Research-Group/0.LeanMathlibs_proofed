import Mathlib

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

theorem essFiniteTypePresentation_exists {k A : Type*} [Field k] [CommRing A] [IsLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] :
    ∃ (m : ℕ) (q : Ideal (MvPolynomial (Fin m) k)) (_ : q.IsPrime)
      (f : Localization.AtPrime q →ₐ[k] A), Function.Surjective f := by
  classical
  set C := Algebra.EssFiniteType.subalgebra k A
  obtain ⟨m, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k C)
  let φ : MvPolynomial (Fin m) k →ₐ[k] A := (IsScalarTower.toAlgHom k C A).comp g
  set q := (maximalIdeal A).comap (φ : MvPolynomial (Fin m) k →+* A) with hq
  have hunits : ∀ s : q.primeCompl, IsUnit (φ s) := by
    rintro ⟨s, hs⟩
    by_contra h
    exact hs ((mem_maximalIdeal _).mpr h)
  refine ⟨m, q, inferInstance, IsLocalization.liftAlgHom (M := q.primeCompl) hunits, ?_⟩
  intro a
  obtain ⟨⟨⟨x, hx⟩, ⟨⟨t, ht⟩, htu⟩⟩, hxt⟩ :=
    IsLocalization.surj (Algebra.EssFiniteType.submonoid k A) a
  obtain ⟨P1, hP1⟩ := hg ⟨x, hx⟩
  obtain ⟨P2, hP2⟩ := hg ⟨t, ht⟩
  have e1 : (φ : MvPolynomial (Fin m) k →+* A) P1 = x := by simp [φ, hP1]
  have e2 : (φ : MvPolynomial (Fin m) k →+* A) P2 = t := by simp [φ, hP2]
  have htu' : IsUnit t := htu
  have hP2q : P2 ∈ q.primeCompl := by
    intro h
    have h' : (φ : MvPolynomial (Fin m) k →+* A) P2 ∈ maximalIdeal A := h
    rw [e2] at h'
    exact (mem_maximalIdeal _).mp h' htu'
  refine ⟨IsLocalization.mk' (Localization.AtPrime q) P1 ⟨P2, hP2q⟩, ?_⟩
  rw [IsLocalization.coe_liftAlgHom, IsLocalization.lift_mk'_spec]
  change (φ : MvPolynomial (Fin m) k →+* A) P1 = (φ : MvPolynomial (Fin m) k →+* A) P2 * a
  rw [e1, e2, mul_comm]
  simpa using hxt.symm

end LargeCharacteristic

end
