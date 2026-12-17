import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.WeightedHomogeneousPieces
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SymmetricAlgebraCharts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraGrading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

theorem symInclusion_X_inl {Λ : Type u} [CommRing Λ] {r N₀ m' : ℕ} (i : Fin r) :
    symInclusion (Λ := Λ) (r := r) (N₀ := N₀) (m' := m') (X (Sum.inl i)) = X (Sum.inl i) := by
  simp [symInclusion]

theorem symInclusion_X_inr {Λ : Type u} [CommRing Λ] {r N₀ m' : ℕ} (y : Fin N₀) :
    symInclusion (Λ := Λ) (r := r) (N₀ := N₀) (m' := m') (X (Sum.inr y)) = X (Sum.inr (Fin.castAdd m' y)) := by
  simp [symInclusion]

section
variable {Λ K₂ K₃ : Type u} [CommRing Λ] [Field K₂] [Algebra Λ K₂] [Field K₃] [Algebra Λ K₃] {r N₀ m' : ℕ}
  {AA₀ : Subalgebra Λ K₂} {AA : Subalgebra Λ K₃} (ψ₀ : PresentationRing Λ r N₀ →ₐ[Λ] AA₀)
  (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀))
  (j : (PresentationRing Λ r (N₀ + m') ⧸ symmetricAlgebraIdeal (RingHom.ker ψ₀.toRingHom) E) ≃ₐ[Λ] AA) (φ : AA₀ →ₐ[Λ] AA)
  (hφ : ∀ P, φ (ψ₀ P) = j (Ideal.Quotient.mk _ (symInclusion (m' := m') P)))
include hφ

noncomputable def fiberCoord (J : Finset (Fin m')) (k : Fin J.card) : AA :=
  j (Ideal.Quotient.mk _ (symVar (J.equivFin.symm k).1))

noncomputable def evalFiberPolynomial (J : Finset (Fin m')) :
    MvPolynomial (Fin r ⊕ (Fin N₀ ⊕ {x // x ∈ J})) Λ →ₐ[Λ] MvPolynomial (Fin J.card) AA₀ :=
  aeval (Sum.elim (fun i => C (ψ₀ (X (Sum.inl i)))) (Sum.elim (fun y => C (ψ₀ (X (Sum.inr y))))
    (fun x => X (J.equivFin x))))

omit hφ in
theorem evalFiberPolynomial_symBaseInclusion (J : Finset (Fin m')) (P : PresentationRing Λ r N₀) :
    evalFiberPolynomial ψ₀ J (symBaseInclusion J P) = C (ψ₀ P) := by
  have : (evalFiberPolynomial ψ₀ J).comp (symBaseInclusion J) =
      ((Algebra.ofId AA₀ (MvPolynomial (Fin J.card) AA₀)).restrictScalars Λ).comp ψ₀ := by
    apply MvPolynomial.algHom_ext
    rintro (i | y) <;> simp [evalFiberPolynomial, symBaseInclusion, Algebra.ofId_apply, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun this P

theorem eval₂_fiberCoord_evalFiberPolynomial (J : Finset (Fin m')) (P : MvPolynomial (Fin r ⊕ (Fin N₀ ⊕ {x // x ∈ J})) Λ) :
    eval₂ φ.toRingHom (fiberCoord ψ₀ E j J) (evalFiberPolynomial ψ₀ J P) = j (Ideal.Quotient.mk _ (symSubsetEval J P)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, MvPolynomial.algebraMap_apply, eval₂_C,
      Ideal.Quotient.mk_algebraMap, AlgEquiv.commutes]
    exact φ.commutes c
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq, map_add, map_add, map_add]
  | mul_X p v hp =>
    rw [map_mul, eval₂_mul, hp, map_mul, map_mul, map_mul]
    congr 1
    rcases v with i | y | x
    · simp [evalFiberPolynomial, symSubsetEval, hφ, symInclusion_X_inl]
    · simp [evalFiberPolynomial, symSubsetEval, hφ, symInclusion_X_inr]
    · simp [evalFiberPolynomial, symSubsetEval, fiberCoord]

omit hφ in
theorem evalFiberPolynomial_surjective (J : Finset (Fin m')) (hs : Function.Surjective ψ₀) : Function.Surjective (evalFiberPolynomial ψ₀ J) := by
  intro q
  induction q using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨P, rfl⟩ := hs a
    exact ⟨symBaseInclusion J P, evalFiberPolynomial_symBaseInclusion ψ₀ J P⟩
  | add p q hp hq =>
    obtain ⟨P, rfl⟩ := hp; obtain ⟨P', rfl⟩ := hq
    exact ⟨P + P', map_add _ _ _⟩
  | mul_X p k hp =>
    obtain ⟨P, rfl⟩ := hp
    refine ⟨P * X (Sum.inr (Sum.inr (J.equivFin.symm k))), ?_⟩
    simp [evalFiberPolynomial]

theorem eq_zero_of_eval₂_fiberCoord_eq_zero (hs : Function.Surjective ψ₀) (J : Finset (Fin m')) (h : PresentationRing Λ r N₀) (hh : ψ₀ h ≠ 0)
    (hrel : ∀ q : MvPolynomial (Fin r ⊕ (Fin N₀ ⊕ {x // x ∈ J})) Λ, symSubsetEval J q ∈ symmetricAlgebraIdeal (RingHom.ker ψ₀.toRingHom) E →
      ∃ k : ℕ, symBaseInclusion J h ^ k * q ∈ Ideal.map (symBaseInclusion J) (RingHom.ker ψ₀.toRingHom)) :
    ∀ q : MvPolynomial (Fin J.card) AA₀, eval₂ φ.toRingHom (fiberCoord ψ₀ E j J) q = 0 → q = 0 := by
  intro q hq
  obtain ⟨P, rfl⟩ := evalFiberPolynomial_surjective ψ₀ J hs q
  rw [eval₂_fiberCoord_evalFiberPolynomial ψ₀ E j φ hφ] at hq
  have hm : symSubsetEval J P ∈ symmetricAlgebraIdeal (RingHom.ker ψ₀.toRingHom) E := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (EmbeddingLike.map_eq_zero_iff (f := j)).1 hq
  obtain ⟨k, hk⟩ := hrel P hm
  have hle : Ideal.map (symBaseInclusion J) (RingHom.ker ψ₀.toRingHom) ≤ RingHom.ker (evalFiberPolynomial ψ₀ J).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [RingHom.mem_ker] at hx
    simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [evalFiberPolynomial_symBaseInclusion]
    have : ψ₀ x = 0 := hx
    simp [this]
  have h2 := hle hk
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, evalFiberPolynomial_symBaseInclusion] at h2
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (pow_eq_zero_iff'.1 h3).1 (by simpa [MvPolynomial.C_eq_zero] using hh)
  · exact h3

theorem exists_pow_mul_X_eq_eval₂_fiberCoord (J : Finset (Fin m')) (h : PresentationRing Λ r N₀)
    (hJ : ∀ i, i ∉ J → ∃ (k : ℕ) (c : Fin m' → PresentationRing Λ r N₀),
      symInclusion (m' := m') h ^ k * symVar i - ∑ x ∈ J, symInclusion (m' := m') (c x) * symVar x ∈
        symmetricAlgebraIdeal (RingHom.ker ψ₀.toRingHom) E) (v : Fin r ⊕ Fin (N₀ + m')) :
    ∃ (k : ℕ) (q : MvPolynomial (Fin J.card) AA₀),
      φ (ψ₀ h) ^ k * j (Ideal.Quotient.mk _ (X v)) = eval₂ φ.toRingHom (fiberCoord ψ₀ E j J) q := by
  classical
  rcases v with i | v
  · exact ⟨0, C (ψ₀ (X (Sum.inl i))), by simp [hφ, symInclusion_X_inl]⟩
  · refine Fin.addCases (fun y => ?_) (fun x => ?_) v
    · exact ⟨0, C (ψ₀ (X (Sum.inr y))), by simp [hφ, symInclusion_X_inr]⟩
    · have hZ : (X (Sum.inr (Fin.natAdd N₀ x)) : PresentationRing Λ r (N₀ + m')) = symVar x := rfl
      rw [hZ]
      by_cases hx : x ∈ J
      · exact ⟨0, X (J.equivFin ⟨x, hx⟩), by simp [fiberCoord]⟩
      · obtain ⟨k, c, hkc⟩ := hJ x hx
        refine ⟨k, ∑ y ∈ J.attach, C (ψ₀ (c y)) * X (J.equivFin y), ?_⟩
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at hkc
        have := congrArg j hkc
        rw [map_mul, map_pow, map_mul, map_pow, ← hφ] at this
        rw [this, eval₂_sum, map_sum, map_sum, ← Finset.sum_attach J]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [eval₂_mul, eval₂_C, eval₂_X]
        show _ = φ (ψ₀ (c y)) * fiberCoord ψ₀ E j J (J.equivFin y)
        rw [hφ, fiberCoord, Equiv.symm_apply_apply, ← map_mul, ← map_mul]

theorem exists_pow_mul_eq_eval₂_fiberCoord (J : Finset (Fin m')) (h : PresentationRing Λ r N₀)
    (hJ : ∀ i, i ∉ J → ∃ (k : ℕ) (c : Fin m' → PresentationRing Λ r N₀),
      symInclusion (m' := m') h ^ k * symVar i - ∑ x ∈ J, symInclusion (m' := m') (c x) * symVar x ∈
        symmetricAlgebraIdeal (RingHom.ker ψ₀.toRingHom) E) (a : AA) :
    ∃ (k : ℕ) (q : MvPolynomial (Fin J.card) AA₀), φ (ψ₀ h) ^ k * a = eval₂ φ.toRingHom (fiberCoord ψ₀ E j J) q := by
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (j.symm a)
  have ha : a = j (Ideal.Quotient.mk _ P) := by rw [hP]; exact (j.apply_symm_apply a).symm
  rw [ha]
  clear ha hP
  set H := φ (ψ₀ h)
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, C (algebraMap Λ AA₀ c), ?_⟩
    rw [eval₂_C, pow_zero, one_mul, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, AlgEquiv.commutes]
    exact (φ.commutes c).symm
  | add p q hp hq =>
    obtain ⟨k1, q1, h1⟩ := hp
    obtain ⟨k2, q2, h2⟩ := hq
    refine ⟨k1 + k2, C (ψ₀ h) ^ k2 * q1 + C (ψ₀ h) ^ k1 * q2, ?_⟩
    rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_pow, eval₂_pow, eval₂_C, ← h1, ← h2, map_add, map_add]
    change H ^ (k1 + k2) * _ = H ^ k2 * _ + H ^ k1 * _
    ring
  | mul_X p v hp =>
    obtain ⟨k1, q1, h1⟩ := hp
    obtain ⟨k2, q2, h2⟩ := exists_pow_mul_X_eq_eval₂_fiberCoord ψ₀ E j φ hφ J h hJ v
    refine ⟨k1 + k2, q1 * q2, ?_⟩
    rw [eval₂_mul, ← h1, ← h2, map_mul, map_mul]
    ring
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraGrading
