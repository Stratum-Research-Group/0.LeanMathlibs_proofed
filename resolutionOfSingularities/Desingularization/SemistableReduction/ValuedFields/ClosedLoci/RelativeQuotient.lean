import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.PolynomialIdentity
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.UnipotentGroups

open Polynomial

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {n : ℕ} {b : Fin n → A}

noncomputable def relativeQuotient (b : Fin n → A) : MvPolynomial (Fin n) κ →ₐ[κ] MvPolynomial (Fin n × Fin n) A :=
  MvPolynomial.aeval fun i => ∑ j, MvPolynomial.X (i, j) * MvPolynomial.C (b j)

theorem relationPoly_eval (M : Matrix (Fin n) (Fin n) κ) (F : MvPolynomial (Fin n) κ) :
    MvPolynomial.eval (fun z => algebraMap κ A (M z.1 z.2)) (relativeQuotient b F) =
      MvPolynomial.aeval (fun i => ∑ j, M i j • b j) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [relativeQuotient]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul]
    rw [hp]
    congr 1
    simp [relativeQuotient, Algebra.smul_def]

theorem relation_apply (hb : LinearIndependent κ b) (Mon : Set (Matrix (Fin n) (Fin n) κ))
    (hMon : ∀ M ∈ Mon, ∃ g : A ≃ₐ[κ] A, (∀ i, g (b i) ∈ Submodule.span κ (Set.range b)) ∧ matrix hb g = M)
    (γt : Matrix (Fin n) (Fin n) κ)
    (hZ : ∀ f : MvPolynomial (Fin n × Fin n) κ, (∀ M ∈ Mon, MvPolynomial.eval (fun z => M z.1 z.2) f = 0) →
      MvPolynomial.eval (fun z => γt z.1 z.2) f = 0)
    (F : MvPolynomial (Fin n) κ) (hF : MvPolynomial.aeval b F = 0) :
    MvPolynomial.aeval (fun i => ∑ j, γt i j • b j) F = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff κ _).1
  intro l
  have h := hZ (∑ d ∈ (relativeQuotient b F).support, MvPolynomial.monomial d (l ((relativeQuotient b F).coeff d))) (by
    intro M hM
    obtain ⟨g, hg, rfl⟩ := hMon M hM
    rw [mulVec_lambda, relationPoly_eval]
    have e : (fun i => ∑ j, matrix hb g i j • b j) = fun i => g (b i) :=
      funext fun i => (matrix_apply hb g hg i).symm
    rw [e]
    have : MvPolynomial.aeval (fun i => g (b i)) F = (g : A →ₐ[κ] A) (MvPolynomial.aeval b F) := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
    rw [this, hF, map_zero, map_zero])
  rw [mulVec_lambda, relationPoly_eval] at h
  exact h

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.UnipotentGroups
