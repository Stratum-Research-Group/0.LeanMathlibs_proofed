import Desingularization.CompleteValuedFields.AdditiveRelation

namespace Desingularization.NonarchimedeanAnalysis.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ]

def IsAdditiveCurveInClosure {n : ℕ} (A : AddSubgroup (Fin n → κ)) (c : Fin n → κ[X]) : Prop :=
  c ≠ 0 ∧ (∀ i, IsAdditive (c i)) ∧ ∀ f : MvPolynomial (Fin n) κ, (∀ x ∈ A, MvPolynomial.eval x f = 0) →
    ∀ a : κ, MvPolynomial.eval (fun i => (c i).eval a) f = 0

noncomputable def evalTuple {n : ℕ} (ψ : Fin n → MvPolynomial (Fin n) κ) (y : Fin n → κ) : Fin n → κ :=
  fun k => MvPolynomial.eval y (ψ k)

lemma exists_eval_ne_zero_of_ne_zero [Infinite κ] {n : ℕ} {c : Fin n → κ[X]} (hc : c ≠ 0) :
    ∃ a : κ, (fun i => (c i).eval a) ≠ 0 := by
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  by_contra h
  push Not at h
  apply hk
  apply Polynomial.funext
  intro a
  have := congrFun (h a) k
  simpa using this

lemma infinite_map_of_injective {n : ℕ} (A : AddSubgroup (Fin n → κ)) (φ : (Fin n → κ) →+ (Fin n → κ))
    (hφ : Function.Injective φ) (hA : (A : Set (Fin n → κ)).Infinite) :
    ((A.map φ : AddSubgroup (Fin n → κ)) : Set (Fin n → κ)).Infinite := by
  rw [AddSubgroup.coe_map]
  exact hA.image hφ.injOn

lemma isAdditiveCurveInClosure_of_map [Infinite κ] {n : ℕ} (A : AddSubgroup (Fin n → κ))
    (φ : (Fin n → κ) →+ (Fin n → κ)) (ψ : Fin n → MvPolynomial (Fin n) κ)
    (h1 : ∀ x, evalTuple ψ (φ x) = x) (h2 : ∀ y, φ (evalTuple ψ y) = y)
    (hadd : ∀ y z, evalTuple ψ (y + z) = evalTuple ψ y + evalTuple ψ z)
    (c' : Fin n → κ[X]) (hc' : IsAdditiveCurveInClosure (A.map φ) c') :
    IsAdditiveCurveInClosure A (fun k => MvPolynomial.aeval c' (ψ k)) := by
  obtain ⟨hc0, hcadd, hcf⟩ := hc'
  have hev : ∀ a, (fun k => (MvPolynomial.aeval c' (ψ k)).eval a) =
      evalTuple ψ (fun i => (c' i).eval a) := by
    intro a; ext k; simp only [evalTuple, eval_aeval_polynomial]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hc0
    apply ha
    have h3 := congrArg φ (hev a)
    rw [h2] at h3
    have hz : (fun k => (MvPolynomial.aeval c' (ψ k)).eval a) = 0 := by
      ext k; rw [show MvPolynomial.aeval c' (ψ k) = 0 from congrFun h k]; simp
    rw [← h3, hz, map_zero]
  · intro k a b
    have := congrFun (hev (a + b)) k
    rw [this, congrFun (hev a) k, congrFun (hev b) k]
    have e : (fun i => (c' i).eval (a + b)) = (fun i => (c' i).eval a) + (fun i => (c' i).eval b) := by
      ext i; simp [hcadd i a b]
    rw [e, hadd]; rfl
  · intro f hf a
    have h3 := hcf (MvPolynomial.aeval ψ f) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.mp hx
      rw [eval_aeval_mvPolynomial]
      show MvPolynomial.eval (evalTuple ψ (φ y)) f = 0
      rw [h1]; exact hf y hy) a
    rw [eval_aeval_mvPolynomial] at h3
    rw [hev a]; exact h3

end Desingularization.NonarchimedeanAnalysis.AdditiveCurves
