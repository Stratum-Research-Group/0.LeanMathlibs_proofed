import Mathlib

universe u v

namespace Foliation.Algebra

def EssentiallyEtale (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∃ (E : Type v) (_ : CommRing E) (_ : Algebra A E), Algebra.Etale A E ∧
    ∃ (q : Ideal E) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[A] B)

def LocalIndEtale (P : Type u) (R : Type v) [CommRing P] [CommRing R] [Algebra P R] : Prop :=
  IsLocalHom (algebraMap P R) ∧
    ∃ (ι : Type v) (Rα : ι → Subalgebra P R), Directed (· ≤ ·) Rα ∧ (∀ r : R, ∃ i, r ∈ Rα i) ∧
      ∀ i, IsLocalHom (Rα i).val ∧ EssentiallyEtale P (Rα i)

def integralClosureIn (P : Type u) {K L : Type v} [CommRing P] [Field K] [Field L] [Algebra P K]
    [Algebra P L] [Algebra K L] [IsScalarTower P K L] (F : IntermediateField K L) :
    Subalgebra P L :=
  integralClosure P L ⊓ F.toSubalgebra.restrictScalars P

lemma mem_integralClosureIn {P : Type u} {K L : Type v} [CommRing P] [Field K] [Field L] [Algebra P K]
    [Algebra P L] [Algebra K L] [IsScalarTower P K L] {F : IntermediateField K L} {x : L} :
    x ∈ integralClosureIn P F ↔ IsIntegral P x ∧ x ∈ F := by
  simp [integralClosureIn, mem_integralClosure_iff]

lemma integralClosureIn_mono {P : Type u} {K L : Type v} [CommRing P] [Field K] [Field L] [Algebra P K]
    [Algebra P L] [Algebra K L] [IsScalarTower P K L] {F₁ F₂ : IntermediateField K L}
    (h : F₁ ≤ F₂) : integralClosureIn P F₁ ≤ integralClosureIn P F₂ := fun _ hx =>
  mem_integralClosureIn.2 ⟨(mem_integralClosureIn.1 hx).1, h (mem_integralClosureIn.1 hx).2⟩

end Foliation.Algebra
