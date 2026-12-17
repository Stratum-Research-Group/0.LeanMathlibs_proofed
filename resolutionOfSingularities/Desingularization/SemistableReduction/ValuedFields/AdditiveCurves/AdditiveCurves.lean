import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FramedPullbackData
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
variable (p : ℕ)

def AdditiveCurve : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [CharP κ p] (n : ℕ) (A : AddSubgroup (Fin n → κ)),
    (A : Set (Fin n → κ)).Infinite → ∃ c : Fin n → Polynomial κ, c ≠ 0 ∧
      (∀ i (a b : κ), (c i).eval (a + b) = (c i).eval a + (c i).eval b) ∧
      ∀ f : MvPolynomial (Fin n) κ, (∀ x ∈ A, MvPolynomial.eval x f = 0) →
        ∀ a : κ, MvPolynomial.eval (fun i => (c i).eval a) f = 0

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
