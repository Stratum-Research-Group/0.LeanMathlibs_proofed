import Foliation.AllRanks.Global.Assembly.FreeTangentModuleSplit

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries

universe u

namespace Foliation.AllRanks.Global.Assembly

def TangentModuleStronglyGoodOnBoundary : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}) (P : PrincipalizationRule.{u}) (k E : Type u) [Field k] [CharZero k]
    [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (L : IntermediateField k E) (D : Subalgebra k E) (hD : D.FG) (f : D)
    (Bq : Subalgebra k E) (r : ℕ) (x : Fin r → Bq),
    FreeTangentModuleHypotheses R P k E K F L D hD f Bq r x →
    (∀ θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F D {(f : E)}, (∀ b ∈ Bq, θ b ∈ Bq) ∧ ∀ l, ∃ b ∈ Bq, θ (x l : E) = b * x l) →
    (∀ V ∈ logFoliationOn K F Bq x, ∃ (n : ℕ) (c : Fin n → E) (δ : Fin n → Derivation k E E),
      (∀ j, c j ∈ Bq) ∧ (∀ j, δ j ∈ InvariantIdeals.foliationLogDerivationExtensions K F D {(f : E)}) ∧
      ∀ b : Bq, ((V b : Bq) : E) = ∑ j, c j * δ j (b : E)) →
    Nonempty (Module.Basis (Fin (Module.finrank K F)) Bq (logFoliationOn K F Bq x)) →
    ∀ (p : Ideal Bq) [p.IsMaximal], (∃ a ∈ p, (a : E) = (f : E)) → IsStronglyGood (localizeDerivationModule (logFoliationOn K F Bq x) p)

def TangentModuleStronglyGoodOffBoundary : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}) (P : PrincipalizationRule.{u}) (k E : Type u) [Field k] [CharZero k]
    [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (L : IntermediateField k E) (D : Subalgebra k E) (hD : D.FG) (f : D)
    (Bq : Subalgebra k E) (r : ℕ) (x : Fin r → Bq),
    FreeTangentModuleHypotheses R P k E K F L D hD f Bq r x →
    (∀ θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F D {(f : E)}, (∀ b ∈ Bq, θ b ∈ Bq) ∧ ∀ l, ∃ b ∈ Bq, θ (x l : E) = b * x l) →
    (∀ V ∈ logFoliationOn K F Bq x, ∃ (n : ℕ) (c : Fin n → E) (δ : Fin n → Derivation k E E),
      (∀ j, c j ∈ Bq) ∧ (∀ j, δ j ∈ InvariantIdeals.foliationLogDerivationExtensions K F D {(f : E)}) ∧
      ∀ b : Bq, ((V b : Bq) : E) = ∑ j, c j * δ j (b : E)) →
    Nonempty (Module.Basis (Fin (Module.finrank K F)) Bq (logFoliationOn K F Bq x)) →
    ∀ (p : Ideal Bq) [p.IsMaximal], ¬ (∃ a ∈ p, (a : E) = (f : E)) → IsStronglyGood (localizeDerivationModule (logFoliationOn K F Bq x) p)

theorem tangentModuleStronglyGoodAtMaximal_of_on_off (hOn : TangentModuleStronglyGoodOnBoundary.{u}) (hOff : TangentModuleStronglyGoodOffBoundary.{u}) : TangentModuleStronglyGoodAtMaximal.{u} := by
  intro R P k E _ _ _ _ _ _ K F L D hD f Bq r x H hPL hsp hB p _
  by_cases h : ∃ a ∈ p, (a : E) = (f : E)
  · exact hOn R P k E K F L D hD f Bq r x H hPL hsp hB p h
  · exact hOff R P k E K F L D hD f Bq r x H hPL hsp hB p h

end Foliation.AllRanks.Global.Assembly
