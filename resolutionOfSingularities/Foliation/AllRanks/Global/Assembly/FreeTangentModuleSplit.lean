import Foliation.AllRanks.Global.Assembly.KummerChartLayerStatements

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries

universe u

namespace Foliation.AllRanks.Global.Assembly

def FreeTangentModuleHypotheses (R : Hironaka.ResolutionRule.{u}) (P : PrincipalizationRule.{u}) (k E : Type u) [Field k] [CharZero k]
    [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (L : IntermediateField k E) (D : Subalgebra k E) (hD : D.FG) (f : D)
    (Bq : Subalgebra k E) (r : ℕ) (x : Fin r → Bq) : Prop :=
  Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R ∧ IsGoodPrincipalizationRule P ∧ Algebra.IsAlgebraic K E ∧ (∀ δ ∈ F, ∀ δ' ∈ F, ⁅δ, δ'⁆ ∈ F) ∧ K ≤ L ∧
  IsIntegrallyClosed D ∧ D ≤ L.toSubalgebra ∧ (∀ z ∈ L, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z = a / b) ∧ IsAutomorphismStable K D ∧
  f ≠ 0 ∧ (∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, σ (f : E) = u * f) ∧
  (∀ Pr : Ideal D, Pr.IsPrime → f ∉ Pr → ∃ g : D, g ∉ Pr ∧ Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k D (g : E))) ∧
  InvariantIdeals.IsFoliationGood K F D {(f : E)} ∧
  (∀ (p : Ideal D) [p.IsMaximal], f ∉ p → IsStronglyGood (localizeDerivationModule (logFoliationOn K F D (Fin.elim0 : Fin 0 → D)) p)) ∧
  D ≤ Bq ∧ Bq.FG ∧ Algebra.Smooth k Bq ∧
  (∀ O, Curves.GaloisCharts.IsLocalRingOfPiece k Bq O → O ∈ principalizedResolutionLocalRings R P k D hD f) ∧
  (∀ Q : Ideal Bq, Q.IsPrime → ((∃ a ∈ Q, (a : E) = (f : E)) ↔ ∃ l, x l ∈ Q)) ∧
  (∀ p : Ideal Bq, p.IsMaximal → IsSncAt x p)

def TangentFormsPreserveChartRing : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}) (P : PrincipalizationRule.{u}) (k E : Type u) [Field k] [CharZero k]
    [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (L : IntermediateField k E) (D : Subalgebra k E) (hD : D.FG) (f : D)
    (Bq : Subalgebra k E) (r : ℕ) (x : Fin r → Bq),
    FreeTangentModuleHypotheses R P k E K F L D hD f Bq r x →
    ∀ θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F D {(f : E)}, ∀ b ∈ Bq, θ b ∈ Bq

def TangentFormsLogarithmicAlongBoundary : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}) (P : PrincipalizationRule.{u}) (k E : Type u) [Field k] [CharZero k]
    [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (L : IntermediateField k E) (D : Subalgebra k E) (hD : D.FG) (f : D)
    (Bq : Subalgebra k E) (r : ℕ) (x : Fin r → Bq),
    FreeTangentModuleHypotheses R P k E K F L D hD f Bq r x →
    ∀ θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F D {(f : E)}, ∀ l, ∃ b ∈ Bq, θ (x l : E) = b * x l

def TangentModuleSpannedByForms : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}) (P : PrincipalizationRule.{u}) (k E : Type u) [Field k] [CharZero k]
    [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (L : IntermediateField k E) (D : Subalgebra k E) (hD : D.FG) (f : D)
    (Bq : Subalgebra k E) (r : ℕ) (x : Fin r → Bq),
    FreeTangentModuleHypotheses R P k E K F L D hD f Bq r x →
    ∀ V ∈ logFoliationOn K F Bq x, ∃ (n : ℕ) (c : Fin n → E) (δ : Fin n → Derivation k E E),
      (∀ j, c j ∈ Bq) ∧ (∀ j, δ j ∈ InvariantIdeals.foliationLogDerivationExtensions K F D {(f : E)}) ∧
      ∀ b : Bq, ((V b : Bq) : E) = ∑ j, c j * δ j (b : E)

def TangentModuleStronglyGoodAtMaximal : Prop :=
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
    ∀ (p : Ideal Bq) [p.IsMaximal], IsStronglyGood (localizeDerivationModule (logFoliationOn K F Bq x) p)

end Foliation.AllRanks.Global.Assembly
