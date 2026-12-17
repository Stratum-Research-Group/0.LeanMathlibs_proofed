import Desingularization.LogResolution.UniformizationStates.ConvergentArcs
open scoped NNReal
open Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

def HasLargeResidueField {P : Type u} [NormedField P] [IsUltrametricDist P] (M : Set P) : Prop :=
  Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Cardinal.mk M < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)

variable (k : Type u) [Field k] (p : ℕ)

def UniformStabilityOfCardinality : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), IsPFiniteValued k v → HasBoundedDerivations k v →
    ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
    ∀ (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ) (M : IntermediateField k P),
      (∀ g, ‖η g‖ = v g) → IsConvergentArc η φ Λ → (∀ g, η g ∈ M) →
      HasLargeResidueField ((M : Set P) ∪ Set.range fun x : K × ℕ => PowerSeries.coeff x.2 (φ x.1)) →
      (∀ h : P ≃ₐ[k] P, IsIsometryFixing (M : Set P) h → ∃ c : ℝ, c < 1 ∧ IsStabilizedWithin η φ Λ h c) →
      ∃ c : ℝ, c < 1 ∧ ∀ h : P ≃ₐ[k] P, IsIsometryFixing (M : Set P) h → IsStabilizedWithin η φ Λ h c

def ArcDatumOfCardinality {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0) : Prop :=
  ∃ (P : Type u) (_ : NormedField P) (_ : IsUltrametricDist P) (_ : Algebra k P) (_ : Fact p.Prime)
    (_ : CharP P p) (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ)
    (F : IntermediateField k P) (N : Subfield P) (a : ℕ),
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P ∧ (∀ g, ‖η g‖ = v g) ∧ IsConvergentArc η φ Λ ∧ IsNonNullArc η φ Λ ∧ ArcGroupLawAt η φ Λ ∧
    η.fieldRange ≤ F ∧ F.toSubfield ≤ N ∧ frobeniusPowImage p a F.toSubfield ≤ η.fieldRange.toSubfield ∧
    (∀ D, IsTensorNorm (frobeniusPowImage p D F.toSubfield) F.toSubfield (frobeniusPowImage p D N)) ∧
    ArcRowsNear η φ Λ ((η.fieldRange.toSubfield ⊔ frobeniusPowImage p a N : Subfield P) : Set P) ∧
    HasLargeResidueField ((F : Set P) ∪ Set.range fun x : K × ℕ => PowerSeries.coeff x.2 (φ x.1)) ∧
    ∀ h : P ≃ₐ[k] P, IsIsometryFixing (F : Set P) h → ∃ c : ℝ, c < 1 ∧ IsStabilizedWithin η φ Λ h c

def PolyActOfArcDatumCardinality : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), IsPFiniteValued k v → HasBoundedDerivations k v →
    ArcDatumOfCardinality k p v → PolynomialAction k v

end Desingularization.LogResolution.AlgClosedValuedFields
