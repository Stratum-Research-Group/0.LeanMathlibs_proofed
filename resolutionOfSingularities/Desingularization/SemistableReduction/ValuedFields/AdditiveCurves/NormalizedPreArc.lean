import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Arc
open scoped NNReal
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

def SmallSet {P : Type u} [NormedField P] [IsUltrametricDist P] (M : Set P) : Prop :=
  Cardinal.aleph0 < Cardinal.mk (residue P) ∧ Cardinal.mk M < Cardinal.mk (residue P)

variable (k : Type u) [Field k] (p : ℕ)

def IsNormalizedUniformizer : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), IsValuedFunctionFieldOverGround k v → IsBroad k v →
    ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], LargeAction k P →
    ∀ (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ) (M : IntermediateField k P),
      (∀ g, ‖η g‖ = v g) → IsArc η φ Λ → (∀ g, η g ∈ M) →
      SmallSet ((M : Set P) ∪ Set.range fun x : K × ℕ => PowerSeries.coeff x.2 (φ x.1)) →
      (∀ h : P ≃ₐ[k] P, IsIsoOver (M : Set P) h → ∃ c : ℝ, c < 1 ∧ IsStabilizedBy η φ Λ h c) →
      ∃ c : ℝ, c < 1 ∧ ∀ h : P ≃ₐ[k] P, IsIsoOver (M : Set P) h → IsStabilizedBy η φ Λ h c

def IsNormalizedPreArc {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0) : Prop :=
  ∃ (P : Type u) (_ : NormedField P) (_ : IsUltrametricDist P) (_ : Algebra k P) (_ : Fact p.Prime)
    (_ : CharP P p) (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ)
    (F : IntermediateField k P) (N : Subfield P) (a : ℕ),
    LargeAction k P ∧ (∀ g, ‖η g‖ = v g) ∧ IsArc η φ Λ ∧ IsNonzero η φ Λ ∧ GroupAt η φ Λ ∧
    η.fieldRange ≤ F ∧ F.toSubfield ≤ N ∧ power p a F.toSubfield ≤ η.fieldRange.toSubfield ∧
    (∀ D, TensorIso (power p D F.toSubfield) F.toSubfield (power p D N)) ∧
    RowsClose η φ Λ ((η.fieldRange.toSubfield ⊔ power p a N : Subfield P) : Set P) ∧
    SmallSet ((F : Set P) ∪ Set.range fun x : K × ℕ => PowerSeries.coeff x.2 (φ x.1)) ∧
    ∀ h : P ≃ₐ[k] P, IsIsoOver (F : Set P) h → ∃ c : ℝ, c < 1 ∧ IsStabilizedBy η φ Λ h c

def NormalizedPreArcToAction : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), IsValuedFunctionFieldOverGround k v → IsBroad k v →
    IsNormalizedPreArc k p v → PolynomialAction k v

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
