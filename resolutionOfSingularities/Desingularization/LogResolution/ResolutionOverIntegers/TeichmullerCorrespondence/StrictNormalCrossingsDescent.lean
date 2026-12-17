import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ReesSpecialization
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

def IsPartOfRegularSystemOfParameters {R : Type u} [CommRing R] [IsLocalRing R] {s : ℕ} (x : Fin s → R) : Prop :=
  ∃ h : ∀ l, x l ∈ maximalIdeal R,
    LinearIndependent (ResidueField R) (fun l => (maximalIdeal R).toCotangent ⟨x l, h l⟩)

def DvdMonomialIsUnitMulMonomial : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsRegularLocalRing R] (s : ℕ) (x : Fin s → R) (b : Fin s → ℕ) (d : R),
    IsPartOfRegularSystemOfParameters x → d ∣ ∏ l, x l ^ b l → ∃ (μ : Fin s → ℕ) (w : R), IsUnit w ∧ d = w * ∏ l, x l ^ μ l ∧ ∀ l, μ l ≤ b l

def SncPrincipalIffRegularMonomial (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (X : PointSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K),
    IsNormalVariety X → R ∈ X → IsCoherentIdeal X π → (1 : K) ∉ π R →
    (IsStrictNormalCrossingsPrincipal π R ↔ ∃ (_ : IsLocalRing R) (_ : IsRegularLocalRing R) (s : ℕ) (x : Fin s → R) (α : Fin s → ℕ),
      IsPartOfRegularSystemOfParameters x ∧ (∀ l, 1 ≤ α l) ∧ π R = spanIn R {((∏ l, x l ^ α l : R) : K)})

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
