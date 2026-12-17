import Foliation.Curves.GlobalStep.ModelsAndDeltaDivisor

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels

universe u

def SingularLocusClosedByIdeal : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
      IsNormalVariety (spaceOfAffineCharts AX) ∧ IsCoherentIdeal (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) ∧
      (∀ R ∈ spaceOfAffineCharts AX, (¬ InLogCanonicalLocus k D R ↔ (1 : K) ∉ nonGoodLocusIdeal D (spaceOfAffineCharts AX) R)) ∧
      ∀ R ∈ spaceOfAffineCharts AX, ∃ A : Subalgebra k K, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ spaceOfAffineCharts AX ∧
        ∃ l : K, ∀ R' ∈ spec A, IsLocalGeneratorAt k D R' l

def NormalizedBlowupOfSingularIdealIsModel : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
      IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) (normalizedBlowup (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)))

def ModelDominatedByPreGoodModel : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
      ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
        ∃ W' : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W' ∧ IsPreGood D (spaceOfAffineCharts AX) W' W'

def WholePreGoodModelResolves : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
      ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W → IsPreGood D (spaceOfAffineCharts AX) W W →
        ∃ (sW : ℕ) (AW : Fin sW → Subalgebra k K), IsLogCanonicalModification k D AW AX ∧ NonLogCanonicalLocusIdealInvertible k D AW AX

theorem existsLogCanonicalModificationPrincipalizing_of_preGoodModels (hI : NormalizedBlowupOfSingularIdealIsModel.{u}) (hL : ModelDominatedByPreGoodModel.{u}) (hF : WholePreGoodModelResolves.{u}) :
    ExistsLogCanonicalModificationPrincipalizing.{u} := by
  intro k K _ _ _ _ D hD sX AX hX hs
  obtain ⟨W', hW', hpg⟩ := hL k K D hD sX AX hX hs _ (hI k K D hD sX AX hX hs)
  exact hF k K D hD sX AX hX hs W' hW' hpg

theorem existsLogCanonicalModification_of_preGoodModels (hI : NormalizedBlowupOfSingularIdealIsModel.{u}) (hL : ModelDominatedByPreGoodModel.{u}) (hF : WholePreGoodModelResolves.{u}) :
    ExistsLogCanonicalModification.{u} :=
  existsLogCanonicalModification_of_principalizing (existsLogCanonicalModificationPrincipalizing_of_preGoodModels hI hL hF)

end Foliation.Curves.GlobalStep
