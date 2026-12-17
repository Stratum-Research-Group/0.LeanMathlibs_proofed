import Foliation.Curves.GlobalStep.ResolutionAssemblyStatements
import Foliation.Curves.GlobalStep.GradedVarietyWithBoundaryDefs

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels GlobalStep

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def maximalIdealSqSet {L : Type u} [Field L] [Algebra k L] (S : Subalgebra k L) : Set L :=
  ((↑) : S → L) '' ((maximalIdealOf k S ^ 2 : Ideal S) : Set S)

def IsVeryGood (D : Derivation k K K) (X W : Model k K) (y : Subalgebra k K) : Prop :=
  y ∈ W ∧ ∃ R₀ ∈ X, Dominates y R₀ ∧
    (InLogCanonicalLocus k D R₀ ∨
      ∃ l : K, IsLocalGeneratorAt k D R₀ l ∧
      ∃ fπ : K, fπ ≠ 0 ∧ pullback X (nonGoodLocusIdeal D X) y = spanIn y {fπ} ∧
      ∃ (r' m : ℕ) (G : Fin r' → K), 0 < r' ∧ 0 < m ∧ (∀ i, G i ∈ y) ∧
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
        (n : Fin r' → L) (ζ : L),
        (∀ i, n i ^ m = algebraMap K L (G i)) ∧ IsPrimitiveRoot ζ m ∧
        IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤ ∧
        ∃ (a : Fin r' → ℕ) (c0 : Fin r' → ℤ), (∀ i, 0 < a i) ∧
        ∀ (Ot : Subalgebra k L),
          (Ot : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ y) ∧ p.eval₂ (algebraMap K L) x = 0} →

          (∃ u : L, u ≠ 0 ∧ u ∈ Ot ∧ u⁻¹ ∈ Ot ∧ algebraMap K L fπ = u * ∏ i, n i ^ a i) ∧
          ∀ M : Ideal Ot, M.IsMaximal →

            IsRegularLocalRing (localizationAt Ot M) ∧

            (∀ i, n i ∈ localizationAt Ot M ∧ IsNonunitIn ((localizationAt Ot M : Subalgebra k L) : Set L) (n i)) ∧
            (∀ c : Fin r' → L, (∀ i, c i ∈ localizationAt Ot M) → (∑ i, c i * n i) ∈ maximalIdealSqSet (localizationAt Ot M) →
              ∀ i, IsNonunitIn ((localizationAt Ot M : Subalgebra k L) : Set L) (c i)) ∧

            ∀ δ : Derivation k L L, (∀ a' : K, δ (algebraMap K L a') = algebraMap K L (l * D a')) →
              let θ : L → L := fun x => (∏ i, n i ^ c0 i)⁻¹ * δ x
              (∀ s ∈ localizationAt Ot M, θ s ∈ localizationAt Ot M) ∧
              (∀ i, ∃ c ∈ localizationAt Ot M, θ (n i) = n i * c) ∧
              IsLogCanonicalAt k (localizationAt Ot M) θ)

def VeryGoodLocusIsOpenAndPreGood : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
      IsPreGood D (spaceOfAffineCharts AX) W {y | IsVeryGood D (spaceOfAffineCharts AX) W y}

def ExistsFrameModelVeryGoodAtCentre : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (hW : IsNormalVariety W) (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β), IsCosupportedIn W β (pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) →
    ∀ w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints, IsVeryGood D (spaceOfAffineCharts AX) W w.R →
      ∃ W₁ : Model k K, (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W₁ ∧
        ∃ y₁ ∈ W₁, w.HasCenter y₁ ∧ IsVeryGood D (spaceOfAffineCharts AX) W₁ y₁

def ExistsFrameModelVeryGoodAtCentreGeneric : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (hW : IsNormalVariety W) (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β), IsCosupportedIn W β (pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) →
    ∀ w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints, w.R = ⊤ → IsVeryGood D (spaceOfAffineCharts AX) W w.R →
      ∃ W₁ : Model k K, (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W₁ ∧
        ∃ y₁ ∈ W₁, w.HasCenter y₁ ∧ IsVeryGood D (spaceOfAffineCharts AX) W₁ y₁

def ExistsFrameModelVeryGoodAtCentreNonGeneric : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (hW : IsNormalVariety W) (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β), IsCosupportedIn W β (pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) →
    ∀ w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints, w.R ≠ ⊤ → IsVeryGood D (spaceOfAffineCharts AX) W w.R →
      ∃ W₁ : Model k K, (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W₁ ∧
        ∃ y₁ ∈ W₁, w.HasCenter y₁ ∧ IsVeryGood D (spaceOfAffineCharts AX) W₁ y₁

theorem existsFrameModelVeryGoodAtCentre_of_generic_nonGeneric (hW : ExistsFrameModelVeryGoodAtCentreGeneric.{u}) (hT : ExistsFrameModelVeryGoodAtCentreNonGeneric.{u}) : ExistsFrameModelVeryGoodAtCentre.{u} := by
  intro k K _ _ _ _ D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hvg
  by_cases h : w.R = ⊤
  · exact hW k K D hD sX AX hX hs W hWm hWv β hβ hβZ w hw h hvg
  · exact hT k K D hD sX AX hX hs W hWm hWv β hβ hβZ w hw h hvg

def BlowupOfModelIsModel : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ J : IdealSheaf k K, IsCoherentIdeal W J → IsCosupportedIn W J (pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) →
      IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) (normalizedBlowup W J)

def PreGoodNeighbourhoodOfStrictTransform : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ ξ ∈ W, IsVeryGood D (spaceOfAffineCharts AX) W ξ →
      ∃ (J : IdealSheaf k K) (W' : Model k K), IsCoherentIdeal W J ∧
        (∀ R ∈ W, R ≤ ξ → IsVeryGood D (spaceOfAffineCharts AX) W R → (1 : K) ∈ J R) ∧
        (∀ R ∈ W, ¬ R ≤ ξ → (1 : K) ∈ J R) ∧
        W' = normalizedBlowup W J ∧ IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W' ∧ ξ ∈ W' ∧
        ∃ V : Model k K, IsPreGood D (spaceOfAffineCharts AX) W' V ∧ ∀ R' ∈ W', R' ≤ ξ → R' ∈ V

def GenericPointVeryGood : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
      (⊤ : Subalgebra k K) ∈ W ∧ IsVeryGood D (spaceOfAffineCharts AX) W ⊤

theorem modelDominatedByPreGoodModel_of_preGoodNeighbourhood (hLOC : PreGoodNeighbourhoodOfStrictTransform.{u}) (hG : GenericPointVeryGood.{u}) : ModelDominatedByPreGoodModel.{u} := by
  intro k K _ _ _ _ D hD sX AX hX hs W hW
  obtain ⟨htop, hvg⟩ := hG k K D hD sX AX hX hs W hW
  obtain ⟨J, W', -, -, -, -, hW', -, V, hV, hcov⟩ := hLOC k K D hD sX AX hX hs W hW ⊤ htop hvg
  refine ⟨W', hW', ?_⟩
  have hVW : V = W' := by
    apply le_antisymm
    · exact hV.1.1
    · intro R' hR'
      exact hcov R' hR' le_top
  rw [← hVW]
  exact hVW ▸ hV

end Foliation.Curves.GlobalStep
