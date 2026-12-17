import Foliation.AllRanks.Global.Assembly.KummerChartLayerStatements

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts

universe u

namespace Foliation.AllRanks.Global.Assembly

def ResolvedLocalRingsContainBase : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E),
    Algebra.IsAlgebraic K E →
  ∀ (D : Subalgebra k E) (hD : D.FG), IsIntegrallyClosed D → IsAutomorphismStable K D →
  ∀ f : D, f ≠ 0 → (∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, σ (f : E) = u * f) →
    (∀ O ∈ principalizedResolutionLocalRings R P k D hD f, D ≤ O)

def ResolvedLocalRingsInFractionField : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E),
    Algebra.IsAlgebraic K E →
  ∀ (D : Subalgebra k E) (hD : D.FG), IsIntegrallyClosed D → IsAutomorphismStable K D →
  ∀ f : D, f ≠ 0 → (∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, σ (f : E) = u * f) →
    (∀ O ∈ principalizedResolutionLocalRings R P k D hD f, ∀ z ∈ O, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z = a / b)

def ResolvedLocalRingsSeparated : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E),
    Algebra.IsAlgebraic K E →
  ∀ (D : Subalgebra k E) (hD : D.FG), IsIntegrallyClosed D → IsAutomorphismStable K D →
  ∀ f : D, f ≠ 0 → (∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, σ (f : E) = u * f) →
    (∀ V : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ V) →
      ∀ O₁ ∈ principalizedResolutionLocalRings R P k D hD f, ∀ O₂ ∈ principalizedResolutionLocalRings R P k D hD f,
        RingDominates (O₁ : Set E) (V : Set E) → RingDominates (O₂ : Set E) (V : Set E) → O₁ = O₂)

def ResolvedLocalRingsComplete : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E),
    Algebra.IsAlgebraic K E →
  ∀ (D : Subalgebra k E) (hD : D.FG), IsIntegrallyClosed D → IsAutomorphismStable K D →
  ∀ f : D, f ≠ 0 → (∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, σ (f : E) = u * f) →
    (∀ V : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ V) → (D : Set E) ⊆ V →
      ∃ O ∈ principalizedResolutionLocalRings R P k D hD f, RingDominates (O : Set E) (V : Set E))

def ResolvedLocalRingsRegular : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E),
    Algebra.IsAlgebraic K E →
  ∀ (D : Subalgebra k E) (hD : D.FG), IsIntegrallyClosed D → IsAutomorphismStable K D →
  ∀ f : D, f ≠ 0 → (∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, σ (f : E) = u * f) →
    (∀ O ∈ principalizedResolutionLocalRings R P k D hD f, IsRegularLocalRing O)

def ResolvedLocalRingsIsoOffDivisor : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E),
    Algebra.IsAlgebraic K E →
  ∀ (D : Subalgebra k E) (hD : D.FG), IsIntegrallyClosed D → IsAutomorphismStable K D →
  ∀ f : D, f ≠ 0 → (∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, σ (f : E) = u * f) →
    (∀ Pr : Ideal D, Pr.IsPrime → f ∉ Pr → (∃ g : D, g ∉ Pr ∧ Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k D (g : E))) →
      ∀ O₀ : Subalgebra k E, (O₀ : Set E) = localizationSet k D Pr →
        O₀ ∈ principalizedResolutionLocalRings R P k D hD f ∧
        ∀ O ∈ principalizedResolutionLocalRings R P k D hD f, RingDominates (O₀ : Set E) (O : Set E) → O = O₀)

def ResolvedLocalRingsDerivationStable : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E),
    Algebra.IsAlgebraic K E →
  ∀ (D : Subalgebra k E) (hD : D.FG), IsIntegrallyClosed D → IsAutomorphismStable K D →
  ∀ f : D, f ≠ 0 → (∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, σ (f : E) = u * f) →
    (∀ δ : Derivation k E E, (∀ a ∈ D, δ a ∈ D) → (∃ u ∈ D, δ (f : E) = u * f) →
      ∀ O ∈ principalizedResolutionLocalRings R P k D hD f, ∀ a ∈ O, δ a ∈ O)

def ResolvedLocalRingsAutStable : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E),
    Algebra.IsAlgebraic K E →
  ∀ (D : Subalgebra k E) (hD : D.FG), IsIntegrallyClosed D → IsAutomorphismStable K D →
  ∀ f : D, f ≠ 0 → (∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, σ (f : E) = u * f) →
    (∀ σ : E ≃ₐ[k] E, D.map σ.toAlgHom = D → (∃ u ∈ D, σ (f : E) = u * f) →
      ∀ O ∈ principalizedResolutionLocalRings R P k D hD f, O.map σ.toAlgHom ∈ principalizedResolutionLocalRings R P k D hD f)

def ResolvedLocalRingsSmoothStableCover : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E),
    Algebra.IsAlgebraic K E →
  ∀ (D : Subalgebra k E) (hD : D.FG), IsIntegrallyClosed D → IsAutomorphismStable K D →
  ∀ f : D, f ≠ 0 → (∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, σ (f : E) = u * f) →
    ∃ (n : ℕ) (Eq : Fin n → Subalgebra k E) (r : Fin n → ℕ) (x : ∀ q, Fin (r q) → Eq q),
      (∀ q, D ≤ Eq q ∧ (Eq q).FG ∧ Algebra.Smooth k (Eq q) ∧ IsAutomorphismStable K (Eq q) ∧
        ∀ δ : Derivation k E E, (∀ a ∈ D, δ a ∈ D) → (∃ u ∈ D, δ (f : E) = u * f) →
          (∀ a ∈ Eq q, δ a ∈ Eq q) ∧ ∀ l, ∃ b ∈ Eq q, δ (x q l : E) = b * x q l) ∧
      (∀ O : Subalgebra k E, O ∈ principalizedResolutionLocalRings R P k D hD f ↔ ∃ q, Curves.GaloisCharts.IsLocalRingOfPiece k (Eq q) O) ∧
      ∀ q, (∀ Q : Ideal (Eq q), Q.IsPrime →
          ((∃ a ∈ Q, (a : E) = (f : E)) ↔ ∃ l, x q l ∈ Q)) ∧
        (∀ p : Ideal (Eq q), p.IsMaximal → IsSncAt (x q) p) ∧
        ∀ σ : E ≃ₐ[K] E, ∀ l, ∃ w : Eq q, IsUnit w ∧ σ (x q l : E) = w * x q l

theorem principalizedResolutionProperties_of_clauses (h0 : ResolvedLocalRingsContainBase.{u}) (h1 : ResolvedLocalRingsInFractionField.{u}) (h2 : ResolvedLocalRingsSeparated.{u}) (h3 : ResolvedLocalRingsComplete.{u}) (h4 : ResolvedLocalRingsRegular.{u}) (h5 : ResolvedLocalRingsIsoOffDivisor.{u}) (h6 : ResolvedLocalRingsDerivationStable.{u}) (h7 : ResolvedLocalRingsAutStable.{u}) (h8 : ResolvedLocalRingsSmoothStableCover.{u}) : PrincipalizedResolutionProperties.{u} := by
  intro R hR P hP k E _ _ _ _ _ K hK D hD hI hS f hf hσ
  exact ⟨h0 R hR P hP k E K hK D hD hI hS f hf hσ,
    h1 R hR P hP k E K hK D hD hI hS f hf hσ,
    h2 R hR P hP k E K hK D hD hI hS f hf hσ,
    h3 R hR P hP k E K hK D hD hI hS f hf hσ,
    h4 R hR P hP k E K hK D hD hI hS f hf hσ,
    h5 R hR P hP k E K hK D hD hI hS f hf hσ,
    h6 R hR P hP k E K hK D hD hI hS f hf hσ,
    h7 R hR P hP k E K hK D hD hI hS f hf hσ,
    h8 R hR P hP k E K hK D hD hI hS f hf hσ⟩

end Foliation.AllRanks.Global.Assembly
