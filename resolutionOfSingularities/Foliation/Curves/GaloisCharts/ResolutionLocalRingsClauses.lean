import Foliation.Curves.GaloisCharts.PiecesGaloisChartsResolution

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

def ResolutionLocalRingsContainBase : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG),
    HasFractionField k Dd → IsIntegrallyClosed Dd →
    ∀ O ∈ resolutionLocalRings R k Dd hD, Dd ≤ O

def ResolutionLocalRingsSeparated : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG),
    HasFractionField k Dd → IsIntegrallyClosed Dd →
    ∀ V : ValuationSubring L, IsValuationRingOver k V → ∀ O₁ ∈ resolutionLocalRings R k Dd hD, ∀ O₂ ∈ resolutionLocalRings R k Dd hD,
        RingDominates (O₁ : Set L) (V : Set L) → RingDominates (O₂ : Set L) (V : Set L) → O₁ = O₂

def ResolutionLocalRingsComplete : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG),
    HasFractionField k Dd → IsIntegrallyClosed Dd →
    ∀ V : ValuationSubring L, IsValuationRingOver k V → (Dd : Set L) ⊆ V →
        ∃ O ∈ resolutionLocalRings R k Dd hD, RingDominates (O : Set L) (V : Set L)

def ResolutionLocalRingsRegular : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG),
    HasFractionField k Dd → IsIntegrallyClosed Dd →
    ∀ O ∈ resolutionLocalRings R k Dd hD, IsRegularLocalRing O

def ResolutionIsoOverSmoothLocus : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG),
    HasFractionField k Dd → IsIntegrallyClosed Dd →
    ∀ (P : Ideal Dd), P.IsPrime → (∃ f : Dd, f ∉ P ∧ Algebra.Smooth k (awaySubalgebra k Dd (f : L))) →
      ∀ O₀ : Subalgebra k L, (O₀ : Set L) = localizationSet k Dd P →
        O₀ ∈ resolutionLocalRings R k Dd hD ∧
        ∀ O ∈ resolutionLocalRings R k Dd hD, RingDominates (O₀ : Set L) (O : Set L) → O = O₀

def ResolutionLocalRingsDerivationStable : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG),
    HasFractionField k Dd → IsIntegrallyClosed Dd →
    ∀ δ : Derivation k L L, (∀ a ∈ Dd, δ a ∈ Dd) → ∀ O ∈ resolutionLocalRings R k Dd hD, ∀ a ∈ O, δ a ∈ O

def ResolutionLocalRingsAutStable : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG),
    HasFractionField k Dd → IsIntegrallyClosed Dd →
    ∀ σ : L ≃ₐ[k] L, Dd.map σ.toAlgHom = Dd →
        ∀ O ∈ resolutionLocalRings R k Dd hD, O.map σ.toAlgHom ∈ resolutionLocalRings R k Dd hD

def ResolutionEquivariantSmoothAffineCover : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG),
    HasFractionField k Dd → IsIntegrallyClosed Dd →
    ∀ H : Subgroup (L ≃ₐ[k] L), Finite H → (∀ σ ∈ H, Dd.map σ.toAlgHom = Dd) →
      ∃ (n : ℕ) (E : Fin n → Subalgebra k L),
        (∀ q, Dd ≤ E q ∧ (E q).FG ∧ Algebra.Smooth k (E q) ∧ (∀ σ ∈ H, (E q).map σ.toAlgHom = E q) ∧
          ∀ δ : Derivation k L L, (∀ a ∈ Dd, δ a ∈ Dd) → ∀ a ∈ E q, δ a ∈ E q) ∧
        ∀ O : Subalgebra k L, O ∈ resolutionLocalRings R k Dd hD ↔ ∃ q, IsLocalRingOfPiece k (E q) O

def FiniteSetsInAffineOpen (X : Scheme.{u}) : Prop :=
  ∀ S : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ S, x ∈ U

def BlowupPreservesFiniteSetsInAffine : Prop :=
  ∀ (X X' : Scheme.{u}) (π : X' ⟶ X) (I : X.IdealSheafData), IsLocallyNoetherian X →
    Desingularization.Blowup.IsBlowupAlongIdealSheaf π I → FiniteSetsInAffineOpen X → FiniteSetsInAffineOpen X'

theorem resolutionLocalRingsProperties_of_clauses (h0 : ResolutionLocalRingsContainBase.{u}) (h1 : ResolutionLocalRingsSeparated.{u}) (h2 : ResolutionLocalRingsComplete.{u}) (h3 : ResolutionLocalRingsRegular.{u}) (h4 : ResolutionIsoOverSmoothLocus.{u})
    (h5 : ResolutionLocalRingsDerivationStable.{u}) (h6 : ResolutionLocalRingsAutStable.{u}) (h7 : ResolutionEquivariantSmoothAffineCover.{u}) : ResolutionLocalRingsProperties.{u} := by
  intro R hR k L _ _ _ _ Dd hD hF hI
  exact ⟨h0 R hR k L Dd hD hF hI, h1 R hR k L Dd hD hF hI, h2 R hR k L Dd hD hF hI, h3 R hR k L Dd hD hF hI,
    h4 R hR k L Dd hD hF hI, h5 R hR k L Dd hD hF hI, h6 R hR k L Dd hD hF hI, h7 R hR k L Dd hD hF hI⟩

end Foliation.Curves.GaloisCharts
