import Foliation.AllRanks.Global.InvariantIdeals.DerivationConjugation

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.RationalCharts

def EtaleNeighbourhoodFibreProducts : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (W : Model k K) (πW : IdealSheaf k K) (V : Model k K), IsOpenInVarietyWithInvertibleBoundary K W πW V →
  ∀ (N : EtaleNeighborhood K V) (Nal : Subalgebra k K → EtaleNeighborhood K V), (∀ R ∈ V, (Nal R).LiesOver R) →
  ∃ (ι : Type u) (A' : ι → Subalgebra k E) (R : ι → Subalgebra k K) (σ : ι → (E ≃ₐ[K] E)),
    (∀ b, R b ∈ V) ∧
    (∀ b, IsEtaleOver N.etaleRing (A' b) ∧ IsIntegrallyClosed (A' b) ∧
      IsEtaleOver ((Nal (R b)).etaleRing.map ((σ b).toAlgHom.restrictScalars k)) (A' b)) ∧
    (∀ b, ∀ J : IdealSheaf k K, IsCoherentIdeal V J →
      spanIn (A' b) (sectionsOnPiece K J N.piece) = spanIn (A' b) (sectionsOnPiece K J (Nal (R b)).piece)) ∧
    (∀ p : Ideal N.etaleRing, p.IsPrime → ∃ b, ∃ q : Ideal (A' b), q.IsPrime ∧
      ∀ x : N.etaleRing, (x ∈ p ↔ ∀ hx : (x : E) ∈ A' b, (⟨x, hx⟩ : A' b) ∈ q))

def AdmissibleCoverCompositum : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (A' A₁ A₂ : Subalgebra k E) (P : Set E), A'.FG → P ⊆ A' →
    IsAdmissibleCover A' A₁ P → IsAdmissibleCover A' A₂ P →
    IsAdmissibleCover A' (normalizationIn A' (fractionFieldIn A₁ ⊔ fractionFieldIn A₂)) P

def GoodCoverAutomorphismTransport : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (σ : E ≃ₐ[K] E) (A A₁ : Subalgebra k E) (P c : Set E), A.FG → K ≤ fractionFieldIn A → P ⊆ A →
    IsGoodAdmissibleCover K F A A₁ P →
    IsGoodAdmissibleCover K F (A.map ((σ.toAlgHom).restrictScalars k)) (A₁.map ((σ.toAlgHom).restrictScalars k))
      ((σ.toAlgHom.restrictScalars k) '' P) ∧
    (IsIntegralClosureStable K F A₁ P c → IsIntegralClosureStable K F (A₁.map ((σ.toAlgHom).restrictScalars k))
      ((σ.toAlgHom.restrictScalars k) '' P) ((σ.toAlgHom.restrictScalars k) '' c))

end Foliation.AllRanks.Global.InvariantIdeals
