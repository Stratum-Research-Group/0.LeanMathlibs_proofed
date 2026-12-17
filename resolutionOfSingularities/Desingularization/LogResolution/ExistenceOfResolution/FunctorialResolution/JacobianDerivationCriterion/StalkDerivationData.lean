import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.IndependentColumns
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.StratificationData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.StalkDerivationData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.HasStalkDerivationDatum (V : Scheme.{u}) {ι : Type} (B : ι → Set V) (x : V) (I : V.IdealSheafData) (N n M : ℕ)
    (AAx : Matrix (Fin M) (Fin n) (V.presheaf.stalk x)) (gx : Fin M → V.presheaf.stalk x) (τx : V.presheaf.stalk x) : Prop :=
  ∃ (Oy : Type u) (_ : CommRing Oy) (_ : IsDomain Oy) (_ : IsLocalRing Oy) (ev : V.presheaf.stalk x →+* Oy)
    (D : V.presheaf.stalk x → (Fin n → Oy)) (w : Oy) (r : Fin M → Fin n → Oy),
    IsLocalHom ev ∧ IsUnit w ∧ (∀ a b, ev b = 0 → D (a * b) = ev a • D b) ∧
    (∀ a b, ev a = 0 → ev b = 0 → D (a + b) = D a + D b) ∧
    ev τx ≠ 0 ∧ ev τx ∈ maximalIdeal Oy ∧ (∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection V I x a → ev a = 0) ∧
    (∀ a, ev a = 0 → a ∈ maximalIdeal (V.presheaf.stalk x) ^ 2 ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.columnIdeal V B x → ∀ i, D a i ∈ maximalIdeal Oy) ∧
    ∀ k i, D (gx k) i = ev τx ^ N * w * (ev (AAx k i) + ev τx ^ (N - 1) * r k i)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.StalkDerivationData
