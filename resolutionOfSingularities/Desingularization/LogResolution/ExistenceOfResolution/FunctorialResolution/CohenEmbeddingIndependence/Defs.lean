import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.LinearCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.TransverseParameterConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.Defs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.columnIdeal (V : Scheme.{u}) {ι : Type} (B : ι → Set V) (x : V) : Ideal (V.presheaf.stalk x) :=
  Ideal.span {a | ∃ m, x ∈ B m ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.VanishesOnColour V B x m a}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.IsIndependentModColumns (V : Scheme.{u}) {ι : Type} (B : ι → Set V) (x : V) {c : ℕ} (e : Fin c → V.presheaf.stalk x) : Prop :=
  ∀ s : Fin c → V.presheaf.stalk x, ∑ i, s i * e i ∈ maximalIdeal (V.presheaf.stalk x) ^ 2 ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.columnIdeal V B x →
    ∀ i, s i ∈ maximalIdeal (V.presheaf.stalk x)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.IndependentColumnsEmbedding (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (x : X.V), x ∈ (X.π.support : Set X.V) →
    ∃ (K : Type u) (_ : Field K) (n : ℕ) (ψ : X.V.presheaf.stalk x →+* MvPowerSeries (Fin n) K), IsLocalHom ψ ∧
      (∀ m, x ∈ X.B m → ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.VanishesOnColour X.V X.B x m a → ψ a = 0) ∧
      ∀ (c : ℕ) (a : Fin c → X.V.presheaf.stalk x), (∀ i, a i ∈ maximalIdeal (X.V.presheaf.stalk x)) →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.IsIndependentModColumns X.V X.B x a → LinearIndependent K (fun i (l : Fin n) => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff l (ψ (a i)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.CohenLinearIndependence (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R], ((p : ℕ) : R) = 0 →
    ∃ (K : Type u) (_ : Field K) (n : ℕ) (ψ : R →+* MvPowerSeries (Fin n) K), IsLocalHom ψ ∧
      ∀ (c : ℕ) (a : Fin c → R), (∀ i, a i ∈ maximalIdeal R) →
        (∀ s : Fin c → R, ∑ i, s i * a i ∈ maximalIdeal R ^ 2 → ∀ i, s i ∈ maximalIdeal R) →
        LinearIndependent K (fun i (l : Fin n) => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff l (ψ (a i)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.StratumRegularQuotient (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (x : X.V), x ∈ (X.π.support : Set X.V) →
    ∃ (R : Type u) (_ : CommRing R) (_ : IsRegularLocalRing R) (π : X.V.presheaf.stalk x →+* R),
      Function.Surjective π ∧ RingHom.ker π = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.columnIdeal X.V X.B x ∧ ((p : ℕ) : R) = 0

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.Defs
