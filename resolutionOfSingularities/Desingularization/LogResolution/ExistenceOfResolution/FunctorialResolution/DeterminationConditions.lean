import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichExponentModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeterminationConditions
open AlgebraicGeometry CategoryTheory

universe u

section

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom {W : Scheme.{u}} (φ : W.IdealSheafData → ENNReal) : Prop :=
  (∀ J J' : W.IdealSheafData, φ (J ⊔ J') = min (φ J) (φ J')) ∧
  (∀ J J' : W.IdealSheafData, φ (J * J') = φ J + φ J')

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalHomDeterminedByBase (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (W : Scheme.{u}) (ρ : W ⟶ E.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.IsProperModelMap E ρ →
    ∀ φ φ' : W.IdealSheafData → ENNReal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ' →
      φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E).comap ρ) ≠ ⊤ → (∀ J : E.EE.IdealSheafData, φ (J.comap ρ) = φ' (J.comap ρ)) → φ = φ'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPointExists (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (W : Scheme.{u}) (ρ : W ⟶ E.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.IsProperModelMap E ρ →
    ∀ φ : W.IdealSheafData → ENNReal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ → φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E).comap ρ) ≠ ⊤ → φ ⊥ = ⊤ →
      ∃ w : W, ∀ K : W.IdealSheafData, φ K = ⊤ ↔ w ∈ K.support

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPointDetermines (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (W : Scheme.{u}) (ρ : W ⟶ E.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.IsProperModelMap E ρ →
    ∀ φ φ' : W.IdealSheafData → ENNReal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ' →
      (∀ J : E.EE.IdealSheafData, φ (J.comap ρ) = φ' (J.comap ρ)) →
      ∀ w : W, ρ w ∈ E.EE.basicOpen E.boundaryFunction → (∀ K : W.IdealSheafData, φ K = ⊤ ↔ w ∈ K.support) →
        (∀ K : W.IdealSheafData, φ' K = ⊤ ↔ w ∈ K.support) → φ = φ'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCentreDetermines (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (W : Scheme.{u}) (ρ : W ⟶ E.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.IsProperModelMap E ρ →
    ∀ φ φ' : W.IdealSheafData → ENNReal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ' →
      (∀ J : E.EE.IdealSheafData, φ (J.comap ρ) = φ' (J.comap ρ)) →
      ∀ w c c' : W, ρ w ∈ E.EE.basicOpen E.boundaryFunction → (∀ K : W.IdealSheafData, φ K = ⊤ ↔ w ∈ K.support) →
        (∀ K : W.IdealSheafData, φ' K = ⊤ ↔ w ∈ K.support) → (∀ K : W.IdealSheafData, φ K ≠ 0 ↔ c ∈ K.support) →
        (∀ K : W.IdealSheafData, φ' K ≠ 0 ↔ c' ∈ K.support) → φ = φ'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeterminationConditions
