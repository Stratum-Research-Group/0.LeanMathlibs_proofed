import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsUnimodularPiecewiseLinear (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (g : (ℕ → ℚ) → ℚ) : Prop :=
  (∀ t ∈ c.positiveOrthant, 0 ≤ g t) ∧ ∃ (F : Finset (ℕ → ℚ)) (hF : F.Nonempty), (∀ t ∈ c.positiveOrthant, g t = F.inf' hF (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l t)) ∧
    ∀ l ∈ F, ∃ R, c.IsUnimodularBasis R ∧ {t | t ∈ c.positiveOrthant ∧ g t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l t} = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (R : Finset (ℕ → ℚ)) : Prop :=
  R.card = c.support.card ∧ (↑R ⊆ c.dualLattice ∩ c.positiveOrthant) ∧ LinearIndependent ℚ (fun r : R => (r : ℕ → ℚ))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (R : Finset (ℕ → ℚ)) : Prop :=
  ∀ t ∈ c.dualLattice, t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R → ∃ n : (ℕ → ℚ) → ℕ, t = ∑ r ∈ R, (n r : ℚ) • r

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsCellularPiecewiseLinear (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (g : (ℕ → ℚ) → ℚ) : Prop :=
  (∀ t ∈ c.positiveOrthant, 0 ≤ g t) ∧ ∃ (F : Finset (ℕ → ℚ)) (hF : F.Nonempty), (∀ t ∈ c.positiveOrthant, g t = F.inf' hF (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l t)) ∧
    ∀ l ∈ F, ∃ R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c R ∧ {t | t ∈ c.positiveOrthant ∧ g t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l t} = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R ∧
      ∀ R' ⊆ R, (∃ j ∈ c.support, ∀ r ∈ R', r j = 0) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints c R'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.TentExtension : Prop :=
  ∀ c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone, c.IsAdmissible → ∀ ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ,
    (∀ B ⊂ c.support, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsUnimodularPiecewiseLinear (c.face B) (ψ (c.face B))) →
    (∀ B ⊂ c.support, ∀ B' ⊆ B, ∀ t ∈ c.positiveOrthant, (∀ j ∉ B', t j = 0) → ψ (c.face B) t = ψ (c.face B') t) →
    ∃ g, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsCellularPiecewiseLinear c g ∧ ∀ B ⊂ c.support, ∀ t ∈ c.positiveOrthant, (∀ j ∉ B, t j = 0) → g t = ψ (c.face B) t

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.InteriorUnimodularRefinement : Prop :=
  ∀ c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone, c.IsAdmissible → ∀ g : (ℕ → ℚ) → ℚ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsCellularPiecewiseLinear c g →
    ∃ g', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsUnimodularPiecewiseLinear c g' ∧ ∀ t ∈ c.positiveOrthant, (∃ j ∈ c.support, t j = 0) → g' t = g t

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
