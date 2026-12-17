import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.StratificationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.LinearCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.StalkDerivationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.JacobianConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.JacobianDataFirstOrderPoints (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (U.I2.comap (U.T2.toBase κ.L')) →
    ∀ x : (U.T2.level κ.L').2.V, x ∈ (U.Ifff.support : Set (U.T2.level κ.L').2.V) →
      x ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) →
    ∀ (U0 : U.firstOpen.V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (M : ℕ) (AA : Matrix (Fin M) (Fin χ.n) Γ(U.firstOpen.V, U0.1))
      (gv : Fin M → Γ(U.firstOpen.V, U0.1)) (τ : Γ(U.firstOpen.V, U0.1)) (Tl : χ.S) (g : Fin M → χ.S)
      (hx : (U.T2.toBase κ.L').base x ∈ U0.1),
      IsOpenImmersion χ.c →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators Er κ.N U.firstOpen U.firstOpenToBase ((U.T2.toBase κ.L').base x) U0 χ M AA gv τ Tl g →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ = (U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.boundaryFunction) →
      (∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection (U.T2.level κ.L').2.V (Er.I.comap U.secondTowerToBase) x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx (gv a))) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.HasStalkDerivationDatum (U.T2.level κ.L').2.V (U.T2.level κ.L').2.B x (Er.I.comap U.secondTowerToBase) κ.N χ.n M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx AA)
        (fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx (gv a)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.JacobianDataDifferentialPowerSeries (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (U.I2.comap (U.T2.toBase κ.L')) →
    ∀ x : (U.T2.level κ.L').2.V, x ∈ (U.Ifff.support : Set (U.T2.level κ.L').2.V) →
      x ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) →
    ∀ (U0 : U.firstOpen.V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (M : ℕ) (AA : Matrix (Fin M) (Fin χ.n) Γ(U.firstOpen.V, U0.1))
      (gv : Fin M → Γ(U.firstOpen.V, U0.1)) (τ : Γ(U.firstOpen.V, U0.1)) (Tl : χ.S) (g : Fin M → χ.S)
      (hx : (U.T2.toBase κ.L').base x ∈ U0.1),
      IsOpenImmersion χ.c →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators Er κ.N U.firstOpen U.firstOpenToBase ((U.T2.toBase κ.L').base x) U0 χ M AA gv τ Tl g →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ = (U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.boundaryFunction) →
      (∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection (U.T2.level κ.L').2.V (Er.I.comap U.secondTowerToBase) x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx (gv a))) →
      ∀ (f0 : Fin (Er.c - 1 + 1) → Fin M) (J : Fin (Er.c - 1 + 1) → Fin χ.n), StrictMono f0 → StrictMono J →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal (Er.c - 1) κ.h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx AA) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ) =
          Ideal.span {((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx AA).submatrix f0 J).det} →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal (Er.c - 1) κ.h κ.N (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx AA) (fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx (gv a))
            (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ) =
          Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ ^ κ.N * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx AA).submatrix f0 J).det} →
        ∀ e : Fin (Er.c - 1 + 1) → (U.T2.level κ.L').2.V.presheaf.stalk x,
          (∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ ^ κ.N * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx AA).submatrix f0 J).det * e i =
            Matrix.mulVec ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx AA).submatrix f0 J).adjugate
              (fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx (gv (f0 a))) i) →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.PowerSeriesEndpoint (U.T2.level κ.L').2.V (U.T2.level κ.L').2.B x e

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.ExistsJacobianChartGenerators (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (N h : ℕ), 2 ≤ N → h + 3 ≤ N → ∀ (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ E.EE),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataOverRootedSetup E N X ρ → ∀ x ∈ (X.π.support : Set X.V), ∃ (U : X.V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (M : ℕ)
      (AA : Matrix (Fin M) (Fin χ.n) Γ(X.V, U.1)) (gv : Fin M → Γ(X.V, U.1)) (τ : Γ(X.V, U.1)) (Tl : χ.S)
      (g : Fin M → χ.S), IsOpenImmersion χ.c ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators E N X ρ x U χ M AA gv τ Tl g ∧ ∀ a, gv a ∈ (E.I.comap ρ).ideal U

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.ExistsPinnedJacobianData (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (U.I2.comap (U.T2.toBase κ.L')) →
    ∀ x : (U.T2.level κ.L').2.V, x ∈ (U.Ifff.support : Set (U.T2.level κ.L').2.V) →
      x ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) →
    ∃ (U0 : U.firstOpen.V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (M : ℕ) (AA : Matrix (Fin M) (Fin χ.n) Γ(U.firstOpen.V, U0.1))
      (gv : Fin M → Γ(U.firstOpen.V, U0.1)) (τ : Γ(U.firstOpen.V, U0.1)) (Tl : χ.S) (g : Fin M → χ.S)
      (hx : (U.T2.toBase κ.L').base x ∈ U0.1),
      IsOpenImmersion χ.c ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators Er κ.N U.firstOpen U.firstOpenToBase ((U.T2.toBase κ.L').base x) U0 χ M AA gv τ Tl g ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ = (U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.boundaryFunction) ∧
      (∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection (U.T2.level κ.L').2.V (Er.I.comap U.secondTowerToBase) x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx (gv a)))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.JacobianConditions
