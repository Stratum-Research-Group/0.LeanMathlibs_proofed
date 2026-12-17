import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.Defs
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.IsLocallyGradedAt {Y Z : Scheme.{u}} (σ : Y ⟶ Z) (gr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Z) {P : Y.Opens} (𝒜 : ℤ → AddSubgroup Γ(Y, P)) (x : Y) : Prop :=
  ∀ U ∈ gr.St, x ∈ σ ⁻¹ᵁ U.1 → ∃ b ∈ 𝒜 0, ∃ (_ : x ∈ Y.basicOpen b) (hbU : Y.basicOpen b ≤ σ ⁻¹ᵁ U.1)
    (𝒢 : ℤ → AddSubgroup Γ(Y, Y.basicOpen b)),
    DirectSum.IsInternal 𝒢 ∧ SetLike.GradedMonoid 𝒢 ∧ IsDomain Γ(Y, Y.basicOpen b) ∧
    (∀ l, ∀ a ∈ 𝒜 l, Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op a ∈ 𝒢 l) ∧
    (∀ l, ∀ g ∈ gr.wt U l, Y.presheaf.map (homOfLE hbU).op (σ.app U.1 g) ∈ 𝒢 l) ∧
    ∀ r : Γ(Y, Y.basicOpen b), ∃ g₁ g₂ : Γ(Z, U.1), Y.presheaf.map (homOfLE hbU).op (σ.app U.1 g₂) ≠ 0 ∧
      r * Y.presheaf.map (homOfLE hbU).op (σ.app U.1 g₂) = Y.presheaf.map (homOfLE hbU).op (σ.app U.1 g₁)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.IsInvariantGradedChart {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E) (qb : X.FS ⟶ X.D.Fb)
    (V : X.D.Fb.affineOpens) : Prop :=
  IsAffineOpen (qb ⁻¹ᵁ V.1) ∧ ∃ 𝒜 : ℤ → AddSubgroup Γ(X.FS, qb ⁻¹ᵁ V.1),
    DirectSum.IsInternal 𝒜 ∧ SetLike.GradedMonoid 𝒜 ∧ (∃ w ∈ 𝒜 (-(κ.r0 : ℤ)), IsUnit w) ∧
    Function.Injective (qb.app V.1) ∧ (∀ r, r ∈ 𝒜 0 ↔ ∃ t, qb.app V.1 t = r) ∧
    ∀ x ∈ qb ⁻¹ᵁ V.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.IsLocallyGradedAt X.σ X.D.gY 𝒜 x

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.InvariantGradedChartsCover (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X →
    ∀ qb : X.FS ⟶ X.D.Fb, qb ≫ X.D.πb ≫ E.I.subschemeι = X.σ ≫ X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι ≫ X.D.q →
      ∀ z : X.D.Fb, ∃ V : X.D.Fb.affineOpens, z ∈ V.1 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.IsInvariantGradedChart X qb V

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.IsIntegralGradedChart {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E) (qb : X.FS ⟶ X.D.Fb)
    (V : X.D.Fb.affineOpens) : Prop :=
  IsAffineOpen (qb ⁻¹ᵁ V.1) ∧ IsDomain Γ(X.D.Fb, V.1) ∧ IsIntegrallyClosed Γ(X.D.Fb, V.1) ∧
  ∃ 𝒜 : ℤ → AddSubgroup Γ(X.FS, qb ⁻¹ᵁ V.1),
    DirectSum.IsInternal 𝒜 ∧ SetLike.GradedMonoid 𝒜 ∧ (∃ w ∈ 𝒜 (-(κ.r0 : ℤ)), IsUnit w) ∧
    Function.Injective (qb.app V.1) ∧ (∀ t, qb.app V.1 t ∈ 𝒜 0) ∧
    (∀ r ∈ 𝒜 0, ∃ P : Polynomial Γ(X.D.Fb, V.1), P.Monic ∧ P.eval₂ (qb.app V.1).hom r = 0) ∧
    (∀ r ∈ 𝒜 0, ∃ a c : Γ(X.D.Fb, V.1), qb.app V.1 c ∈ nonZeroDivisors Γ(X.FS, qb ⁻¹ᵁ V.1) ∧
      r * qb.app V.1 c = qb.app V.1 a) ∧
    ∀ x ∈ qb ⁻¹ᵁ V.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.IsLocallyGradedAt X.σ X.D.gY 𝒜 x

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.IntegralGradedChartsCover (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X →
    ∀ qb : X.FS ⟶ X.D.Fb, qb ≫ X.D.πb ≫ E.I.subschemeι = X.σ ≫ X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι ≫ X.D.q →
      ∀ z : X.D.Fb, ∃ V : X.D.Fb.affineOpens, z ∈ V.1 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.IsIntegralGradedChart X qb V

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.Defs
