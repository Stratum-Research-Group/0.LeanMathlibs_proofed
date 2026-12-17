import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.Defs
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.IsGradedQuotientChart {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E) (qb : X.FS ⟶ X.D.Fb)
    (V : X.D.Fb.affineOpens) : Prop :=
  IsAffineOpen (qb ⁻¹ᵁ V.1) ∧ ∃ 𝒜 : ℤ → AddSubgroup Γ(X.FS, qb ⁻¹ᵁ V.1),
    DirectSum.IsInternal 𝒜 ∧ SetLike.GradedMonoid 𝒜 ∧ (∃ w ∈ 𝒜 (-(κ.r0 : ℤ)), IsUnit w) ∧
    Function.Injective (qb.app V.1) ∧ (∀ r, r ∈ 𝒜 0 ↔ ∃ t, qb.app V.1 t = r) ∧
    ∀ (x : X.FS) (hx : x ∈ qb ⁻¹ᵁ V.1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.weightZeroStalk X x =
      {s | ∃ (l : ℤ) (a b : Γ(X.FS, qb ⁻¹ᵁ V.1)), a ∈ 𝒜 l ∧ b ∈ 𝒜 l ∧
        X.FS.presheaf.germ (qb ⁻¹ᵁ V.1) x hx b ≠ 0 ∧
        s * X.FS.presheaf.germ (qb ⁻¹ᵁ V.1) x hx b = X.FS.presheaf.germ (qb ⁻¹ᵁ V.1) x hx a}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.GradedQuotientChartsExist (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X →
    ∀ qb : X.FS ⟶ X.D.Fb, qb ≫ X.D.πb ≫ E.I.subschemeι = X.σ ≫ X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι ≫ X.D.q →
      ∀ z : X.D.Fb, ∃ V : X.D.Fb.affineOpens, z ∈ V.1 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.IsGradedQuotientChart X qb V

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.Defs
