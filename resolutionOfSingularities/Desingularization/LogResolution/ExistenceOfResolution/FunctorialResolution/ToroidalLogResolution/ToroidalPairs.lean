import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalNear (p : ℕ) [Fact p.Prime] (V : Scheme.{u}) (f : Γ(V, ⊤)) (x : V) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) (_ : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K)
    (A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) (r : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ)
    (_ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (f' : K), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ (∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {f'}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α}) ∧
    ∃ (U : V.affineOpens) (_ : x ∈ U.1) (ε : Γ(V, U.1) ≃+* A),
      ((ε (V.presheaf.map (homOfLE le_top).op f) : A) : K) = f'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair (p : ℕ) [Fact p.Prime] (V : Scheme.{u}) (f : Γ(V, ⊤)) : Prop :=
  (∀ x : V, IsUnit (V.presheaf.germ ⊤ x trivial f) → IsRegularLocalRing (V.presheaf.stalk x)) ∧
  ∀ x : V, ¬ IsUnit (V.presheaf.germ ⊤ x trivial f) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalNear p V f x

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsLogResolutionRule (p : ℕ) [Fact p.Prime] (R : ∀ V : Scheme.{u}, Γ(V, ⊤) → V.IdealSheafData) : Prop :=
  (∀ (V : Scheme.{u}) [IsNoetherian V] (f : Γ(V, ⊤)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V f →
    ((R V f).support : Set V) ⊆ V.zeroLocus (U := ⊤) {f} ∧
    ∃ (B : Scheme.{u}) (π : B ⟶ V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (R V f) ∧ ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)) ∧
  ∀ (V V' : Scheme.{u}) [IsNoetherian V] [IsNoetherian V'] (f : Γ(V, ⊤)) (f' : Γ(V', ⊤)) (g : V' ⟶ V),
    Smooth g → Surjective g → (∃ v : Γ(V', ⊤), IsUnit v ∧ g.appTop f = v * f') →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V f → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V' f' → R V' f' = (R V f).comap g

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.LogResolutionRuleExists (p : ℕ) [Fact p.Prime] : Prop := ∃ R : ∀ V : Scheme.{u}, Γ(V, ⊤) → V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsLogResolutionRule p R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsGoodDescent {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) : Prop := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p D.Fb D.boundaryFunction

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.SpecialFiberGood (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr → ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatumWithBlowup Tr κ δ E X → X.BlowupConditions δ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsGoodDescent X.D

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.DescentCenterResolves (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr → ∀ R : ∀ V : Scheme.{u}, Γ(V, ⊤) → V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsLogResolutionRule p R →
    ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsGoodDescent D →
      ∃ Mk : ℕ × ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsResolvingIdeal E (D.outputIdeal δ Mk R)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.DescentCenterPullback (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr → ∀ R : ∀ V : Scheme.{u}, Γ(V, ⊤) → V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsLogResolutionRule p R →
    ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (Mk : ℕ × ℕ) (E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (f : E'.EE ⟶ E.EE) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E'),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f → Surjective f → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E' D' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsGoodDescent D → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsGoodDescent D' → D'.outputIdeal δ Mk R = (D.outputIdeal δ Mk R).comap f

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalSpreads (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X →
    ∀ z : X.D.Fb, ¬ IsUnit (X.D.Fb.presheaf.germ ⊤ z trivial X.D.boundaryFunction) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsToroidalAt p X.D.Fb X.D.boundaryFunction z →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalNear p X.D.Fb X.D.boundaryFunction z

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleSupportInZeroLocus (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.{u}, R.IsAdmissible → ∀ (V : Scheme.{u}) [IsNoetherian V] (f : Γ(V, ⊤)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V f →
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.centerIdeal R V f).support : Set V) ⊆ V.zeroLocus (U := ⊤) {f}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleBlowupRegular (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.{u}, R.IsAdmissible → ∀ (V : Scheme.{u}) [IsNoetherian V] (f : Γ(V, ⊤)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V f →
    ∃ (B : Scheme.{u}) (π : B ⟶ V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.centerIdeal R V f) ∧ ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleSmoothFunctorial (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.{u}, R.IsAdmissible → ∀ (V V' : Scheme.{u}) [IsNoetherian V] [IsNoetherian V'] (f : Γ(V, ⊤)) (f' : Γ(V', ⊤))
    (g : V' ⟶ V), Smooth g → Surjective g → (∃ v : Γ(V', ⊤), IsUnit v ∧ g.appTop f = v * f') →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V f → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V' f' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.centerIdeal R V' f' = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.centerIdeal R V f).comap g

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.BlowupCharts : Prop :=
  ∀ (V : Scheme.{u}) [IsNoetherian V] (J : ∀ x : V, Ideal (V.presheaf.stalk x)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsLocallyGenerated V J →
    ∃ (B : Scheme.{u}) (π : B ⟶ V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V J) ∧
      ∀ (b : B) (s : Finset (V.presheaf.stalk (π.base b))), J (π.base b) = Ideal.span ↑s →
        ∃ k ∈ s, ∃ (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k)) (_ : P.IsPrime) (e : B.presheaf.stalk b ≃+* Localization.AtPrime P),
          P.comap (algebraMap (V.presheaf.stalk (π.base b)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k)) =
            IsLocalRing.maximalIdeal (V.presheaf.stalk (π.base b))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.AffineStalkModel : Prop :=
  ∀ (k K : Type u) [CommRing k] [Field K] [Algebra k K] (V : Scheme.{u}) (U : V.affineOpens)
    (A : Subalgebra k K) (ε : Γ(V, U.1) ≃+* A) (y : V) (hy : y ∈ U.1),
    ∃ P : Ideal A, P.IsPrime ∧ ∃ e : V.presheaf.stalk y ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P,
      ∀ s : Γ(V, U.1), ((e (V.presheaf.germ U.1 y hy s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) : K) = ((ε s : A) : K)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricChartMonomials (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
    (A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ) (f' : K),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α → f' ∈ A → (∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {f'}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α}) →
    ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A,
      (∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R ∧ ∃ (n : ℕ), ∃ h ∈ R, f' ^ n = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h) ∧
      (∀ m ∈ R, (∃ (n : ℕ), ∃ h ∈ R, f' ^ n = m * h) → ∃ q ∈ Q, ∃ w, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R w ∧ m = w * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q) ∧
      ∀ q ∈ Q, ∀ q' ∈ Q, (∃ w, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R w ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q = w * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q') ↔
        ∃ c ∈ Q, ∃ d ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e c) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e d) ∧ q + c = q' + d

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsFreeModUnits {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) : Prop :=
  ∃ (a : ℕ) (b : Fin a → Fin r → ℤ), (∀ i, b i ∈ Q) ∧
    (∀ q ∈ Q, ∃ (n : Fin a → ℕ) (g : Fin r → ℤ), g ∈ Q ∧ -g ∈ Q ∧ q = ∑ i, n i • b i + g) ∧
    ∀ (n n' : Fin a → ℕ) (g g' : Fin r → ℤ), g ∈ Q → -g ∈ Q → g' ∈ Q → -g' ∈ Q →
      ∑ i, n i • b i + g = ∑ i, n' i • b i + g' → n = n'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.FreeToricChartRegular (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
    (A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsFreeModUnits Q → ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R → IsRegularLocalRing R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricChartBlowup (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] (f : R)
    (K : Type u) [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
    (A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ) (f' : K),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → f' ∈ A → (∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {f'}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α}) →
    ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R' → ∀ ε : R ≃+* R', ((ε f : R') : K) = f' →
    ∀ (s : Finset R) (k : R) (hk : k ∈ s) (hs : ∀ a ∈ s, Associates.mk a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsSaturated (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid {q : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f | ∃ (a : R) (ha : a ∈ s), (⟨Associates.mk a, hs a ha⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f) ∣ q}
        ⟨Associates.mk k, hs k hk⟩) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFreeSharpening (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid {q : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f | ∃ (a : R) (ha : a ∈ s), (⟨Associates.mk a, hs a ha⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f) ∣ q}
        ⟨Associates.mk k, hs k hk⟩) →
      ∀ (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k)) (_ : P.IsPrime),
        P.comap (algebraMap R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k)) = IsLocalRing.maximalIdeal R →
        IsRegularLocalRing (Localization.AtPrime P)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricStrataNormal (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
    (A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ) (f' : K),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α → f' ∈ A → (∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {f'}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α}) →
    ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, ∀ (P : Ideal R), P.IsPrime → P.height = 1 →
      (∃ hf : f' ∈ R, (⟨f', hf⟩ : R) ∈ P) → IsIntegrallyClosed (R ⧸ P)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricBoundaryMonoids (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) [IsNoetherian V] (f : Γ(V, ⊤)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V f →
    (∀ x : V, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x)) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleLocallyGenerated (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.{u}, R.IsAdmissible → ∀ (V : Scheme.{u}) [IsNoetherian V] (f : Γ(V, ⊤)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V f →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsLocallyGenerated V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal R V f)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.StrictBoundaryPullback (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V V' : Scheme.{u}) [IsNoetherian V] [IsNoetherian V'] (f : Γ(V, ⊤)) (f' : Γ(V', ⊤)) (g : V' ⟶ V),
    Smooth g → (∃ v : Γ(V', ⊤), IsUnit v ∧ g.appTop f = v * f') → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V f → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V' f' →
    ∀ y : V',
      (∀ a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid (V'.presheaf.germ ⊤ y trivial f'), ∃ b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid (V.presheaf.germ ⊤ (g.base y) trivial f),
        ∃ w : (V'.presheaf.stalk y)ˣ, a = w * (g.stalkMap y).hom b) ∧
      ∀ b b' : V.presheaf.stalk (g.base y),
        Associated ((g.stalkMap y).hom b) ((g.stalkMap y).hom b') → Associated b b'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
