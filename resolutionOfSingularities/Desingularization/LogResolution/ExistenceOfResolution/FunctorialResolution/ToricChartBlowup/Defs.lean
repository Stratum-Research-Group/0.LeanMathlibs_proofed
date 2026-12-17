import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.Defs
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
    (R' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) (ε : R ≃+* R') (s : Finset R) (k : R) : Set K :=
  {x | ∃ a ∈ s, x = ((ε a : R') : K) / ((ε k : R') : K)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.monomialSet {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) : Set K :=
  {x | ∃ q ∈ Q', x = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.MonomialLift (p : ℕ) [Fact p.Prime] : Prop :=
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
      ∃ Q' : AddSubmonoid (Fin r → ℤ), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q' ∧ Q ≤ Q' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' α ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsFreeModUnits Q' ∧
        Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.monomialSet e Q') =
          Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.AdjoinToricChart (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
    (A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A →
    ∀ Q' : AddSubmonoid (Fin r → ℤ), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q' → Q ≤ Q' → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' α →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((A : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.monomialSet e Q')) ∧
        Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p (Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((A : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.monomialSet e Q')) Q' e α)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.ChartImage (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] (K : Type u) [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
    (R' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) (ε : R ≃+* R') (s : Finset R) (k : R),
    ∀ (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k)) (_ : P.IsPrime),
      P.comap (algebraMap R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k)) = IsLocalRing.maximalIdeal R →
      ∃ (P₁ : Ideal (Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k))) (_ : P₁.IsPrime),
        (∀ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R', ∀ hx : x ∈ Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k),
          (⟨x, hx⟩ : Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k)) ∈ P₁) ∧
        Nonempty (Localization.AtPrime P ≃+* Localization.AtPrime P₁)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.LocalizationOfChartAdjoin (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] (A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K), ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A,
    ∀ (A' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) (T : Set K), A ≤ A' →
      Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ (A' : Set K)) = Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ T) →
      ∀ (P₁ : Ideal (Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ T))) (_ : P₁.IsPrime),
        (∀ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R', ∀ hx : x ∈ Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ T),
          (⟨x, hx⟩ : Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ T)) ∈ P₁) →
        ∃ P' : Ideal A', P'.IsPrime ∧ Nonempty (Localization.AtPrime P₁ ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' P') ∧
          _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R' ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' P')

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.Defs
