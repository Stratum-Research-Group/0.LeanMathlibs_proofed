import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ChartExistenceCondition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (s : χ.S) : χ.S ⧸ Ideal.span {χ.C.equation p} :=
  Ideal.Quotient.mk _ s

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (w : χ.Domain) : PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p}) := w

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartCoordinateZeroLocus {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (i : Fin χ.n) : Set χ.Domain :=
  χ.Domain.zeroLocus (U := ⊤) {(Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (χ.C.coord i))}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.IsLocalizedChart {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (h : χ.S) (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) : Prop :=
  ∃ (φ : χ.S →+* χ'.S) (φq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p})) (e : Fin χ.n ≃ Fin χ'.n),
    @IsLocalization.Away _ _ h χ'.S _ φ.toAlgebra ∧
    (∀ i, χ'.C.coord (e i) = φ (χ.C.coord i)) ∧ (∀ i, χ'.C.α (e i) = χ.C.α i) ∧ χ'.C.xs = χ.C.xs.map e.toEmbedding ∧
    χ'.C.g = φ χ.C.g ∧
    φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp φ ∧
    χ'.c = Spec.map (CommRingCat.ofHom φq) ≫ χ.c ∧
    IsOpenImmersion (Spec.map (CommRingCat.ofHom φq)) ∧
    (∀ w : χ.Domain, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ h ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal ↔ w ∈ Set.range (Spec.map (CommRingCat.ofHom φq)).base) ∧
    (∀ I : V.IdealSheafData,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ'.c) = (Ideal.map φq (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c))) : Set _)) ∧
    (∀ i, (Spec.map (CommRingCat.ofHom φq)).base ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartCoordinateZeroLocus χ i = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartCoordinateZeroLocus χ' (e i)) ∧
    ((∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* χ.S, f.FiniteType) → ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* χ'.S, f.FiniteType)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.LocalizedCharts (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (h : χ.S), ∃ χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.IsLocalizedChart χ h χ'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.IsGoodGerm {V : Scheme.{u}} (π : V.IdealSheafData) {ι : Type} (B : ι → Set V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (L : ι → Finset (Fin χ.n)) (w : χ.Domain) : Prop :=
  IsDomain (Localization.AtPrime ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}))) ⧸
      Ideal.span {((p : ℕ) : Localization.AtPrime ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}))))}) ∧
  IsDomain (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal) ∧
  Ideal.map (algebraMap _ (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal)) (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c))) =
    Ideal.map (algebraMap _ (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal)) (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (∏ i, χ.C.coord i ^ χ.C.α i)}) ∧
  (∀ n, L n ⊆ χ.C.xs ∧ ∀ w' : χ.Domain, w' ⤳ w → (χ.c.base w' ∈ B n ↔ ∃ l ∈ L n, w' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartCoordinateZeroLocus χ l)) ∧
  (∀ l ∈ χ.C.xs, Prime (algebraMap _ (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (χ.C.coord l)))) ∧
  (∀ l ∈ χ.C.xs, ∀ m ∈ χ.C.xs, l ≠ m →
    ¬ algebraMap _ (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (χ.C.coord l)) ∣
      algebraMap _ (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (χ.C.coord m)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermShrinking (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type}
    (B : ι → Set V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B →
  ∀ (U : V.Opens) (z : V), z ∈ U → z ∈ (π.support : Set V) →
  ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (L : ι → Finset (Fin χ.n)) (w : χ.Domain),
    IsOpenImmersion χ.c → χ.c.base w = z → Set.range χ.c.base ⊆ (U : Set V) →
    (∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* χ.S, f.FiniteType) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.IsGoodGerm π B χ L w →
  ∃ h : χ.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ h ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal ∧ ∀ χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.IsLocalizedChart χ h χ' →
  ∃ L' : ι → Finset (Fin χ'.n),
    IsOpenImmersion χ'.c ∧ z ∈ Set.range χ'.c.base ∧ Set.range χ'.c.base ⊆ (U : Set V) ∧
    IsDomain (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)}) ∧ IsDomain (χ'.S ⧸ Ideal.span {χ'.C.equation p}) ∧
    (∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* χ'.S, f.FiniteType) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ'.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (∏ i, χ'.C.coord i ^ χ'.C.α i)} : Set _) ∧
    (∀ n, L' n ⊆ χ'.C.xs ∧
      χ'.c ⁻¹' B n = ⋃ l ∈ L' n, χ'.Domain.zeroLocus (U := ⊤)
        {(Scheme.ΓSpecIso (CommRingCat.of (χ'.S ⧸ Ideal.span {χ'.C.equation p}))).inv (Ideal.Quotient.mk _ (χ'.C.coord l))}) ∧
    (∀ l ∈ χ'.C.xs, Prime (Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (χ'.C.coord l))) ∧
    (∀ l ∈ χ'.C.xs, ∀ m ∈ χ'.C.xs, l ≠ m →
      ¬ Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (χ'.C.coord l) ∣ Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (χ'.C.coord m))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermCharts (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type}
    (B : ι → Set V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B →
  ∀ (U : V.Opens) (z : V), z ∈ U → z ∈ (π.support : Set V) →
  ∃ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (L : ι → Finset (Fin χ.n)) (w : χ.Domain),
    IsOpenImmersion χ.c ∧ χ.c.base w = z ∧ Set.range χ.c.base ⊆ (U : Set V) ∧
    (∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* χ.S, f.FiniteType) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.IsGoodGerm π B χ L w

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermCharts
