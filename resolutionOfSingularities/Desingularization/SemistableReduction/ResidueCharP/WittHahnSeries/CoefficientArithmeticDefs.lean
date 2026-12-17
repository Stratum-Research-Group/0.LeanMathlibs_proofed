import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerSeriesModel

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

def MapIsRingHom : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R R' : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [CommRing R'] [CharP R' p]
    [PerfectRing R' p] [RingModel p e R] [RingModel p e R'] (f : R →+* R'),
    (∀ x y : TeichmullerSeries p e R, map f (x + y) = map f x + map f y) ∧ (∀ x y : TeichmullerSeries p e R, map f (x * y) = map f x * map f y) ∧
      map f (1 : TeichmullerSeries p e R) = 1 ∧ map f (0 : TeichmullerSeries p e R) = 0

def mapRingHom (h2 : MapIsRingHom.{u}) {p : ℕ} [Fact p.Prime] {e : ℝ} (he : 0 < e) {R R' : Type u} [CommRing R] [CharP R p] [PerfectRing R p] [CommRing R']
    [CharP R' p] [PerfectRing R' p] [RingModel p e R] [RingModel p e R'] (f : R →+* R') : TeichmullerSeries p e R →+* TeichmullerSeries p e R' where
  toFun := map f
  map_one' := (h2 p e he R R' f).2.2.1
  map_mul' := (h2 p e he R R' f).2.1
  map_zero' := (h2 p e he R R' f).2.2.2
  map_add' := (h2 p e he R R' f).1

def MapInjectiveOfInjective : Prop :=
  ∀ (p : ℕ) (e : ℝ) (R R' : Type u) [CommRing R] [CommRing R'] (f : R →+* R'), Function.Injective f →
    Function.Injective (map f : TeichmullerSeries p e R → TeichmullerSeries p e R') ∧ ∀ y : TeichmullerSeries p e R', (∃ x : TeichmullerSeries p e R, map f x = y) ↔ ∀ g, y.coeff g ∈ f.range

def CoeffSubOfCoeffEqBelow : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]
    (x y : TeichmullerSeries p e R) (g : ℝ), (∀ h < g, x.coeff h = y.coeff h) →
    (∀ h < g, (x - y).coeff h = 0) ∧ (x - y).coeff g = x.coeff g - y.coeff g

def CoeffEqBelowOfCoeffSubZeroBelow : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]
    (x y : TeichmullerSeries p e R) (g : ℝ), (∀ h < g, (x - y).coeff h = 0) → ∀ h < g, x.coeff h = y.coeff h

def CoeffAddOfCoeffZeroBelow : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]
    (x y : TeichmullerSeries p e R) (g : ℝ), (∀ h < g, x.coeff h = 0) → (∀ h < g, y.coeff h = 0) →
    (∀ h < g, (x + y).coeff h = 0) ∧ (x + y).coeff g = x.coeff g + y.coeff g

def CoeffAddOfRightCoeffZeroBelow : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]
    (x y : TeichmullerSeries p e R) (g : ℝ), (∀ h < g, y.coeff h = 0) →
    (∀ h < g, (x + y).coeff h = x.coeff h) ∧ (x + y).coeff g = x.coeff g + y.coeff g

def CoeffMulOfCoeffZeroBelow : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]
    (x y : TeichmullerSeries p e R) (g g' : ℝ), (∀ h < g, x.coeff h = 0) → (∀ h < g', y.coeff h = 0) →
    (∀ h < g + g', (x * y).coeff h = 0) ∧ (x * y).coeff (g + g') = x.coeff g * y.coeff g'

def SupportAddNegMulSubset : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R] (x y : TeichmullerSeries p e R),
    (∀ g ∈ (x + y).support, ∃ h ∈ x.support ∪ y.support, ∃ n : ℕ, g = h + n * e) ∧
    (∀ g ∈ (-x).support, ∃ h ∈ x.support, ∃ n : ℕ, g = h + n * e) ∧
    (∀ g ∈ (x * y).support, ∃ h ∈ x.support, ∃ h' ∈ y.support, ∃ n : ℕ, g = h + h' + n * e)

def CoeffAddDependsOnShiftedCoeffs : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]
    (x y x' y' : TeichmullerSeries p e R) (g : ℝ), (∀ n : ℕ, x.coeff (g - n * e) = x'.coeff (g - n * e)) →
    (∀ n : ℕ, y.coeff (g - n * e) = y'.coeff (g - n * e)) → (x + y).coeff g = (x' + y').coeff g

def OrderLeadingCoeffMulAddOfIsDomain : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [IsDomain R] [CharP R p] [PerfectRing R p] [RingModel p e R]
    (x y : TeichmullerSeries p e R), x ≠ 0 → y ≠ 0 →
    x * y ≠ 0 ∧ (x * y).order = x.order + y.order ∧ (x * y).leadingCoeff = x.leadingCoeff * y.leadingCoeff ∧ (x + y ≠ 0 → min x.order y.order ≤ (x + y).order) ∧
    (x.order = y.order → x.leadingCoeff + y.leadingCoeff ≠ 0 → x + y ≠ 0 ∧ (x + y).order = x.order ∧ (x + y).leadingCoeff = x.leadingCoeff + y.leadingCoeff)

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
