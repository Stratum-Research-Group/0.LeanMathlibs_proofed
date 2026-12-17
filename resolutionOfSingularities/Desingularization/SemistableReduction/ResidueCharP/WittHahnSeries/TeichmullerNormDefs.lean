import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.EmbeddingExtensionDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

section
variable {p : ℕ} {e : ℝ} {R : Type u} [Zero R]

@[simp] theorem coeff_single_same (g : ℝ) (a : R) : (single g a : TeichmullerSeries p e R).coeff g = a :=
  HahnSeries.coeff_single_same g a

theorem coeff_single_of_ne {g h : ℝ} (hh : h ≠ g) (a : R) : (single g a : TeichmullerSeries p e R).coeff h = 0 :=
  HahnSeries.coeff_single_of_ne hh

@[simp] theorem coeff_teichmuller_zero (a : R) : (teichmuller a : TeichmullerSeries p e R).coeff 0 = a := coeff_single_same 0 a

theorem coeff_teichmuller_of_ne {h : ℝ} (hh : h ≠ 0) (a : R) : (teichmuller a : TeichmullerSeries p e R).coeff h = 0 :=
  coeff_single_of_ne hh a

theorem teichmuller_eq_single_zero (a : R) : (teichmuller a : TeichmullerSeries p e R) = single 0 a := rfl

theorem coeff_eq_zero_of_lt_order {x : TeichmullerSeries p e R} {g : ℝ} (h : g < x.order) : x.coeff g = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order h

theorem order_le_of_coeff_ne_zero {x : TeichmullerSeries p e R} {g : ℝ} (h : x.coeff g ≠ 0) : x.order ≤ g :=
  HahnSeries.order_le_of_coeff_ne_zero h

@[simp] theorem coeff_zeroSeries (g : ℝ) : (zeroSeries : TeichmullerSeries p e R).coeff g = 0 := rfl

theorem coeff_order_ne_zero_of_ne_zeroSeries {x : TeichmullerSeries p e R} (hx : x ≠ zeroSeries) : x.coeff x.order ≠ 0 :=
  fun h => hx (by
    have h0 := (HahnSeries.coeff_order_eq_zero (x := x.toH)).1 h
    cases x; exact congrArg TeichmullerSeries.ofH h0)

end

namespace TeichmullerNormProperties

def CoeffZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R] (g : ℝ),
    (0 : TeichmullerSeries p e R).coeff g = 0

def OrdOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R],
    (1 : TeichmullerSeries p e R).order = 0

def CoeffOrderNeZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R] (x : TeichmullerSeries p e R),
    x ≠ 0 → x.coeff x.order ≠ 0

def LeOrdIff : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R] (x : TeichmullerSeries p e R) (g : ℝ),
    x ≠ 0 → (g ≤ x.order ↔ ∀ h < g, x.coeff h = 0)

def LtOrdIff : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R] (x : TeichmullerSeries p e R) (g : ℝ),
    x ≠ 0 → (g < x.order ↔ ∀ h ≤ g, x.coeff h = 0)

def OrdMul : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (x y : TeichmullerSeries p e κ),
    x ≠ 0 → y ≠ 0 → (x * y).order = x.order + y.order

def LcMul : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (x y : TeichmullerSeries p e κ),
    (x * y).leadingCoeff = x.leadingCoeff * y.leadingCoeff

def NormEqExpNegOrd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (x : TeichmullerSeries p e κ),
    x ≠ 0 → ‖x‖ = Real.exp (-x.order)

def NormLeExpIff : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (x : TeichmullerSeries p e κ) (g : ℝ),
    ‖x‖ ≤ Real.exp (-g) ↔ ∀ h < g, x.coeff h = 0

def NormLtExpIff : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (x : TeichmullerSeries p e κ) (g : ℝ),
    ‖x‖ < Real.exp (-g) ↔ ∀ h ≤ g, x.coeff h = 0

def ExpNegLeNormOfCoeffNeZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (x : TeichmullerSeries p e κ) (g : ℝ),
    x.coeff g ≠ 0 → Real.exp (-g) ≤ ‖x‖

def NormLeOneIff : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (x : TeichmullerSeries p e κ),
    ‖x‖ ≤ 1 ↔ ∀ h < 0, x.coeff h = 0

def NormLtOneIff : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (x : TeichmullerSeries p e κ),
    ‖x‖ < 1 ↔ ∀ h ≤ 0, x.coeff h = 0

def NormLeNormOfCoeffEqZeroImp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (κ' : Type u) [Field κ'] [CharP κ' p] [PerfectRing κ' p] [NormedFieldModel p e κ'] (x : TeichmullerSeries p e κ) (y : TeichmullerSeries p e κ'),
    (∀ g, y.coeff g = 0 → x.coeff g = 0) → ‖x‖ ≤ ‖y‖

def NormSingle : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (g : ℝ) (a : κ),
    a ≠ 0 → ‖(single g a : TeichmullerSeries p e κ)‖ = Real.exp (-g)

def ExistsNormEq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (r : ℝ), 0 < r → ∃ x : TeichmullerSeries p e κ, ‖x‖ = r

def NormTeichmullerEqOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (a : κ),
    a ≠ 0 → ‖(teichmuller a : TeichmullerSeries p e κ)‖ = 1

def NormTeichmullerLeOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (a : κ),
    ‖(teichmuller a : TeichmullerSeries p e κ)‖ ≤ 1

def NormPrimeEqExpNeg : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ],
    ‖(p : TeichmullerSeries p e κ)‖ = Real.exp (-e)

def CompleteSpaceOfSphericallyComplete : Prop :=
  ∀ (F : Type u) [PseudoMetricSpace F], SphericallyComplete F → CompleteSpace F

def TeichmullerMonoidWithZeroHom : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R],
    (∀ a b : R, (teichmuller (a * b) : TeichmullerSeries p e R) = teichmuller a * teichmuller b) ∧ (teichmuller 1 : TeichmullerSeries p e R) = 1 ∧ (teichmuller 0 : TeichmullerSeries p e R) = 0

def TeichmullerInjective : Prop :=
  ∀ (p : ℕ) (e : ℝ) (R : Type u) [Zero R], Function.Injective (teichmuller : R → TeichmullerSeries p e R)

def TeichmullerAddModHigher : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R] (a b : R),
    (∀ h < e, (teichmuller a + teichmuller b - teichmuller (a + b) : TeichmullerSeries p e R).coeff h = 0) ∧ (∀ h < e, (teichmuller a - teichmuller b - teichmuller (a - b) : TeichmullerSeries p e R).coeff h = 0) ∧
      ∀ h < e, (-teichmuller a - teichmuller (-a) : TeichmullerSeries p e R).coeff h = 0

def NormTeichmullerAddSubLe : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (a b : κ),
    ‖(teichmuller a + teichmuller b - teichmuller (a + b) : TeichmullerSeries p e κ)‖ ≤ Real.exp (-e) ∧ ‖(teichmuller a - teichmuller b - teichmuller (a - b) : TeichmullerSeries p e κ)‖ ≤ Real.exp (-e)

def ExistsTeichmullerAddNe : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ],
    ∃ a b : κ, (teichmuller (a + b) : TeichmullerSeries p e κ) ≠ teichmuller a + teichmuller b

def ExistsCoeffAddNe : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ],
    ∃ (x y : TeichmullerSeries p e κ) (g : ℝ), (x + y).coeff g ≠ x.coeff g + y.coeff g

def CoeffNegOfCoeffZeroBelow : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R] (x : TeichmullerSeries p e R),
    (∀ g : ℝ, (∀ h < g, x.coeff h = 0) → (∀ h < g, (-x).coeff h = 0) ∧ (-x).coeff g = -x.coeff g) ∧
      (p ≠ 2 → ∀ g : ℝ, (-x).coeff g = -x.coeff g)

def ReductionOfConstantTeichmuller : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R] (a : R),
    RingModel.red (e := e) (HahnSeries.C (WittVector.teichmuller p a) : WittHahnSeries p R) = teichmuller a

def IsCharZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ],
    CharZero (TeichmullerSeries p e κ)

def MapTeichmuller : Prop :=
  ∀ (p : ℕ) (e : ℝ) (R R' : Type u) [CommRing R] [CommRing R'] (f : R →+* R') (a : R),
    map f (teichmuller a : TeichmullerSeries p e R) = teichmuller (f a)

def ExistsIsometricActionOfRingEquiv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (σ : κ ≃+* κ),
    ∃ T : TeichmullerSeries p e κ ≃+* TeichmullerSeries p e κ, (∀ x g, (T x).coeff g = σ (x.coeff g)) ∧ (∀ x, ‖T x‖ = ‖x‖) ∧
      ∀ x, T x = x ↔ ∀ g, σ (x.coeff g) = x.coeff g

def NormSubCCoeffZeroLtOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (x : TeichmullerSeries p e κ),
    ‖x‖ ≤ 1 → ‖x - teichmuller (x.coeff 0)‖ < 1

def NormSubLtNormIffOrdEqLcEq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] (x y : TeichmullerSeries p e κ),
    x ≠ 0 → (‖y - x‖ < ‖x‖ ↔ y ≠ 0 ∧ y.order = x.order ∧ y.leadingCoeff = x.leadingCoeff)

def IsClosedSubOfAddSubgroupSubring : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    (G : AddSubgroup ℝ) (A : Subring κ), IsClosed (coeffSupportSet G A : Set (TeichmullerSeries p e κ))

end TeichmullerNormProperties

theorem completeSpaceOfField_of_sphericallyComplete (h2 : SphericallyCompleteOfField.{u}) (hc : TeichmullerNormProperties.CompleteSpaceOfSphericallyComplete.{u}) : CompleteSpaceOfField.{u} :=
  fun p _ e he κ _ _ _ _ => hc _ (h2 p e he κ)

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
