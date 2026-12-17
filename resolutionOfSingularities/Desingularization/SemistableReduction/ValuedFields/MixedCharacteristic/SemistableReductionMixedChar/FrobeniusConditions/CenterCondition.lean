import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FrobeniusConditions.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.CotangentHomologyVanishing
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.CotangentOfCover
open Algebra
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction

def center {O V : Type*} [CommRing O] [CommRing V] [Algebra O V] (R : Subalgebra O V) : Subalgebra O V where
  carrier := {a | ∃ b ∈ R, IsUnit b ∧ a * b ∈ R}
  mul_mem' := by
    rintro a a' ⟨b, hb, ub, h⟩ ⟨b', hb', ub', h'⟩
    exact ⟨b * b', R.mul_mem hb hb', ub.mul ub', by
      have : a * a' * (b * b') = a * b * (a' * b') := by ring
      rw [this]; exact R.mul_mem h h'⟩
  add_mem' := by
    rintro a a' ⟨b, hb, ub, h⟩ ⟨b', hb', ub', h'⟩
    exact ⟨b * b', R.mul_mem hb hb', ub.mul ub', by
      have : (a + a') * (b * b') = a * b * b' + a' * b' * b := by ring
      rw [this]; exact R.add_mem (R.mul_mem h hb') (R.mul_mem h' hb)⟩
  algebraMap_mem' r := ⟨1, R.one_mem, isUnit_one, by rw [mul_one]; exact R.algebraMap_mem r⟩

theorem le_subring {O V : Type*} [CommRing O] [CommRing V] [Algebra O V] (R : Subalgebra O V) : R ≤ center R :=
  fun a ha => ⟨1, R.one_mem, isUnit_one, by rwa [mul_one]⟩

def CenterCondition : Prop :=
  ∀ (O V : Type u) [CommRing O] [CommRing V] [Algebra O V] (R : Subalgebra O V),
    Subsingleton (H1Cotangent O R) → Subsingleton (H1Cotangent O (center R))

def PolynomialCondition : Prop :=
  ∀ (O V : Type u) [CommRing O] [CommRing V] [Algebra O V] (z : V), Transcendental O z →
    Subsingleton (H1Cotangent O (Algebra.adjoin O {z}))

def SemistableCondition : Prop :=
  ∀ (O V : Type u) [CommRing O] [CommRing V] [IsDomain V] [Algebra O V] (x y : V) (γ : O), x * y = algebraMap O V γ →
    algebraMap O V γ ≠ 0 → Transcendental O x → Subsingleton (H1Cotangent O (Algebra.adjoin O {x, y}))

def BaseRing : Prop :=
  ∀ (O V : Type u) [CommRing O] [CommRing V] [IsDomain V] [Algebra O V],
    (∀ S : Finset V,
      (∃ z : V, Transcendental O z ∧ ∀ a ∈ S, a ∈ center (Algebra.adjoin O {z})) ∨
      (∃ (x y : V) (γ : O), x * y = algebraMap O V γ ∧ algebraMap O V γ ≠ 0 ∧ Transcendental O x ∧
        ∀ a ∈ S, a ∈ center (Algebra.adjoin O {x, y}))) →
    Subsingleton (H1Cotangent O V)

theorem ringCondition_of_isAlgClosedNontrivialCountableValued (h1 : CenterCondition.{u}) (h2 : PolynomialCondition.{u}) (h3 : SemistableCondition.{u}) : BaseRing.{u} := by
  intro O V _ _ _ _ h
  apply FormalSmoothness.subsingleton_firstCotangentHomology_of_cover
  intro S
  rcases h S with ⟨z, hz, hS⟩ | ⟨x, y, γ, e, hγ, hx, hS⟩
  · exact ⟨_, hS, h1 O V _ (h2 O V z hz)⟩
  · exact ⟨_, hS, h1 O V _ (h3 O V x y γ e hγ hx)⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction
