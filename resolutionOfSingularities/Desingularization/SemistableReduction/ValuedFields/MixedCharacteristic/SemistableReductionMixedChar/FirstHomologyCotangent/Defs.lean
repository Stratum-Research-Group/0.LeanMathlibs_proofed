import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.CotangentHomologyVanishing
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.CotangentOfCover
open Algebra Polynomial KaehlerDifferential
open scoped TensorProduct
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness

noncomputable abbrev baseFirstCohomology (A B B' : Type u) [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] [Algebra B B']
    [IsScalarTower A B B'] : B' ⊗[B] H1Cotangent A B →ₗ[B'] H1Cotangent A B' :=
  (H1Cotangent.map A A B B').liftBaseChange B'

structure IsCohomologicallyFlat (A B B' : Type u) [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] [Algebra B B']
    [IsScalarTower A B B'] : Prop where
  flat : Module.Flat B B'
  h1 : Subsingleton (H1Cotangent B B')
  inj : Function.Injective (baseFirstCohomology A B B')

def IsMonomorphism (B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (z : B') (g : B[X]) : Prop :=
  g.Monic ∧ aeval z g = 0 ∧ (∀ f : B[X], aeval z f = 0 → g ∣ f) ∧ ∀ b : B', ∃ f : B[X], aeval z f = b

def IsSimple (O O' : Type u) [CommRing O] [CommRing O'] [Algebra O O'] : Prop :=
  ∀ S : Finset O', ∃ (z : O') (g : O[X]), g.Monic ∧ aeval z g = 0 ∧ (∀ f : O[X], aeval z f = 0 → g ∣ f) ∧
    aeval z (derivative g) ≠ 0 ∧ ∀ a ∈ S, ∃ b s : O[X], IsUnit (aeval z s) ∧ a * aeval z s = aeval z b

def vanishingIdeal : Prop :=
  ∀ (A B B' : Type u) [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] [Algebra B B']
    [IsScalarTower A B B'] [Module.Flat B B'],
    Function.Exact (baseFirstCohomology A B B') (H1Cotangent.map A B B' B') ∧
    Function.Exact (H1Cotangent.map A B B' B') (H1Cotangent.δ A B B') ∧
    Function.Exact (H1Cotangent.δ A B B') (mapBaseChange A B B')

def CohomologicallyFlatOfMonomorphism : Prop :=
  ∀ (A B B' : Type u) [CommRing A] [CommRing B] [CommRing B'] [IsDomain B'] [Algebra A B] [Algebra A B'] [Algebra B B']
    [IsScalarTower A B B'] (z : B') (g : B[X]), IsMonomorphism B B' z g → aeval z (derivative g) ≠ 0 → IsCohomologicallyFlat A B B'

def CohomologicallyFlatOfLocalization : Prop :=
  ∀ (A B B' : Type u) [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] [Algebra B B']
    [IsScalarTower A B B'] (M : Submonoid B) [IsLocalization M B'], IsCohomologicallyFlat A B B'

def CohomologicallyFlatStableUnderComposition : Prop :=
  ∀ (A B B' B'' : Type u) [CommRing A] [CommRing B] [CommRing B'] [CommRing B''] [Algebra A B] [Algebra A B'] [Algebra A B'']
    [Algebra B B'] [Algebra B B''] [Algebra B' B''] [IsScalarTower A B B'] [IsScalarTower A B B''] [IsScalarTower A B' B'']
    [IsScalarTower B B' B''], IsCohomologicallyFlat A B B' → IsCohomologicallyFlat A B' B'' → IsCohomologicallyFlat A B B''

def CohomologicallyFlatOfCover : Prop :=
  ∀ (A B B' : Type u) [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] [Algebra B B']
    [IsScalarTower A B B'],
    (∀ S : Finset B', ∃ R : Subalgebra B B', (∀ a ∈ S, a ∈ R) ∧ IsCohomologicallyFlat A B R) → IsCohomologicallyFlat A B B'

def CohomologicallyFlatOfEquiv : Prop :=
  ∀ (A B B' B'' : Type u) [CommRing A] [CommRing B] [CommRing B'] [CommRing B''] [Algebra A B] [Algebra A B'] [Algebra A B'']
    [Algebra B B'] [Algebra B B''] [IsScalarTower A B B'] [IsScalarTower A B B''] (_ : B' ≃ₐ[B] B''), IsCohomologicallyFlat A B B' → IsCohomologicallyFlat A B B''

def CohomologicallyFlatOfIsSimple : Prop :=
  ∀ (A O O' : Type u) [CommRing A] [CommRing O] [CommRing O'] [IsDomain O'] [Algebra A O] [Algebra A O'] [Algebra O O']
    [IsScalarTower A O O'], IsSimple O O' → IsCohomologicallyFlat A O O'

def CohomologicallyFlatOfKaehlerDifferential : Prop :=
  ∀ (A O O' : Type u) [CommRing A] [CommRing O] [CommRing O'] [Algebra A O] [Algebra A O'] [Algebra O O']
    [IsScalarTower A O O'], IsCohomologicallyFlat A O O' → Function.Injective (mapBaseChange A O O')

def CohomologicallyFlatOfFaithfullyFlat : Prop :=
  ∀ (A O O' : Type u) [CommRing A] [CommRing O] [CommRing O'] [Algebra A O] [Algebra A O'] [Algebra O O']
    [IsScalarTower A O O'] [IsLocalRing O] [IsLocalRing O'] [IsLocalHom (algebraMap O O')], IsCohomologicallyFlat A O O' →
    Module.FaithfullyFlat O O'

def DescentTorsionFree : Prop :=
  ∀ (A O O' : Type u) [CommRing A] [CommRing O] [CommRing O'] [Algebra A O] [Algebra A O'] [Algebra O O']
    [IsScalarTower A O O'] [Module.FaithfullyFlat O O'], IsCohomologicallyFlat A O O' →
    Submodule.torsion O' Ω[O'⁄A] = ⊥ → Submodule.torsion O Ω[O⁄A] = ⊥

def DescentFirstCohomology : Prop :=
  ∀ (A O O' : Type u) [CommRing A] [CommRing O] [CommRing O'] [Algebra A O] [Algebra A O'] [Algebra O O']
    [IsScalarTower A O O'] [Module.FaithfullyFlat O O'], IsCohomologicallyFlat A O O' →
    Subsingleton (H1Cotangent A O') → Subsingleton (H1Cotangent A O)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness
