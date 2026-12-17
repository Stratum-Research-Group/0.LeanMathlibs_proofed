import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower

abbrev ULiftZMod (p : ℕ) : Type u := ULift.{u} (ZMod p)

section
variable (p : ℕ) [Fact p.Prime]

def IsColoredSncScheme {V : Scheme.{u}} (s : V ⟶ Spec (CommRingCat.of (intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type}
    (B : ι → Set V) : Prop :=
  IsSeparated s ∧ LocallyOfFiniteType s ∧ QuasiCompact s ∧ Flat s ∧
  (∀ x : V, IsRegularLocalRing (V.presheaf.stalk x)) ∧
  (∀ U : V.affineOpens, ((p : ℕ) : Γ(V, U)) ∈ π.ideal U) ∧ IsNowhereDense (π.support : Set V) ∧
  {n | (B n).Nonempty}.Finite ∧ (∀ n, IsClosed (B n)) ∧ (⋃ n, B n) = (π.support : Set V) ∧
  ∀ x ∈ (π.support : Set V), IsNormalCrossingsAt V B π x

end

structure EtaleLogChart (V : Scheme.{u}) (p : ℕ) where
  n : ℕ
  S : Type u
  [instCommRingChartRing : CommRing S]
  C : LogChart n S
  c : Spec (CommRingCat.of (S ⧸ Ideal.span {C.equation p})) ⟶ V
  et : Etale c

attribute [instance] EtaleLogChart.instCommRingChartRing

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower
