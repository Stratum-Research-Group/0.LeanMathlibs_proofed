import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoids.MonoidRule
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.Defs
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.IsLocallyGenerated (V : Scheme.{u}) (J : ∀ x : V, Ideal (V.presheaf.stalk x)) : Prop :=
  ∀ x : V, ∃ (U : V.affineOpens) (_ : x ∈ U.1) (s : Finset Γ(V, U.1)),
    ∀ (y : V) (hy : y ∈ U.1), J y = Ideal.span ((V.presheaf.germ U.1 y hy).hom '' ↑s)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.IdealSheafOfStalksExists : Prop :=
  ∀ (V : Scheme.{u}) (J : ∀ x : V, Ideal (V.presheaf.stalk x)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.IsLocallyGenerated V J →
    ∃ I : V.IdealSheafData, ∀ x : V, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x = J x

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra {R : Type u} [CommRing R] (s : Finset R) (k : R) : Subalgebra R (Localization.Away k) :=
  Algebra.adjoin R ((fun a => algebraMap R (Localization.Away k) a * IsLocalization.Away.invSelf k) '' ↑s)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.Defs
