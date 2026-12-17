import Desingularization.FunctorialResolution.IntegralClosureOfIdeals.AwayCover
import Desingularization.FunctorialResolution.FunctorialBlowupTower.FaithfullyFlatLocalMaps
import Desingularization.FunctorialResolution.GenericPoints.Specialization
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.FunctorialResolution.Ingredients

namespace Desingularization.FunctorialResolution.IntegralClosureOfIdeals

def intrinsicIdeal {A : Type u} [CommRing A] (I₀ K : Ideal A) (s d : ℕ) : Ideal A :=
  Ideal.comap (algebraMap A (integralClosure A (FractionRing A)))
    ((I₀.map (algebraMap A (integralClosure A (FractionRing A)))) ^ s *
      Ideal.span (integralClosureSet ((K.map (algebraMap A (integralClosure A (FractionRing A)))) ^ d)))

theorem coe_intrinsicIdeal {A : Type u} [CommRing A] (I₀ K : Ideal A) (s d : ℕ) :
    (intrinsicIdeal I₀ K s d : Set A) = powMulIntegralClosurePowPreimage I₀ K s d := rfl

end Desingularization.FunctorialResolution.IntegralClosureOfIdeals
