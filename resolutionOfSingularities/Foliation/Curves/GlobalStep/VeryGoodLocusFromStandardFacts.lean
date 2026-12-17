import Foliation.Curves.GlobalStep.KummerPhiBound

namespace Foliation.Curves.GlobalStep

universe u

theorem veryGoodLocusIsOpenAndPreGood_of_standardFacts (hO : KummerGoodSpreadsToOpen.{u}) (hDe : VeryGoodOfKummerGood.{u}) (hVE : DivisorialValuationExtends.{u}) (hDD : DivisorialValuationHasCoordinates.{u})
    (hPG : DerivationOrderNonposAtGoodRegularPoint.{u}) (hNF : NormalisationLocalisationsEssFiniteType.{u}) (hKr : MemOfNonnegAtPrimeDivisors.{u}) : VeryGoodLocusIsOpenAndPreGood.{u} :=
  veryGoodLocusIsOpenAndPreGood_of_kummer_steps hO hDe (kummerMonomialIsDeltaEquation_of_extension hVE hDD) (kummerDerivationOrderBoundOnOpen_of_standardFacts hVE hDD hPG hNF hKr)

end Foliation.Curves.GlobalStep
