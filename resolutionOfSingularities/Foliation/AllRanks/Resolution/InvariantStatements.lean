import Foliation.AllRanks.Resolution.RunExistenceAndFreeBasis
import Foliation.AllRanks.Resolution.ReesFamiliesAndDerivationDegree
import Foliation.AllRanks.Resolution.StabilityOfStagesNearPrime
import Foliation.AllRanks.Resolution.StagesIndependentOfContacts
import Foliation.AllRanks.Resolution.StagesDependOnReesAlgebra
import Foliation.AllRanks.Resolution.StagesUnderBaseChange
import Foliation.AllRanks.Resolution.StagesUnderRestriction
import Foliation.AllRanks.Resolution.PolynomialRestriction
import Foliation.AllRanks.Resolution.EtaleRestriction
import Foliation.AllRanks.Resolution.StagesUnderSymmetries
import Foliation.AllRanks.Resolution.InvariantSemicontinuity
import Foliation.AllRanks.Resolution.InvariantWellOrdered

universe u

namespace Foliation.AllRanks.Resolution

theorem invariant_statements :
    AnyUniverse.ContactsLeRankAndRunExists.{u} ∧ AnyUniverse.ReesClosureFG.{u} ∧ AnyUniverse.FreeBasisAdaptedToContacts.{u} ∧ AnyUniverse.ReesClosureIsLeastStable.{u} ∧ NextOrderAndContactExist'.{u} ∧ AnyUniverse.StageAlgebraEqInitialOfOrdersEqOne.{u} ∧ AnyUniverse.InvariantIndependentOfContacts.{u} ∧
    AnyUniverse.InvariantIndependentOfGenerators.{u} ∧ AnyUniverse.InvariantBaseChange.{u} ∧ InvariantEqOneConsOfRestriction'.{u} ∧ AnyUniverse.PolynomialExtensionRestrictsToBase.{u} ∧ AnyUniverse.LocalizedHypersurfaceRestrictsToEtale.{u} ∧ AnyUniverse.SymmetryHasDegreeZero.{u} ∧ AnyUniverse.InvariantUpperSemicontinuous.{u} ∧
    AnyUniverse.InvariantValuesWellOrdered.{u} :=
  ⟨ContactStages.contactsLeRankAndRunExists, StageStability.reesClosureFG, ContactStages.freeBasisAdaptedToContacts, StageStability.reesClosureIsLeastStable, ContactStages.nextOrderAndContactExist, StageStability.stageAlgebraEqInitialOfOrdersEqOne, ContactIndependence.invariantIndependentOfContacts, ContactIndependence.invariantIndependentOfGenerators, StageComparison.invariantBaseChange, StageComparison.invariantEqOneConsOfRestriction,
    polynomialDatum_isLieDatum_and_isRestriction, standardEtaleDatum_isLieDatum_and_isRestriction, symmetryHasDegreeZero, Semicontinuity.invariantUpperSemicontinuous, exists_wellFoundedOn_inv_mem⟩

end Foliation.AllRanks.Resolution
