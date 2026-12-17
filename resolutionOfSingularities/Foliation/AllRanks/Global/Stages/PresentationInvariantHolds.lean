import Foliation.AllRanks.Global.Stages.PresentationInvariant
import Foliation.AllRanks.Resolution.StagesIndependentOfContacts

universe v

namespace Foliation.AllRanks.Global.Stages

theorem presentationInvAllOnes : PresentationInvAllOnes.{v} := presentationInvAllOnes_of_invariantIndependentOfContacts Resolution.ContactIndependence.invariantIndependentOfContacts

end Foliation.AllRanks.Global.Stages
