import Foliation.AllRanks.Local.IndEtale.IndEtaleCancellationOfLocalMap
import Foliation.AllRanks.Local.Slicing.Defs

universe u

namespace Foliation.AllRanks.Local.IndEtale

theorem indEtale_cancellation_isLocalIndEtaleOver {k E : Type u} [Field k] [Field E] [Algebra k E] {P S T : Subalgebra k E}
    (hPS : P ≤ S) (hST : S ≤ T) [IsIntegrallyClosed S] (hT : Slicing.IsLocalIndEtaleOver P T)
    (hloc : letI := (Subalgebra.inclusion hST).toRingHom.toAlgebra; IsLocalHom (algebraMap S T)) :
    Slicing.IsLocalIndEtaleOver S T := by
  obtain ⟨_, hT⟩ := hT
  exact ⟨hST, indEtale_cancellation_subalgebra hPS hST hT hloc⟩

end Foliation.AllRanks.Local.IndEtale
