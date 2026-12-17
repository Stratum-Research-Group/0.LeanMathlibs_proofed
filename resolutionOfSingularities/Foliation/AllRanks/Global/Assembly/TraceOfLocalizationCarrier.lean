import Foliation.AllRanks.Global.Assembly.OverlapClauseStatements
import Foliation.AllRanks.Global.Assembly.GaloisInvariantPieces

open Foliation.Statement.CompleteModels Foliation.AllRanks.Global.Assembly

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem coe_interSubfield_localization {k E : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K L : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (hKum : IsKummerRadicalExtension K L) (B : Subalgebra k E)
    (hBL : B ≤ L.toSubalgebra) (hB : IsAutomorphismStable K B) (Q : Ideal B) (hQ : Q.IsPrime) :
    ((interSubfield K (Curves.GaloisCharts.localizationSubalgebra' B Q hQ) : Subalgebra k K) : Set K) = localizationSet k (interSubfield K B) (Q.comap (intersectionInclusion K B)) := by
  classical
  haveI : Finite (chartGaloisGroup K B hB) := finite_chartGaloisGroup K L hKum B hBL hB
  letI : Fintype (chartGaloisGroup K B hB) := Fintype.ofFinite _
  ext x
  show ((x : K) : E) ∈ localizationSet k B Q ↔ _
  rw [locSet_interSubfield_eq_of_stable K B hB hK Q hQ x]

end Foliation.AllRanks.Global.Assembly
