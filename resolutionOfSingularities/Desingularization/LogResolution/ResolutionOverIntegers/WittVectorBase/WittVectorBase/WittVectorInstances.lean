import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Teichmuller
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase

universe u

variable (p : ℕ) [hp : Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

instance instIsDomainWittVector : IsDomain (WittVector p k) := inferInstance

instance instIsDiscreteValuationRingWittVector : IsDiscreteValuationRing (WittVector p k) := inferInstance

instance instIsNoetherianRingWittVector : IsNoetherianRing (WittVector p k) := inferInstance

theorem constantCoeff_natCast (n : ℕ) :
    WittVector.constantCoeff (n : WittVector p k) = (n : k) :=
  map_natCast _ n

instance instCharZeroWittVector : CharZero (WittVector p k) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra hn0
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.out.ne_one
  push_cast at hn
  rcases mul_eq_zero.1 hn with h | h
  · exact (WittVector.irreducible p (k := k)).ne_zero (pow_eq_zero_iff'.1 h).1
  · have := congrArg (WittVector.constantCoeff (p := p) (R := k)) h
    rw [constantCoeff_natCast, map_zero, CharP.cast_eq_zero_iff k p] at this
    exact hm this

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase
