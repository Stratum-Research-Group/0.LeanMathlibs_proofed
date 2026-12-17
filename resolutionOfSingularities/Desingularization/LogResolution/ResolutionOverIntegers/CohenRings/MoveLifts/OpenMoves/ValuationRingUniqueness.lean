import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.FormallyUnramifiedNilpotentUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.EtaleCoordsCongruence
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem ringHom_eq_of_formallyUnramified_valuationRing (Vp : PerfectCompleteValuation p O) : EqOfEtaleCoordsOfCongModLtOne Vp := by
  intro kb K _ _ _ _ A r C φ φ' hE hc hlt
  obtain ⟨h, hpb⟩ := hE
  obtain ⟨ϖ, hϖ, hm⟩ := hlt
  have hq : ringExpChar kb = p := by
    haveI : ExpChar kb p := ExpChar.prime Fact.out
    exact ringExpChar.eq kb p
  rw [hq] at hpb
  have key : ∀ n : ℕ, ∀ x, ϖ ^ p ^ n ∣ φ x - φ' x := by
    intro n
    induction n with
    | zero => intro x; simpa using Ideal.mem_span_singleton.1 (hm x)
    | succ n ih =>
      intro x
      obtain ⟨c, hx, -⟩ := hpb x
      rw [hx, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun α _ => ?_
      have hmono : φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial (fun i => (⟨C.finCoords i, h i⟩ : A)) α) =
          φ' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial (fun i => (⟨C.finCoords i, h i⟩ : A)) α) := by
        simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial, map_prod, map_pow]
        exact Finset.prod_congr rfl fun i _ => congrArg (· ^ _) (hc _ (h i))
      rw [map_mul, map_mul, map_pow, map_pow, hmono, ← sub_mul, ← sub_pow_char, pow_succ, pow_mul]
      exact (pow_dvd_pow_of_dvd (ih _) p).mul_right _
  refine RingHom.ext fun x => sub_eq_zero.1 (Vp.eq_zero _ ?_)
  by_contra hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hne) hϖ
  obtain ⟨c, hc'⟩ := key n x
  have h1 : Vp.v (φ x - φ' x) ≤ Vp.v ϖ ^ n := by
    rw [hc', map_mul, map_pow]
    exact (mul_le_of_le_one_right (by positivity) (Vp.le_one c)).trans
      (pow_le_pow_of_le_one (by positivity) hϖ.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
  exact absurd hn (not_lt.2 h1)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
