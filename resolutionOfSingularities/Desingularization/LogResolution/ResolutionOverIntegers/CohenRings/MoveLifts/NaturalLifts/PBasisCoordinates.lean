import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace UniversalQuotientRing

universe w

theorem ne_zero_of_isPBasis {p : ℕ} [Fact p.Prime] {A : Type w} [CommRing A] [Nontrivial A] {n : ℕ}
    {t : Fin n → A} (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p t) (i : Fin n) : t i ≠ 0 := by
  classical
  intro h0
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let ei : Fin n → Fin p := fun j => if j = i then ⟨1, hp1⟩ else ⟨0, by omega⟩
  obtain ⟨c, -, huniq⟩ := hP 0
  let c1 : (Fin n → Fin p) → A := fun α => if α = ei then 1 else 0
  let c0 : (Fin n → Fin p) → A := fun _ => 0
  have e0 : (0 : A) = ∑ α, c0 α ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t α := by
    simp [c0, zero_pow hp0]
  have hmono : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t ei = 0 := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [ei, h0]
  have e1 : (0 : A) = ∑ α, c1 α ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t α := by
    rw [Finset.sum_eq_single ei]
    · simp [c1, hmono]
    · intro b _ hb
      simp [c1, hb, zero_pow hp0]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h01 : c0 = c1 := (huniq c0 e0).trans (huniq c1 e1).symm
  have := congrFun h01 ei
  simp [c0, c1] at this

theorem mk_coord_ne_zero {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type w} [CommRing S] (Ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    [Nontrivial (S ⧸ Ideal.span {(p : S)})] (i : Fin n) :
    Ideal.Quotient.mk (Ideal.span {(p : S)}) (Ch.coord i) ≠ 0 :=
  ne_zero_of_isPBasis Ch.fpair.2.2 i

end UniversalQuotientRing

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
