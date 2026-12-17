import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.ReadingHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NaturalLiftHasPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeminormOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CommonNonzeroTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WittVectorResidue

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)

def valuationLtOneIdeal : Ideal O where
  carrier := {c | Vp.v c < 1}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (Vp.v.map_add a b) (max_lt ha hb)
  smul_mem' := fun c x hx => by
    show Vp.v (c * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (Vp.le_one c)) hx

noncomputable def wittVectorResidue : WittVector p O →+* O ⧸ valuationLtOneIdeal Vp :=
  (Ideal.Quotient.mk (valuationLtOneIdeal Vp)).comp WittVector.constantCoeff

theorem wittVectorResidue_eq_zero_iff (x : WittVector p O) : wittVectorResidue Vp x = 0 ↔ Vp.v (WittVector.constantCoeff x) < 1 := by
  unfold wittVectorResidue
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  rfl

theorem wittVectorResidue_teichmuller (c : O) : wittVectorResidue Vp (WittVector.teichmuller p c) = Ideal.Quotient.mk _ c := by
  unfold wittVectorResidue
  rw [RingHom.comp_apply, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

theorem wittVectorResidue_teichmuller_eq_zero {c : O} (hc : Vp.v c < 1) : wittVectorResidue Vp (WittVector.teichmuller p c) = 0 := by
  rw [wittVectorResidue_teichmuller]
  exact Ideal.Quotient.eq_zero_iff_mem.2 hc

theorem wittVectorResidue_p : wittVectorResidue Vp (p : WittVector p O) = 0 := by
  show Ideal.Quotient.mk _ (WittVector.constantCoeff (p : WittVector p O)) = 0
  rw [map_natCast, CharP.cast_eq_zero, map_zero]

theorem untiltNorm_eq_one_iff_wittVectorResidue_ne_zero {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (x : WittVector p O) :
    untiltNorm Vp ξ x = 1 ↔ wittVectorResidue Vp x ≠ 0 := by
  rw [GaussNormTeichmullerMonomials.untiltNorm_eq_one_iff (ChartDistanceProperties.untiltNormIsValuation Vp) hξ x, Ne, wittVectorResidue_eq_zero_iff, not_lt,
    ← WittVector.constantCoeff_apply]
  exact ⟨fun h => h.ge, fun h => le_antisymm (Vp.le_one _) h⟩

end

section
variable {S : Type*} [CommRing S] (ν : S → ℝ)

theorem apply_le_of_mem_span (h01 : ∀ x, 0 ≤ ν x ∧ ν x ≤ 1) (hmul : ∀ x y, ν (x * y) = ν x * ν y)
    (hadd : ∀ x y, ν (x + y) ≤ max (ν x) (ν y)) (h0 : ν 0 = 0) {T : Set S} {r : ℝ} (hr : 0 ≤ r)
    (hT : ∀ g ∈ T, ν g ≤ r) {x : S} (hx : x ∈ Ideal.span T) : ν x ≤ r := by
  induction hx using Submodule.span_induction with
  | mem g hg => exact hT g hg
  | zero => rw [h0]; exact hr
  | add a b _ _ ha hb => exact le_trans (hadd a b) (max_le ha hb)
  | smul c a _ ha =>
    rw [smul_eq_mul, hmul]
    exact le_trans (mul_le_of_le_one_left (h01 a).1 (h01 c).2) ha

theorem apply_le_pow_of_mem_span_pow (h01 : ∀ x, 0 ≤ ν x ∧ ν x ≤ 1) (hmul : ∀ x y, ν (x * y) = ν x * ν y)
    (hadd : ∀ x y, ν (x + y) ≤ max (ν x) (ν y)) (h0 : ν 0 = 0) {T : Set S} {r : ℝ} (hr : 0 ≤ r)
    (hT : ∀ g ∈ T, ν g ≤ r) (M : ℕ) {x : S} (hx : x ∈ Ideal.span T ^ M) : ν x ≤ r ^ M := by
  induction M generalizing x with
  | zero =>
    rw [pow_zero]
    exact (h01 x).2
  | succ M ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_)
      (fun a b ha hb => le_trans (hadd a b) (max_le ha hb))
    rw [hmul, pow_succ]
    exact mul_le_mul (ih ha) (apply_le_of_mem_span ν h01 hmul hadd h0 hr hT hb) (h01 b).1 (pow_nonneg hr M)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WittVectorResidue
