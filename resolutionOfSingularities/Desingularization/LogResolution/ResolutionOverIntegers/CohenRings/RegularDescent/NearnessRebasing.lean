import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartNearness
open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace UntiltNormQuotientCongr

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_congr (V : PerfectCompleteValuation p O) {ξ ξ' x x' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (hx : x - x' ∈ Ideal.span {ξ}) : untiltNorm V ξ x = untiltNorm V ξ' x' := by
  unfold untiltNorm
  have hI : ∀ c : O, Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O)) := fun c => by
    rw [Ideal.span_insert, Ideal.span_insert, h]
  have hset : {c : O | x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))} =
      {c : O | x' ∈ Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O))} := by
    ext c
    simp only [Set.mem_ofPred_eq]
    rw [← hI c]
    have hle : Ideal.span {ξ} ≤ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
      Ideal.span_mono (by simp)
    constructor
    · intro h1
      have := Ideal.sub_mem _ h1 (hle hx)
      rwa [sub_sub_cancel] at this
    · intro h1
      have := Ideal.add_mem _ (hle hx) h1
      rwa [sub_add_cancel] at this
  rw [hset]

theorem untiltRingNorm_quotEquivOfEq (V : PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (y : UntiltRing V ξ) : untiltRingNorm V ξ' (Ideal.quotEquivOfEq h y) = untiltRingNorm V ξ y := by
  unfold untiltRingNorm
  apply untiltNorm_congr V h.symm
  have e1 := Function.surjInv_eq (f := Ideal.Quotient.mk (Ideal.span {ξ'})) Ideal.Quotient.mk_surjective
    (Ideal.quotEquivOfEq h y)
  have e2 : Ideal.Quotient.mk (Ideal.span {ξ'})
      (Function.surjInv (f := Ideal.Quotient.mk (Ideal.span {ξ})) Ideal.Quotient.mk_surjective y) =
      Ideal.quotEquivOfEq h y := by
    rw [← Ideal.quotEquivOfEq_mk h, Function.surjInv_eq (f := Ideal.Quotient.mk (Ideal.span {ξ}))]
  exact Ideal.Quotient.eq.mp (e1.trans e2.symm)

theorem mk_eq_quotEquivOfEq_iff {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (y : WittVector p O ⧸ Ideal.span {ξ}) (w : WittVector p O) :
    Ideal.Quotient.mk (Ideal.span {ξ'}) w = Ideal.quotEquivOfEq h y ↔ Ideal.Quotient.mk (Ideal.span {ξ}) w = y := by
  rw [← Ideal.quotEquivOfEq_mk h w]
  exact (Ideal.quotEquivOfEq h).injective.eq_iff

end UntiltNormQuotientCongr

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormQuotientCongr Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MaxByValuation

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem chartFreeNearSpanInvariant (V : PerfectCompleteValuation p O) : ChartFreeNearSpanInvariant.{u, w} V := by
  intro Aa _ πI ξP ξP' h ηP ξQ ηQ
  unfold IsChartFreeNear
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, untiltRingNorm_quotEquivOfEq V h,
    mk_eq_quotEquivOfEq_iff h]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
