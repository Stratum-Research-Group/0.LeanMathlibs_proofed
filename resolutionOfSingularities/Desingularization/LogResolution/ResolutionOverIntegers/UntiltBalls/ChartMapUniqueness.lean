import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Mathlib.RingTheory.Unramified.Finite
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal
open scoped TensorProduct

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace UntiltRingNorm

lemma untiltRingNorm_mk {V : PerfectCompleteValuation p O} {ξ : WittVector p O} (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ)
    (a : WittVector p O) :
    untiltRingNorm V ξ (Ideal.Quotient.mk _ a) = untiltNorm V ξ a := by
  unfold untiltRingNorm
  apply (hN ξ hξ).2.2.2.2.2.2.1
  rw [← Ideal.Quotient.eq]
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective _

lemma untiltRingNorm_mul {V : PerfectCompleteValuation p O} {ξ : WittVector p O} (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ)
    (x y : UntiltRing V ξ) :
    untiltRingNorm V ξ (x * y) = untiltRingNorm V ξ x * untiltRingNorm V ξ y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, untiltRingNorm_mk hN hξ, untiltRingNorm_mk hN hξ, untiltRingNorm_mk hN hξ]
  exact (hN ξ hξ).2.1 a b

lemma untiltRingNorm_add_le {V : PerfectCompleteValuation p O} {ξ : WittVector p O} (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ)
    (x y : UntiltRing V ξ) :
    untiltRingNorm V ξ (x + y) ≤ max (untiltRingNorm V ξ x) (untiltRingNorm V ξ y) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_add, untiltRingNorm_mk hN hξ, untiltRingNorm_mk hN hξ, untiltRingNorm_mk hN hξ]
  exact (hN ξ hξ).2.2.1 a b

lemma untiltRingNorm_le_one {V : PerfectCompleteValuation p O} {ξ : WittVector p O} (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ)
    (x : UntiltRing V ξ) : untiltRingNorm V ξ x ≤ 1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [untiltRingNorm_mk hN hξ]
  exact (hN ξ hξ).2.2.2.2.2.1 a

lemma untiltRingNorm_eq_zero_iff {V : PerfectCompleteValuation p O} {ξ : WittVector p O} (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ)
    (x : UntiltRing V ξ) :
    untiltRingNorm V ξ x = 0 ↔ x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [untiltRingNorm_mk hN hξ, Ideal.Quotient.eq_zero_iff_mem]
  exact (hN ξ hξ).2.2.2.2.1 a

end UntiltRingNorm

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
