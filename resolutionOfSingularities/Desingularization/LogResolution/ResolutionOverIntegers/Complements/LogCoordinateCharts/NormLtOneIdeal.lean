import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SeminormIntegerSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Algebra Λ (WittVector p O)]
variable {V : PerfectCompleteValuation p O} {ξ : WittVector p O} (hCy : UntiltFieldIsValued V) (hd : IsDistinguished V ξ)
include hCy hd

theorem untiltRingNorm_mul (x y : UntiltRing V ξ) : untiltRingNorm V ξ (x * y) = untiltRingNorm V ξ x * untiltRingNorm V ξ y := by
  have h := (hCy ξ hd).2.2.2.2.2.1
  rw [← h, ← h, ← h, map_mul, (hCy ξ hd).2.2.1]

theorem untiltRingNorm_add_le_max (x y : UntiltRing V ξ) : untiltRingNorm V ξ (x + y) ≤ max (untiltRingNorm V ξ x) (untiltRingNorm V ξ y) := by
  have h := (hCy ξ hd).2.2.2.2.2.1
  rw [← h, ← h, ← h, map_add]
  exact (hCy ξ hd).2.2.2.1 _ _

theorem untiltRingNorm_zero : untiltRingNorm V ξ 0 = 0 := by
  have h := (hCy ξ hd).2.2.2.2.2.1
  rw [← h, map_zero]
  exact ((hCy ξ hd).2.2.2.2.1 0).2 rfl

theorem untiltRingNorm_one : untiltRingNorm V ξ 1 = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), (hCy ξ hd).1]
  exact (ChartDistanceProperties.untiltNormIsValuation V ξ hd).2.2.2.2.2.2.2.2.2.1 1 isUnit_one

variable (R : Subalgebra Λ K) (e0 : R →+* UntiltRing V ξ)

def normLtOneIdeal : Ideal R where
  carrier := {a | untiltRingNorm V ξ (e0 a) < 1}
  zero_mem' := by show untiltRingNorm V ξ (e0 0) < 1; rw [map_zero, untiltRingNorm_zero hCy hd]; exact zero_lt_one
  add_mem' := fun {a b} ha hb => by
    show untiltRingNorm V ξ (e0 (a + b)) < 1
    rw [map_add]; exact lt_of_le_of_lt (untiltRingNorm_add_le_max hCy hd _ _) (max_lt ha hb)
  smul_mem' := fun c a ha => by
    show untiltRingNorm V ξ (e0 (c * a)) < 1
    rw [map_mul, untiltRingNorm_mul hCy hd]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (untiltRingNorm_le_one hCy hd _)) ha

theorem mem_normLtOneIdeal_iff (a : R) : a ∈ normLtOneIdeal hCy hd R e0 ↔ untiltRingNorm V ξ (e0 a) < 1 := Iff.rfl

instance instIsPrimeNormLtOneIdeal : (normLtOneIdeal hCy hd R e0).IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : R) ∈ normLtOneIdeal hCy hd R e0 := h ▸ Submodule.mem_top
    rw [mem_normLtOneIdeal_iff, map_one, untiltRingNorm_one hCy hd] at h1
    exact lt_irrefl _ h1
  mem_or_mem' := fun {a b} hab => by
    rw [mem_normLtOneIdeal_iff, map_mul, untiltRingNorm_mul hCy hd] at hab
    by_contra hn
    rw [not_or, mem_normLtOneIdeal_iff, mem_normLtOneIdeal_iff, not_lt, not_lt] at hn
    have := mul_le_mul hn.1 hn.2 zero_le_one (by positivity)
    rw [one_mul] at this
    exact absurd hab (not_lt.2 this)

variable [IsDomain (UntiltRing V ξ)] (hΛ : ∀ a : Λ, e0 (algebraMap Λ R a) = algebraMap Λ (UntiltRing V ξ) a)

theorem untiltPointOfRingHom_support : (untiltPointOfRingHom R e0 hd hΛ).R = localizationAt R (untiltKernel R e0) := rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
