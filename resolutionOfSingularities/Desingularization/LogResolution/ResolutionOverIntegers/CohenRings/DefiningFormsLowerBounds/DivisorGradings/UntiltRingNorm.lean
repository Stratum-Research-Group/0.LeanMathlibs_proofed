import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ValuationSubalgebraCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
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

def openUnitBallIdeal : Ideal R where
  carrier := {a | untiltRingNorm V ξ (e0 a) < 1}
  zero_mem' := by show untiltRingNorm V ξ (e0 0) < 1; rw [map_zero, untiltRingNorm_zero hCy hd]; exact zero_lt_one
  add_mem' := fun {a b} ha hb => by
    show untiltRingNorm V ξ (e0 (a + b)) < 1
    rw [map_add]; exact lt_of_le_of_lt (untiltRingNorm_add_le_max hCy hd _ _) (max_lt ha hb)
  smul_mem' := fun c a ha => by
    show untiltRingNorm V ξ (e0 (c * a)) < 1
    rw [map_mul, untiltRingNorm_mul hCy hd]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (untiltRingNorm_le_one hCy hd _)) ha

theorem mem_normLtOneIdeal_iff (a : R) : a ∈ openUnitBallIdeal hCy hd R e0 ↔ untiltRingNorm V ξ (e0 a) < 1 := Iff.rfl

instance instIsPrimeOpenUnitBallIdeal : (openUnitBallIdeal hCy hd R e0).IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : R) ∈ openUnitBallIdeal hCy hd R e0 := h ▸ Submodule.mem_top
    rw [mem_normLtOneIdeal_iff, map_one, untiltRingNorm_one hCy hd] at h1
    exact lt_irrefl _ h1
  mem_or_mem' := fun {a b} hab => by
    rw [mem_normLtOneIdeal_iff, map_mul, untiltRingNorm_mul hCy hd] at hab
    by_contra hn
    rw [not_or, mem_normLtOneIdeal_iff, mem_normLtOneIdeal_iff, not_lt, not_lt] at hn
    have := mul_le_mul hn.1 hn.2 zero_le_one (by positivity)
    rw [one_mul] at this
    exact absurd hab (not_lt.2 this)

theorem kernelIdeal_le_normLtOneIdeal : kernelIdeal R e0 ≤ openUnitBallIdeal hCy hd R e0 := fun a ha => by
  rw [mem_normLtOneIdeal_iff, RingHom.mem_ker.mp ha, untiltRingNorm_zero hCy hd]
  exact zero_lt_one

variable [IsDomain (UntiltRing V ξ)] {m : ℕ} (t : Fin m → Λ)
  (hadm : ∀ i, untiltFieldNorm V ξ (algebraMap _ (UntiltField V ξ) (e0 (algebraMap Λ R (t i)))) < 1)
  (hbdd : ∀ a : Λ, untiltFieldNorm V ξ (algebraMap _ (UntiltField V ξ) (e0 (algebraMap Λ R a))) ≤ 1)

theorem untiltPoint_ring_eq_localizationAt_kernelIdeal : (untiltPointOfLocalization R e0 t hd hadm hbdd).R = localizationAt R (kernelIdeal R e0) := rfl

theorem untiltPoint_valuation_coe (x : R) : (untiltPointOfLocalization R e0 t hd hadm hbdd).seminorm (x : K) = untiltRingNorm V ξ (e0 x) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm
  rw [dif_pos (show (x : K) ∈ (untiltPointOfLocalization R e0 t hd hadm hbdd).R from le_localizationAt _ _ x.2)]
  show ((untiltFieldNorm V ξ (localizationLift R e0 ⟨x, le_localizationAt _ _ x.2⟩) : NNReal) : ℝ) = _
  rw [localizationLift_coe, (hCy ξ hd).2.2.2.2.2.1]

theorem localizationAt_openUnitBallIdeal_le_localizationAt_kernelIdeal : localizationAt R (openUnitBallIdeal hCy hd R e0) ≤ localizationAt R (kernelIdeal R e0) := by
  apply Algebra.adjoin_le
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact le_localizationAt _ _ hx
  · exact inv_mem_localizationAt _ _ (fun h => hb (kernelIdeal_le_normLtOneIdeal hCy hd R e0 h))

theorem exists_fraction_untiltPoint_valuation (f : K) (hf : f ∈ localizationAt R (openUnitBallIdeal hCy hd R e0)) : ∃ a b : R, b ∉ openUnitBallIdeal hCy hd R e0 ∧
    f * (b : K) = a ∧ (untiltPointOfLocalization R e0 t hd hadm hbdd).seminorm f = untiltRingNorm V ξ (e0 a) := by
  obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt R (openUnitBallIdeal hCy hd R e0) inferInstance f hf
  refine ⟨a, b, hb, e, ?_⟩
  have hb1 : untiltRingNorm V ξ (e0 b) = 1 := le_antisymm (untiltRingNorm_le_one hCy hd _) (not_lt.1 hb)
  have h := valuation_mul hCy (untiltPointOfLocalization R e0 t hd hadm hbdd) (localizationAt_openUnitBallIdeal_le_localizationAt_kernelIdeal hCy hd R e0 hf) (le_localizationAt _ _ b.2)
  rw [e, untiltPoint_valuation_coe hCy hd R e0 t hadm hbdd, untiltPoint_valuation_coe hCy hd R e0 t hadm hbdd, hb1] at h
  rw [h]; simp

theorem untiltPoint_center_mem_spec : IsCenter (untiltPointOfLocalization R e0 t hd hadm hbdd) (localizationAt R (openUnitBallIdeal hCy hd R e0)) ∧
    localizationAt R (openUnitBallIdeal hCy hd R e0) ∈ spec R := by
  refine ⟨⟨localizationAt_openUnitBallIdeal_le_localizationAt_kernelIdeal hCy hd R e0, fun f hf => ?_⟩, ⟨_, inferInstance, rfl⟩⟩
  obtain ⟨a, b, hb, e, hv⟩ := exists_fraction_untiltPoint_valuation hCy hd R e0 t hadm hbdd f hf
  refine ⟨by rw [hv]; exact_mod_cast untiltRingNorm_le_one hCy hd _, ?_⟩
  rw [hv]
  constructor
  · rintro ha ⟨-, hf0, hfi⟩
    obtain ⟨a', b', -, -, hv'⟩ := exists_fraction_untiltPoint_valuation hCy hd R e0 t hadm hbdd f⁻¹ hfi
    have h := valuation_mul hCy (untiltPointOfLocalization R e0 t hd hadm hbdd) (localizationAt_openUnitBallIdeal_le_localizationAt_kernelIdeal hCy hd R e0 hf)
      (localizationAt_openUnitBallIdeal_le_localizationAt_kernelIdeal hCy hd R e0 hfi)
    rw [mul_inv_cancel₀ hf0, valuation_one hCy, hv, hv'] at h
    have h1 : ((untiltRingNorm V ξ (e0 a') : NNReal) : ℝ) ≤ 1 := by exact_mod_cast untiltRingNorm_le_one hCy hd _
    nlinarith [NNReal.coe_nonneg (untiltRingNorm V ξ (e0 a))]
  · intro hn
    by_contra ha
    apply hn
    have ha' : a ∉ openUnitBallIdeal hCy hd R e0 := fun h => ha (by exact_mod_cast (mem_normLtOneIdeal_iff hCy hd R e0 a).1 h)
    have ha0 := coe_ne_zero_of_notMem ha'
    have hb0 := coe_ne_zero_of_notMem hb
    have hx : f = a / b := by rw [eq_div_iff hb0, e]
    refine ⟨hf, ?_, ?_⟩
    · rw [hx]; exact div_ne_zero ha0 hb0
    · rw [hx, inv_div, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (le_localizationAt _ _ b.2) (inv_mem_localizationAt _ _ ha')

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
