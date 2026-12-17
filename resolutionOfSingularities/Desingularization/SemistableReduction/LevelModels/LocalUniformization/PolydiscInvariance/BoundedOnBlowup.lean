import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IntegralElementDenominator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MultiplicativeWeight
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedLeadingTerm
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem boundedOnBlowupAndDivisors_of_weightedBoundProperties (h : WeightedBoundProperties vk) : BoundedOnBlowupAndDivisors vk := by
  refine ⟨?_, ?_⟩
  · intro K _ _ σ _ w ρ τ S y T j hρ hτ hSn hSR hTS hjT hjU hS hT hy hyc f hf
    classical
    have hjS := hTS hjT
    have hj0 : j ≠ 0 := hjU.2.1
    have hvj : w.v j ≠ 0 := toFun_ne_zero_of_isUnitIn w hjU
    have hjinv : IsBoundedOnPolydisc w ρ (τ j⁻¹) (w.v j)⁻¹ := isBoundedOnPolydisc_inv_of_isUnitIn h w hρ τ hτ hjU (hT j hjT)
    have hA0G : Algebra.adjoin vk.integer ((S : Set K) ∪ (fun f => f / j) '' T) ≤ boundedByOneSubalgebra h w hρ τ := by
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | ⟨g, hgT, rfl⟩)
      · exact hS x hx
      · show IsBoundedOnPolydisc w ρ (τ (g / j)) 1
        rw [div_eq_mul_inv, map_mul, ← mul_inv_cancel₀ hvj]
        exact h.mul hρ (hT g hgT) hjinv
    have hA0L : Algebra.adjoin vk.integer ((S : Set K) ∪ (fun f => f / j) '' T) ≤ awaySubalgebra S hjS := by
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | ⟨g, hgT, rfl⟩)
      · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
      · refine ⟨1, ?_⟩
        have e : j ^ 1 * (g / j) = g := by field_simp
        rw [e]; exact hTS hgT
    have hChartLeBounded : normalizedBlowupChart S T j ≤ boundedByOneSubalgebra h w hρ τ := by
      unfold normalizedBlowupChart GlobalPrincipalization.normalization
      rw [Algebra.adjoin_le_iff]
      intro x hx
      have hx' : IsIntegral (Algebra.adjoin vk.integer ((S : Set K) ∪ (fun f => f / j) '' T)) x := hx
      obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_isIntegral S hSn hjS _ hA0L hx'
      have hxe : τ x = τ (j ^ N * x) * (τ j⁻¹) ^ N := by
        rw [← map_pow, ← map_mul]; congr 1
        rw [mul_comm (j ^ N) x, mul_assoc, ← mul_pow, mul_inv_cancel₀ hj0, one_pow, mul_one]
      have hbx : IsBoundedOnPolydisc w ρ (τ x) (1 * ((w.v j)⁻¹) ^ N) := by
        rw [hxe]; exact h.mul hρ (hS _ hN) (isBoundedOnPolydisc_pow h w hρ hjinv N)
      obtain ⟨p, hpm, hpx⟩ := hx'
      show IsBoundedOnPolydisc w ρ (τ x) 1
      refine h.integral (p.map ((τ : K →+* MvPowerSeries σ K).comp (algebraMap _ K))) hρ hbx (hpm.map _)
        (fun i => ?_) ?_
      · rw [Polynomial.coeff_map]; exact hA0G (p.coeff i).2
      · rw [Polynomial.eval_map]
        have h2 := Polynomial.hom_eval₂ p (algebraMap _ K) (τ : K →+* MvPowerSeries σ K) x
        rw [hpx, map_zero] at h2
        exact h2.symm
    obtain ⟨P, hP, rfl⟩ := hy
    have hyG : localizationAt (normalizedBlowupChart S T j) P ≤ boundedByOneSubalgebra h w hρ τ := by
      unfold localizationAt
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | ⟨b, hbP, rfl⟩)
      · exact hChartLeBounded hx
      · have hb0 : (b : K) ≠ 0 := fun h0 => hbP (by
          have : b = 0 := Subtype.ext h0
          rw [this]; exact P.zero_mem)
        have hby : (b : K) ∈ localizationAt (normalizedBlowupChart S T j) P := Algebra.subset_adjoin (Or.inl b.2)
        have hbiy : (b : K)⁻¹ ∈ localizationAt (normalizedBlowupChart S T j) P := Algebra.subset_adjoin (Or.inr ⟨b, hbP, rfl⟩)
        have hbUy : IsUnitIn (localizationAt (normalizedBlowupChart S T j) P) b := ⟨hby, hb0, hbiy⟩
        have hv1 : w.v b = 1 := by
          have := hyc.2 b hby
          exact le_antisymm this.1 (not_lt.mp fun hlt => (this.2.mp hlt) hbUy)
        have hbU : IsUnitIn w.R b := ⟨hyc.1 hby, hb0, hyc.1 hbiy⟩
        show IsBoundedOnPolydisc w ρ (τ (b : K)⁻¹) 1
        have := isBoundedOnPolydisc_inv_of_isUnitIn h w hρ τ hτ hbU (by rw [hv1]; exact hChartLeBounded b.2)
        rwa [hv1, inv_one] at this
    exact hyG hf
  · intro K _ _ σ _ w ρ τ y p m hρ hτ hyR hy hp hpU hpB hm hrad
    classical
    obtain ⟨-, n, hn⟩ := hrad
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hn
    have ha' : (a : K) * m = p ^ n := by rw [← ha]; rfl
    have hBm := hy m hm
    have hBa := hy a a.2
    have hprod : IsBoundedOnPolydisc w ρ (τ m * τ a) (w.v p ^ n) := by
      rw [← map_mul, mul_comm, ha', map_pow]; exact isBoundedOnPolydisc_pow h w hρ hpB n
    refine ⟨hBm.1, fun d => ?_⟩
    have hc := h.cancel hρ hBm hBa hprod d 0
    have hrp0 : radiusPow ρ 0 = 1 := by simp [radiusPow]
    rw [coeff_zero_eq_constantCoeff_apply, hτ, hrp0, mul_one] at hc
    have hmR := hyR hm
    have haR := hyR a.2
    have hvp : w.v p ^ n = w.v a * w.v m := by
      rw [← toFun_pow w hpU.1, ← ha', w.mul _ haR _ hmR]
    have hvpn : w.v p ^ n ≠ 0 := pow_ne_zero _ (toFun_ne_zero_of_isUnitIn w hpU)
    have hva : 0 < w.v a := lt_of_le_of_ne (w.nonneg _) (fun h0 => hvpn (by rw [hvp, ← h0, zero_mul]))
    rw [hvp] at hc
    nlinarith

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
