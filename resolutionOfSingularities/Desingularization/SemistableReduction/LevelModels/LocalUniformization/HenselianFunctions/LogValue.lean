import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NumBoundaryCoordRationalRank
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.LogValueSpan
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem logValue_normValuation_eq_log_norm (z : Ω) : logValue (normValuation Ω) z = Real.log ‖z‖ := rfl

theorem isGaussTuple_of_le {F G : IntermediateField k Ω} (h : F ≤ G) {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) G.val b r) : IsGaussTuple (normValuation Ω) F.val b r := by
  refine ⟨hG.1, fun p d => ?_⟩
  have h2 := hG.2 (MvPolynomial.map (inclusion h).toRingHom p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h2
  exact h2

theorem logValue_eval₂_mem_of_isGaussTuple {F : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) F.val b r) (V : Submodule ℚ ℝ) (hF : ∀ f : F, (f : Ω) ≠ 0 → logValue (normValuation Ω) (f : Ω) ∈ V)
    (hb : ∀ i, logValue (normValuation Ω) (b i) ∈ V) (p : MvPolynomial (Fin m) F)
    (hp : MvPolynomial.eval₂ (F.val : F →+* Ω) b p ≠ 0) : logValue (normValuation Ω) (MvPolynomial.eval₂ (F.val : F →+* Ω) b p) ∈ V := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hS : p.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
  set g : (Fin m →₀ ℕ) → ℝ≥0 := fun d => normValuation Ω ((p.coeff d : F) : Ω) * ∏ i, r i ^ d i with hg
  obtain ⟨d0, hd0, hmax⟩ := Finset.exists_max_image p.support g hS
  have hle : normValuation Ω (MvPolynomial.eval₂ (F.val : F →+* Ω) b p) ≤ g d0 := by
    rw [MvPolynomial.eval₂_eq']
    apply Valuation.map_sum_le
    intro d hd
    rw [map_mul, map_prod]
    have : ∀ i, normValuation Ω (b i ^ d i) = r i ^ d i := fun i => by rw [map_pow, hG.1 i]
    simp only [this]
    exact hmax d hd
  have hge : g d0 ≤ normValuation Ω (MvPolynomial.eval₂ (F.val : F →+* Ω) b p) := hG.2 p d0
  have heq : normValuation Ω (MvPolynomial.eval₂ (F.val : F →+* Ω) b p) = g d0 := le_antisymm hle hge
  have hc0 : ((p.coeff d0 : F) : Ω) ≠ 0 := by
    intro h; exact (MvPolynomial.mem_support_iff.1 hd0) (Subtype.ext h)
  have hr : ∀ i, (r i : ℝ) = ‖b i‖ := fun i => by
    have := hG.1 i; rw [← this]; rfl
  have hlg : logValue (normValuation Ω) (MvPolynomial.eval₂ (F.val : F →+* Ω) b p) =
      logValue (normValuation Ω) ((p.coeff d0 : F) : Ω) + ∑ i, (d0 i : ℝ) * logValue (normValuation Ω) (b i) := by
    unfold logValue
    rw [heq, hg]
    simp only [NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_pow]
    have hc : (0 : ℝ) < (normValuation Ω ((p.coeff d0 : F) : Ω) : ℝ) := by
      have : 0 < normValuation Ω ((p.coeff d0 : F) : Ω) := (Valuation.pos_iff _).2 hc0
      exact_mod_cast this
    have hprod : (0 : ℝ) < ∏ i, (r i : ℝ) ^ d0 i := by
      have h1 : (0 : ℝ) < (g d0 : ℝ) := by
        have : 0 < normValuation Ω (MvPolynomial.eval₂ (F.val : F →+* Ω) b p) := (Valuation.pos_iff _).2 hp
        rw [heq] at this; exact_mod_cast this
      rw [hg] at h1
      simp only [NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_pow] at h1
      exact pos_of_mul_pos_right h1 hc.le
    rw [Real.log_mul hc.ne' hprod.ne', Real.log_prod (fun i _ => by
      intro h0; exact hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow, hr i]; rfl
  rw [hlg]
  refine V.add_mem (hF _ hc0) (V.sum_mem fun i _ => ?_)
  have : (d0 i : ℝ) * logValue (normValuation Ω) (b i) = (d0 i : ℕ) • logValue (normValuation Ω) (b i) := by rw [nsmul_eq_mul]
  rw [this]; exact V.nsmul_mem (hb i) _

theorem logValue_adjoin_mem_of_isGaussTuple_of_le {F G : IntermediateField k Ω} (hFG : F ≤ G) {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) G.val b r) (V : Submodule ℚ ℝ) (hF : ∀ f ∈ F, f ≠ 0 → logValue (normValuation Ω) f ∈ V)
    (hb : ∀ i, logValue (normValuation Ω) (b i) ∈ V) : ∀ z ∈ adjoinParams F b, z ≠ 0 → logValue (normValuation Ω) z ∈ V := by
  have hIsGaussTupleSub := isGaussTuple_of_le hFG hG
  have hF' : ∀ f : F, (f : Ω) ≠ 0 → logValue (normValuation Ω) (f : Ω) ∈ V := fun f hf => hF f f.2 hf
  intro z hz hz0
  have hle : adjoinParams F b ≤ (IntermediateField.adjoin F (Set.range b)).restrictScalars k := by
    refine sup_le (fun x hx => ?_) ?_
    · exact (IntermediateField.adjoin F (Set.range b)).algebraMap_mem ⟨x, hx⟩
    · rw [IntermediateField.adjoin_le_iff]
      intro y hy
      exact IntermediateField.subset_adjoin F _ hy
  have hz' := hle hz
  rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_adjoin_iff_div] at hz'
  obtain ⟨P, hP, Q, hQ, rfl⟩ := hz'
  rw [Algebra.adjoin_range_eq_range_aeval] at hP hQ
  obtain ⟨p, rfl⟩ := hP
  obtain ⟨q, rfl⟩ := hQ
  change MvPolynomial.aeval b p / MvPolynomial.aeval b q ≠ 0 at hz0
  change logValue (normValuation Ω) (MvPolynomial.aeval b p / MvPolynomial.aeval b q) ∈ V
  have hq0 : MvPolynomial.aeval b q ≠ 0 := fun h => hz0 (by rw [h, div_zero])
  have hp0 : MvPolynomial.aeval b p ≠ 0 := fun h => hz0 (by rw [h, zero_div])
  have e : ∀ s : MvPolynomial (Fin m) F, MvPolynomial.aeval b s = MvPolynomial.eval₂ (F.val : F →+* Ω) b s := fun s => rfl
  have hlg : logValue (normValuation Ω) (MvPolynomial.aeval b p / MvPolynomial.aeval b q) =
      logValue (normValuation Ω) (MvPolynomial.aeval b p) - logValue (normValuation Ω) (MvPolynomial.aeval b q) := by
    rw [div_eq_mul_inv, logValue_mul hp0 (inv_ne_zero hq0), logValue_inv]; ring
  rw [hlg]
  refine V.sub_mem ?_ ?_
  · rw [e] at hp0 ⊢; exact logValue_eval₂_mem_of_isGaussTuple hIsGaussTupleSub V hF' hb p hp0
  · rw [e] at hq0 ⊢; exact logValue_eval₂_mem_of_isGaussTuple hIsGaussTupleSub V hF' hb q hq0

end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
