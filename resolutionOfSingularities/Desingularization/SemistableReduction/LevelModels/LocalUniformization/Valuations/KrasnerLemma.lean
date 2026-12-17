import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.KrasnerLemma
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_natCast_le_one (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem valuation_eval_le_one (P : Polynomial Ω) (x : Ω) (hP : ∀ i, w (P.coeff i) ≤ 1) (hx : w x ≤ 1) :
    w (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine w.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hP i) (pow_le_one' hx _)

theorem valuation_taylor_coeff_le_one (G : Polynomial Ω) (r : Ω) (hG : ∀ i, w (G.coeff i) ≤ 1)
    (hr : w r ≤ 1) (n : ℕ) : w ((taylor r G).coeff n) ≤ 1 := by
  rw [taylor_coeff]
  refine valuation_eval_le_one _ _ (fun i => ?_) hr
  rw [hasseDeriv_coeff, map_mul]
  exact mul_le_one' (valuation_natCast_le_one _) (hG _)

theorem minpoly_map_dvd_of_eval_eq_zero (E : IntermediateField k Ω) (G : Polynomial Ω) (hG : ∀ i, G.coeff i ∈ E)
    {x : Ω} (hx : G.eval x = 0) : (minpoly E x).map (algebraMap E Ω) ∣ G := by
  have hl : G ∈ lifts (algebraMap E Ω) :=
    (lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hG n⟩, rfl⟩
  obtain ⟨q, hq⟩ := hl
  replace hq : q.map (algebraMap E Ω) = G := hq
  rw [← hq]
  refine Polynomial.map_dvd _ (minpoly.dvd E x ?_)
  rw [aeval_def, eval₂_eq_eval_map, hq, hx]

theorem valuation_sub_eq_of_aeval_minpoly_eq_zero {L : IntermediateField k Ω} (hL : IsConjugateInvariantValuation w L) {a b a' : Ω} (ha : IsIntegral L a)
    (hb : b ∈ L) (ha' : aeval a' (minpoly L a) = 0) : w (a' - b) = w (a - b) := by
  set bL : L := ⟨b, hb⟩
  have e : a - b = a - algebraMap L Ω bL := rfl
  have hi : IsIntegral L (a - algebraMap L Ω bL) := ha.sub isIntegral_algebraMap
  rw [e]
  refine hL _ _ hi ?_
  rw [minpoly.sub_algebraMap, aeval_comp]
  simpa [bL] using ha'

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.KrasnerLemma
