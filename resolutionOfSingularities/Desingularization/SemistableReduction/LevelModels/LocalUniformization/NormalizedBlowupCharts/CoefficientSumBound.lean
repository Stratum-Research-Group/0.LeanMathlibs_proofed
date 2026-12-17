import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LeadingOneSupport
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DeformationFixesTorusInvariantSeminorm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem sum_lt_sum_of_le_of_ne {ι : Type} [Fintype ι] {m d : ι →₀ ℕ} (hle : m ≤ d) (hne : m ≠ d) :
    ∑ a, m a < ∑ a, d a := by
  refine Finset.sum_lt_sum (fun a _ => hle a) ?_
  by_contra hc
  have hc' : ∀ a, d a ≤ m a := fun a => not_lt.mp (fun h => hc ⟨a, Finset.mem_univ a, h⟩)
  exact hne (Finsupp.ext fun a => le_antisymm (hle a) (hc' a))

theorem toFun_le_of_forall_coeff_sum_mul_le {ι : Type} [Fintype ι] [DecidableEq ι] (w : SeminormPoint vk K) {α : Type} (s : Finset α)
    (E : α → ι →₀ ℕ) (hE : Set.InjOn E s) (T : α → K) (hT : ∀ a ∈ s, T a ∈ w.R) {B : ℝ} (hB : 0 ≤ B)
    (hy : ∀ m, (∑ a ∈ s, T a * coeff m (onePlusXPow K (E a))) ∈ w.R ∧ w.v (∑ a ∈ s, T a * coeff m (onePlusXPow K (E a))) ≤ B) :
    ∀ a ∈ s, w.v (T a) ≤ B := by
  classical
  have step : ∀ a ∈ s, (∀ b ∈ s, E a ≤ E b → b ≠ a → w.v (T b) ≤ B) → w.v (T a) ≤ B := by
    intro a ha ih
    have e := (Finset.add_sum_erase s (fun b => T b * coeff (E a) (onePlusXPow K (E b))) ha).symm
    rw [(isSupportedBelowWithLeadingOne_onePlusXPow (vk := vk) (K := K) (E a)).2.1, mul_one] at e
    have hT' : T a = (∑ b ∈ s, T b * coeff (E a) (onePlusXPow K (E b))) -
        ∑ b ∈ s.erase a, T b * coeff (E a) (onePlusXPow K (E b)) := by
      rw [e]; ring
    have hs := sum_mem_support_and_toFun_sum_le w (s.erase a) (fun b => T b * coeff (E a) (onePlusXPow K (E b))) hB (fun b hb => by
      have hb' := Finset.mem_erase.mp hb
      have hc := mem_support_and_le_one_of_mem_bot w ((isSupportedBelowWithLeadingOne_onePlusXPow (vk := vk) (K := K) (E b)).2.2 (E a))
      refine ⟨w.R.mul_mem (hT b hb'.2) hc.1, ?_⟩
      rw [w.mul _ (hT b hb'.2) _ hc.1]
      by_cases hu : coeff (E a) (onePlusXPow K (E b)) = 0
      · rw [hu, toFun_zero, mul_zero]; exact hB
      · have hle := (isSupportedBelowWithLeadingOne_onePlusXPow (vk := vk) (K := K) (E b)).1 (E a) hu
        have := ih b hb'.2 hle hb'.1
        calc w.v (T b) * w.v (coeff (E a) (onePlusXPow K (E b))) ≤ B * 1 :=
              mul_le_mul this hc.2 (w.nonneg _) hB
          _ = B := mul_one _)
    rw [hT']
    exact (toFun_sub_le_max w (hy (E a)).1 hs.1).trans (max_le (hy (E a)).2 hs.2)
  have main : ∀ n, ∀ a ∈ s, s.sup (fun b => ∑ i, E b i) ≤ (∑ i, E a i) + n → w.v (T a) ≤ B := by
    intro n
    induction n with
    | zero =>
      intro a ha hm
      refine step a ha fun b hb hle hne => ?_
      exfalso
      have h1 := Finset.le_sup (f := fun b => ∑ i, E b i) hb
      have := sum_lt_sum_of_le_of_ne hle (fun h => hne (hE hb ha h.symm)); omega
    | succ n ih =>
      intro a ha hm
      refine step a ha fun b hb hle hne => ih b hb ?_
      have := sum_lt_sum_of_le_of_ne hle (fun h => hne (hE hb ha h.symm)); omega
  intro a ha
  exact main _ a ha (Nat.le_add_left _ _)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DeformationFixesTorusInvariantSeminorm
