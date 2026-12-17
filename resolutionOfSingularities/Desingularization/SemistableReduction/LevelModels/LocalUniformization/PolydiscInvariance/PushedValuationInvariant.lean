import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CommutationSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

theorem pushedValuationInvariant (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hWeightedBoundProperties : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) : PushedValuationInvariant vk := by
  intro K _ _ σ _ η τ m e q v B A S h r htop hmv hfix hτq hball hr hfixB _hAfg _hfrA hh hkeep hle1 hfrS hkeepS hrep
  have P : PushBallHypotheses η τ q v B A S h r := ⟨htop, hmv, hfix, hτq, hball, hr, hfixB, hh, hkeep, hle1, hfrS, hkeepS, hrep⟩
  choose n hn b hb hb0 hv using fun j => hfrS (v j)
  have hH := P.toFun_pos
  have hbp : ∀ j, 0 < η.v (b j) := fun j => toFun_pos_of_support_eq_top htop (hb0 j)
  have hSb : 0 ≤ ∑ j, (η.v (b j))⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.2 (hbp j)).le
  set Sb := ∑ j, (η.v (b j))⁻¹ with hSbdef
  set μ₀ := η.v h / (1 + Sb) with hμ₀def
  have hμ₀ : 0 < μ₀ := div_pos hH (by linarith)
  have hμ₀h : μ₀ ≤ η.v h := div_le_self hH.le (by linarith)
  have hμ₀b : ∀ j, μ₀ ≤ η.v h * η.v (b j) := fun j => by
    rw [hμ₀def, div_le_iff₀ (by linarith)]
    have h1 : (η.v (b j))⁻¹ ≤ Sb :=
      Finset.single_le_sum (f := fun j => (η.v (b j))⁻¹) (fun j _ => (inv_pos.2 (hbp j)).le) (Finset.mem_univ j)
    have h2 : 1 ≤ η.v (b j) * (1 + Sb) := by
      have := mul_le_mul_of_nonneg_left h1 (hbp j).le
      rw [mul_inv_cancel₀ (hbp j).ne'] at this
      nlinarith [hbp j]
    nlinarith
  have hCj0 : ∀ j, 0 ≤ max (η.v (b j))⁻¹ (η.v (v j)) := fun j => le_trans (inv_pos.2 (hbp j)).le (le_max_left _ _)
  set Ct := 1 + ∑ j, max (η.v (b j))⁻¹ (η.v (v j)) with hCtdef
  have hsum0 : 0 ≤ ∑ j, max (η.v (b j))⁻¹ (η.v (v j)) := Finset.sum_nonneg fun j _ => hCj0 j
  have hCt : 0 < Ct := by linarith
  have hCjt : ∀ j, max (η.v (b j))⁻¹ (η.v (v j)) ≤ Ct := fun j => by
    have := Finset.single_le_sum (f := fun j => max (η.v (b j))⁻¹ (η.v (v j))) (fun j _ => hCj0 j) (Finset.mem_univ j)
    linarith
  refine ⟨μ₀ * min 1 (r / Ct), mul_pos hμ₀ (lt_min one_pos (div_pos hr hCt)), fun m' hm' hm'le η₁ hp => ?_⟩
  have hm'μ : m' ≤ μ₀ := le_trans hm'le (mul_le_of_le_one_right hμ₀.le (min_le_left _ _))
  have hm'h : m' ≤ η.v h := le_trans hm'μ hμ₀h
  have hδ : ∀ j, IsBoundedOnPolydisc η (Sum.elim (fun _ : Fin m ⊕ Fin e => m') (fun _ : σ => (1 : ℝ))) (doubleDiff τ B (v j)) r := fun j => by
    have b0 := P.isBoundedOnPolydisc_doubleDiff hWeightedBoundProperties hA hμ₀.le hμ₀h (v j) (n j) (b j) (hn j) (hb j) (hb0 j) (hv j) (hμ₀b j)
    have s := isBoundedOnPolydisc_schwarz hm' hm'μ b0 (P.coeff_doubleDiff_of_inl_zero (v j))
    refine hWeightedBoundProperties.mono s (fun i => ⟨by rcases i with a | s <;> simp [hm'.le], le_rfl⟩) ?_
    have hq : m' / μ₀ ≤ r / Ct := by
      rw [div_le_iff₀ hμ₀]
      calc m' ≤ μ₀ * min 1 (r / Ct) := hm'le
        _ ≤ μ₀ * (r / Ct) := mul_le_mul_of_nonneg_left (min_le_right _ _) hμ₀.le
        _ = r / Ct * μ₀ := mul_comm _ _
    calc max (η.v (b j))⁻¹ (η.v (v j)) * (m' / μ₀) ≤ Ct * (r / Ct) :=
          mul_le_mul (hCjt j) hq (div_nonneg hm'.le hμ₀.le) hCt.le
      _ = r := by field_simp
  refine hWeightedBoundProperties.frac τ (A := S) (fun _ => zero_le_one) hmv ⟨fun _ _ => by rw [hp.1]; trivial, fun x _ => ?_⟩ (fun f hf => ?_)
  · obtain ⟨a, ha, b', hb', hb0', hx⟩ := hfrS x
    exact ⟨a, ha, b', hb', by rw [hp.1, isUnitIn_top_iff]; exact hb0', hx⟩
  · have hρ : ∀ i, 0 ≤ Sum.elim (fun _ : σ => (1 : ℝ)) (Sum.elim (fun _ : Fin m => m') (fun _ : Fin e => r)) i :=
      fun i => by rcases i with s | a | j <;> simp [hm'.le, hr.le]
    have hρ' : ∀ i, 0 ≤ Sum.elim (fun _ : Fin m ⊕ Fin e => m') (fun _ : σ => (1 : ℝ)) i :=
      fun i => by rcases i with a | s <;> simp [hm'.le]
    have hs := hWeightedBoundProperties.subst (c := commutationSubst (fun j => doubleDiff τ B (v j))) hρ hρ' (P.isBoundedOnPolydisc_composeExpansions_of_isGaussPointOfBall hWeightedBoundProperties hA hB hm' hm'h hp f hf)
      (fun i => ⟨P.constantCoeff_commutationSubst i, by
        rcases i with s | a | j
        · simpa [commutationSubst] using (hWeightedBoundProperties.const (w := η) hρ').2 (Sum.inr s)
        · simpa [commutationSubst] using (hWeightedBoundProperties.const (w := η) hρ').2 (Sum.inl (Sum.inl a))
        · simpa [commutationSubst] using hδ j⟩)
    rw [← P.composeExpansions_eq_subst_commutationSubst hA hB f] at hs
    have hd := (hWeightedBoundProperties.dbl_iff B τ).1 hs
    refine ⟨fun d => by rw [hp.1]; trivial, fun d => ?_⟩
    rw [radiusPow_one, mul_one, P.toFun_eq_gaussNorm_of_isGaussPointOfBall hWeightedBoundProperties hm' hm'h hp _ (hkeepS f hf d)]
    refine gaussNorm_le ⟨fun d' => P.mem_support _, fun d' => ?_⟩
    have := (hd d' d).2
    rwa [radiusPow_one, mul_one] at this

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
