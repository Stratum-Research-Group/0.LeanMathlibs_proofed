import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ExpansionRenaming
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

lemma gaussNorm_one {w : SeminormPoint vk K} {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) : gaussNorm w ρ (1 : MvPowerSeries σ K) = 1 := by
  classical
  have hc : ∀ d, gaussNormTerm w ρ 1 d = if d = 0 then 1 else 0 := fun d => by
    unfold gaussNormTerm; rw [coeff_one]; split_ifs with hd
    · subst hd; rw [w.one, radiusPow_zero, mul_one]
    · rw [toFun_zero, zero_mul]
  refine le_antisymm (ciSup_le fun d => ?_) ?_
  · rw [hc]; split_ifs <;> norm_num
  · have := le_ciSup (f := gaussNormTerm w ρ 1) ⟨1, by rintro _ ⟨d, rfl⟩; rw [hc]; split_ifs <;> norm_num⟩ 0
    rw [hc, if_pos rfl] at this; exact this

structure PushBallHypotheses (η : SeminormPoint vk K) (τ : PowerSeriesHom vk K σ) {m e : ℕ} (q : Fin m → K) (v : Fin e → K) (B : PowerSeriesHom vk K (Fin m ⊕ Fin e))
    (A S : Subalgebra vk.integer K) (h : K) (r : ℝ) : Prop where
  top : η.R = ⊤
  mvτ : IsDeformationMap τ
  fixτ : IsInvariantUnderUnitPolydisc η τ
  τq : ∀ a, τ (q a) = C (q a)
  ball : IsTranslationBall vk B (Sum.elim q v) (fun _ => false)
  r0 : 0 < r
  ball_preservesRadii : IsInvariantUnderPolydisc η (Sum.elim (fun _ => 0) fun _ => r) B
  h0 : h ≠ 0
  keep : MapsCoeffsInto (rescaleBy (fun _ => h) B) A
  le1 : ∀ f ∈ A, η.v f ≤ 1
  fracS : IsFractionSubalgebra S
  keepS : MapsCoeffsInto τ S
  repS : ∀ f ∈ S, ∃ a ∈ A, ∃ b ∈ A, η.v b = 1 ∧ f = a / b

namespace PushBallHypotheses
variable {η : SeminormPoint vk K} {τ : PowerSeriesHom vk K σ} {m e : ℕ} {q : Fin m → K} {v : Fin e → K} {B : PowerSeriesHom vk K (Fin m ⊕ Fin e)}
  {A S : Subalgebra vk.integer K} {h : K} {r : ℝ} (P : PushBallHypotheses η τ q v B A S h r)
include P

lemma toFun_pos : 0 < η.v h := toFun_pos_of_support_eq_top P.top P.h0

lemma mem_support (x : K) : x ∈ η.R := by rw [P.top]; trivial

lemma isBoundedOnPolydisc_map_radius_eq (a : K) (ha : a ∈ A) : IsBoundedOnPolydisc η (fun _ => η.v h) (B a) 1 := by
  refine ⟨fun d => P.mem_support _, fun d => ?_⟩
  have := P.keep a ha d
  simp only [rescaleBy, coeff_rescale, prod_pow_eq_pow_degree] at this
  have e := P.le1 _ this
  rw [toFun_mul_of_support_eq_top P.top, toFun_pow_of_support_eq_top P.top] at e
  rw [radiusPow_const, mul_comm]; exact e

lemma map_div (a b : K) (hb : b ≠ 0) : B (a / b) = B a * (B b)⁻¹ := by
  have hc : constantCoeff (B b) ≠ 0 := by rw [P.ball.1 b]; exact hb
  have e1 : B (a / b) * B b = B a := by rw [← map_mul, div_mul_cancel₀ a hb]
  calc B (a / b) = B (a / b) * (B b * (B b)⁻¹) := by rw [MvPowerSeries.mul_inv_cancel _ hc, mul_one]
    _ = B a * (B b)⁻¹ := by rw [← mul_assoc, e1]

lemma isBoundedOnPolydisc_inv_map_of_toFun_eq_one (hWeightedBoundProperties : WeightedBoundProperties vk) {μ : ℝ} (hμ : 0 ≤ μ) (hμh : μ ≤ η.v h) (b : K) (hb : b ∈ A) (hb1 : η.v b = 1) :
    IsBoundedOnPolydisc η (fun _ => μ) ((B b)⁻¹) 1 := by
  have hb0 : b ≠ 0 := by intro e; rw [e, toFun_zero] at hb1; norm_num at hb1
  have h1 : IsBoundedOnPolydisc η (fun _ => μ) (B b) (η.v (constantCoeff (B b))) := by
    rw [P.ball.1 b, hb1]
    exact hWeightedBoundProperties.mono (P.isBoundedOnPolydisc_map_radius_eq b hb) (fun _ => ⟨hμ, hμh⟩) le_rfl
  have := hWeightedBoundProperties.inv (fun _ => hμ) (by rw [P.ball.1 b, P.top, isUnitIn_top_iff]; exact hb0) h1
  rwa [P.ball.1 b, hb1, inv_one] at this

lemma isBoundedOnPolydisc_map_of_le_radius (hWeightedBoundProperties : WeightedBoundProperties vk) {μ : ℝ} (hμ : 0 ≤ μ) (hμh : μ ≤ η.v h) (g : K) (hg : g ∈ S) : IsBoundedOnPolydisc η (fun _ => μ) (B g) 1 := by
  obtain ⟨a, ha, b, hb, hb1, rfl⟩ := P.repS g hg
  have hb0 : b ≠ 0 := by intro e; rw [e, toFun_zero] at hb1; norm_num at hb1
  rw [P.map_div a b hb0, ← one_mul (1 : ℝ)]
  exact hWeightedBoundProperties.mul (fun _ => hμ) (hWeightedBoundProperties.mono (P.isBoundedOnPolydisc_map_radius_eq a ha) (fun _ => ⟨hμ, hμh⟩) le_rfl) (P.isBoundedOnPolydisc_inv_map_of_toFun_eq_one hWeightedBoundProperties hμ hμh b hb hb1)

lemma gaussNorm_map_eq_of_isGaussPointOfBall {μ : ℝ} {η₁ : SeminormPoint vk K} (hp : IsGaussPointOfBall η B A μ η₁) (a : K) (ha : a ∈ A) :
    gaussNorm η (fun _ => μ) (B a) = η₁.v a := by
  obtain ⟨h1, d, hd⟩ := hp.2 a ha
  refine le_antisymm (gaussNorm_le h1) ?_
  rw [← hd]; have := gaussNormTerm_le_gaussNorm (bddAbove_range_gaussNormTerm h1) d
  rwa [gaussNormTerm, radiusPow_const] at this

lemma toFun_eq_gaussNorm_of_isGaussPointOfBall (hWeightedBoundProperties : WeightedBoundProperties vk) {μ : ℝ} (hμ : 0 < μ) (hμh : μ ≤ η.v h) {η₁ : SeminormPoint vk K} (hp : IsGaussPointOfBall η B A μ η₁) (g : K) (hg : g ∈ S) :
    η₁.v g = gaussNorm η (fun _ => μ) (B g) := by
  obtain ⟨a, ha, b, hb, hb1, rfl⟩ := P.repS g hg
  have hb0 : b ≠ 0 := by intro e; rw [e, toFun_zero] at hb1; norm_num at hb1
  have hρ : ∀ _ : Fin m ⊕ Fin e, (0 : ℝ) ≤ μ := fun _ => hμ.le
  have bb := hWeightedBoundProperties.mono (P.isBoundedOnPolydisc_map_radius_eq b hb) (fun _ => ⟨hμ.le, hμh⟩) le_rfl
  have bi := P.isBoundedOnPolydisc_inv_map_of_toFun_eq_one hWeightedBoundProperties hμ.le hμh b hb hb1
  have gb : gaussNorm η (fun _ => μ) (B b) = 1 := by
    refine le_antisymm (gaussNorm_le bb) ?_
    have := gaussNormTerm_le_gaussNorm (bddAbove_range_gaussNormTerm bb) 0
    rwa [gaussNormTerm, radiusPow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, P.ball.1 b, hb1] at this
  have gi : gaussNorm η (fun _ => μ) ((B b)⁻¹) = 1 := by
    have hc : constantCoeff (B b) ≠ 0 := by rw [P.ball.1 b]; exact hb0
    have := gaussNorm_mul hWeightedBoundProperties hρ bb bi
    rw [MvPowerSeries.mul_inv_cancel _ hc, gaussNorm_one hρ, gb, one_mul] at this
    exact this.symm
  rw [toFun_div_of_support_eq_top hp.1 a b hb0, ← P.gaussNorm_map_eq_of_isGaussPointOfBall hp a ha, ← P.gaussNorm_map_eq_of_isGaussPointOfBall hp b hb, gb, div_one, P.map_div a b hb0,
    gaussNorm_mul hWeightedBoundProperties hρ (hWeightedBoundProperties.mono (P.isBoundedOnPolydisc_map_radius_eq a ha) (fun _ => ⟨hμ.le, hμh⟩) le_rfl) bi, gi, mul_one]

end PushBallHypotheses
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
