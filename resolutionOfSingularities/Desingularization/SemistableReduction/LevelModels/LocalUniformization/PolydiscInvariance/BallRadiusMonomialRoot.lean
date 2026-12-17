import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LogTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BallInUnitBallMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallRadiusMonomialRoot
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem ballRadiusIsMonomialRoot_iff (hL : AlgebraicLemmas vk) (hC : LogTaylorCalculus vk) : ∀ (A : LocalizedFrame vk) (t W : IdealSheaf vk A.K) (z : A.Point), A.F.IsAdmissibleIdeal A.variety t → A.F.IsAdmissibleIdeal A.variety W →
    z ∈ A.F.tube A.variety →
    (A.BallRadiusIsMonomialRoot t W z ↔ ∃ x y, IsCenterOnModel A.F W z x ∧ IsCenterOnModel A.F t z y ∧ HasLogCoordinates A.boundaryIdeal x ∧ HasLogCoordinates A.boundaryIdeal y ∧ Dominates x y ∧
      ∃ m₁ ∈ monomials A.boundaryIdeal x, ∃ m₂ ∈ monomials A.boundaryIdeal x, ∃ N : ℕ, 0 < N ∧ ∀ w ∈ A.F.tube {x}, w.v m₁ ≤ w.v m₂ ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (supNormOnBall A.F t W r w ≤ A.idealNorm W w ↔ r ^ N * w.v m₂ ≤ w.v m₁)) := by
  intro A t W z ht hW _
  constructor
  · rintro ⟨x, hxn, hzx, hgx, y, hyn, hxy, m₁, hm₁, m₂, hm₂, N, hN, c, τ, hτ, hT, hP⟩
    refine ⟨x, y, ⟨hxn, hzx⟩, ⟨hyn, center_of_dominates hzx hxy⟩, hgx, ⟨c⟩, hxy, m₁, hm₁, m₂, hm₂, N, hN,
      fun w hw => ?_⟩
    obtain ⟨hwX, hwx⟩ := mem_tube_and_hasCenter_of_mem_normalizedBlowup A hxn hw
    obtain ⟨hP1, hP2⟩ := hP w hw
    exact ⟨hP1, fun r hr0 hr1 =>
      (forall_coeff_le_idealNorm_iff_supNormOnBall_le hC A ht hW hwX ⟨hyn, center_of_dominates hwx hxy⟩ c τ hτ hT hr0 hr1).symm.trans
        (hP2 r hr0 hr1)⟩
  · rintro ⟨x, y, hx, hy, hgx, ⟨c⟩, hxy, m₁, hm₁, m₂, hm₂, N, hN, hB⟩
    obtain ⟨τ, hτ, hT⟩ := exists_isLogTranslation hL (isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1) c
    refine ⟨x, hx.1, hx.2, hgx, y, hy.1, hxy, m₁, hm₁, m₂, hm₂, N, hN, c, τ, hτ, hT, fun w hw => ?_⟩
    obtain ⟨hwX, hwx⟩ := mem_tube_and_hasCenter_of_mem_normalizedBlowup A hx.1 hw
    exact ⟨(hB w hw).1, fun r hr0 hr1 =>
      (forall_coeff_le_idealNorm_iff_supNormOnBall_le hC A ht hW hwX ⟨hy.1, center_of_dominates hwx hxy⟩ c τ hτ hT hr0 hr1).trans
        ((hB w hw).2 r hr0 hr1)⟩

theorem ballRadiusIsMonomialRoot_of_isPointOfLogBlowup (hL : AlgebraicLemmas vk) (hC : LogTaylorCalculus vk) : ∀ (A : LocalizedFrame vk) (t t' W : IdealSheaf vk A.K) (z : A.Point) y y', A.F.IsAdmissibleIdeal A.variety t →
    A.F.IsAdmissibleIdeal A.variety t' → A.F.IsAdmissibleIdeal A.variety W → z ∈ A.F.tube A.variety → IsCenterOnModel A.F t z y → IsCenterOnModel A.F t' z y' → HasLogCoordinates A.boundaryIdeal y →
    IsPointOfLogBlowup A.boundaryIdeal y y' → A.BallRadiusIsMonomialRoot t' W z → A.BallRadiusIsMonomialRoot t W z := by
  intro A t t' W z y y' ht ht' hW _ hy hy' hgy hLogBlowupPoint hR
  obtain ⟨x, hxn, hzx, hgx, y'', hyn'', hxy'', m₁, hm₁, m₂, hm₂, N, hN, c'', τ'', hτ'', hT'', hP⟩ := hR
  have hyeq : y'' = y' :=
    hL.valuation_point.cen_uniq (hL.normalizedBlowup_properties.var A.F.var ht'.1).1 hyn'' hy'.1 (center_of_dominates hzx hxy'') hy'.2
  subst hyeq
  obtain ⟨c⟩ := hgy
  obtain ⟨τ, hτ, hT⟩ := exists_isLogTranslation hL (isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1) c
  refine ⟨x, hxn, hzx, hgx, y, hy.1, dominates_trans hxy'' hLogBlowupPoint.1, m₁, hm₁, m₂, hm₂, N, hN, c, τ, hτ, hT,
    fun w hw => ?_⟩
  obtain ⟨hwX, hwx⟩ := mem_tube_and_hasCenter_of_mem_normalizedBlowup A hxn hw
  obtain ⟨hP1, hP2⟩ := hP w hw
  have hwy' : IsCenterOnModel A.F t' w y'' := ⟨hyn'', center_of_dominates hwx hxy''⟩
  have hwy : IsCenterOnModel A.F t w y := ⟨hy.1, center_of_dominates hwx (dominates_trans hxy'' hLogBlowupPoint.1)⟩
  refine ⟨hP1, fun r hr0 hr1 => ?_⟩
  have hBs := ((hC.lb.good A.pp ht ht' hwX hwy hwy' ⟨c⟩ hLogBlowupPoint).2.2 W hW).2 r hr0 hr1
  rw [forall_coeff_le_idealNorm_iff_supNormOnBall_le hC A ht hW hwX hwy c τ hτ hT hr0 hr1, ← hBs,
    ← forall_coeff_le_idealNorm_iff_supNormOnBall_le hC A ht' hW hwX hwy' c'' τ'' hτ'' hT'' hr0 hr1]
  exact hP2 r hr0 hr1

theorem ballRadiusIsMonomialRoot_of_movesVisibly (hL : AlgebraicLemmas vk) (hC : LogTaylorCalculus vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hBU : BoundedOnBlowupAndDivisors vk) (hSA : CoeffSpanProperties vk) :
    ∀ (A : LocalizedFrame vk) (t W : IdealSheaf vk A.K) (z : A.Point) (x y : Subalgebra vk.integer A.K) (c : LogCoordinates y (A.boundaryIdeal y))
    (τ : PowerSeriesHom vk A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (m₁ m₂ : A.K), A.F.IsAdmissibleIdeal A.variety t → A.F.IsAdmissibleIdeal A.variety W → z ∈ A.F.tube A.variety →
    IsCenterOnModel A.F W z x → IsCenterOnModel A.F t z y → HasLogCoordinates A.boundaryIdeal x → Dominates x y → IsDeformationMap τ → IsLogTranslation c 1 τ → m₁ ∈ monomials A.boundaryIdeal x →
    m₂ ∈ monomials A.boundaryIdeal x → m₁ / m₂ ∈ x → MapsCoeffsInto (rescaleBy (fun _ => m₁ / m₂) τ) x →
    (∃ M : Set A.K, (∀ m ∈ M, ∃ a ∈ monomials A.boundaryIdeal x, ∃ b ∈ monomials A.boundaryIdeal x, m = a / b) ∧ MovesVisibly x M (rescaleBy (fun _ => m₁ / m₂) τ)) →
    A.BallRadiusIsMonomialRoot t W z := by
  intro A t W z x y c τ m₁ m₂ ht hW _ hx hy hgx hxy hτ hT hm₁ hm₂ hvx hK hVis
  refine ⟨x, hx.1, hx.2, hgx, y, hy.1, hxy, m₁, hm₁, m₂, hm₂, 1, one_pos, c, τ, hτ, hT, fun w hw => ?_⟩
  obtain ⟨hwX, hwx⟩ := mem_tube_and_hasCenter_of_mem_normalizedBlowup A hx.1 hw
  have hwy : IsCenterOnModel A.F t w y := ⟨hy.1, center_of_dominates hwx hxy⟩
  refine ⟨(isBallInUnitBall_iff_mul_le_of_monomials hL hWeightedBoundProperties hBU hSA A t W w x y c τ 0 ht hW hwX ⟨hx.1, hwx⟩ hwy hxy hτ hT le_rfl zero_le_one
    m₁ m₂ hm₁ hm₂ hvx hK hVis).1, fun r hr0 hr1 => ?_⟩
  rw [forall_coeff_le_idealNorm_iff_supNormOnBall_le hC A ht hW hwX hwy c τ hτ hT hr0 hr1,
    supNormOnBall_le_idealNorm_iff_isBallInUnitBall hL hC hWeightedBoundProperties hBU hSA A t W w x y c τ r ht hW hwX ⟨hx.1, hwx⟩ hwy hxy hτ hT hr0 hr1, pow_one]
  exact (isBallInUnitBall_iff_mul_le_of_monomials hL hWeightedBoundProperties hBU hSA A t W w x y c τ r ht hW hwX ⟨hx.1, hwx⟩ hwy hxy hτ hT hr0 hr1
    m₁ m₂ hm₁ hm₂ hvx hK hVis).2

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallRadiusMonomialRoot
