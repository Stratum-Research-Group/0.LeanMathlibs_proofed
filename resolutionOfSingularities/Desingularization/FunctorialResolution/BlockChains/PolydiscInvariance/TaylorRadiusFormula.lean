import Desingularization.SemistableReduction.PolydiscInvariance.TaylorRadiusFormula
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.MonomialRatioBall
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.TaylorRadiusFormula
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.TaylorRadiusFormula.hasTaylorRadiusFormula_iff_exists_monomial_bound (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) : ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) (z : A.Point), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W →
    z ∈ A.F.tube A.space →
    (A.HasTaylorRadiusFormula t W z ↔ ∃ x y, IsCenterOnNormalizedBlowup A.F W z x ∧ IsCenterOnNormalizedBlowup A.F t z y ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal x ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal y ∧ Desingularization.LogRegularModels.Dominates x y ∧
      ∃ m₁ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, ∃ m₂ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, ∃ N : ℕ, 0 < N ∧ ∀ w ∈ A.F.tube {x}, w.v m₁ ≤ w.v m₂ ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (ballSup A.F t W r w ≤ A.idealNorm W w ↔ r ^ N * w.v m₂ ≤ w.v m₁)) := by
  intro A t W z ht hW _
  constructor
  · rintro ⟨x, hxn, hzx, hgx, y, hyn, hxy, m₁, hm₁, m₂, hm₂, N, hN, c, τ, hτ, hT, hP⟩
    refine ⟨x, y, ⟨hxn, hzx⟩, ⟨hyn, hasCenter_of_dominates hzx hxy⟩, hgx, ⟨c⟩, hxy, m₁, hm₁, m₂, hm₂, N, hN,
      fun w hw => ?_⟩
    obtain ⟨hwX, hwx⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.mem_tube_and_hasCenter_of_mem_tube_singleton A hxn hw
    obtain ⟨hP1, hP2⟩ := hP w hw
    exact ⟨hP1, fun r hr0 hr1 =>
      (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.coeff_bound_iff_ballSup_le_idealNorm hC A ht hW hwX ⟨hyn, hasCenter_of_dominates hwx hxy⟩ c τ hτ hT hr0 hr1).symm.trans
        (hP2 r hr0 hr1)⟩
  · rintro ⟨x, y, hx, hy, hgx, ⟨c⟩, hxy, m₁, hm₁, m₂, hm₂, N, hN, hB⟩
    obtain ⟨τ, hτ, hT⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.exists_isLogTranslation hL (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1) c
    refine ⟨x, hx.1, hx.2, hgx, y, hy.1, hxy, m₁, hm₁, m₂, hm₂, N, hN, c, τ, hτ, hT, fun w hw => ?_⟩
    obtain ⟨hwX, hwx⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.mem_tube_and_hasCenter_of_mem_tube_singleton A hx.1 hw
    exact ⟨(hB w hw).1, fun r hr0 hr1 =>
      (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.coeff_bound_iff_ballSup_le_idealNorm hC A ht hW hwX ⟨hy.1, hasCenter_of_dominates hwx hxy⟩ c τ hτ hT hr0 hr1).trans
        ((hB w hw).2 r hr0 hr1)⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.TaylorRadiusFormula.hasTaylorRadiusFormula_of_isLogBlowupPoint (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) : ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (t t' W : Desingularization.LogRegularModels.IdealSheaf k A.K) (z : A.Point) y y', A.F.IsAdmissibleIdeal A.space t →
    A.F.IsAdmissibleIdeal A.space t' → A.F.IsAdmissibleIdeal A.space W → z ∈ A.F.tube A.space → IsCenterOnNormalizedBlowup A.F t z y → IsCenterOnNormalizedBlowup A.F t' z y' → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal y →
    IsLogBlowupPoint A.uniformizerIdeal y y' → A.HasTaylorRadiusFormula t' W z → A.HasTaylorRadiusFormula t W z := by
  intro A t t' W z y y' ht ht' hW _ hy hy' hgy hLogBlowupPoint hR
  obtain ⟨x, hxn, hzx, hgx, y'', hyn'', hxy'', m₁, hm₁, m₂, hm₂, N, hN, c'', τ'', hτ'', hT'', hP⟩ := hR
  have hyeq : y'' = y' :=
    hL.valuation_point.cen_uniq (hL.normalizedBlowupChartDescription.var A.F.var ht'.1).1 hyn'' hy'.1 (hasCenter_of_dominates hzx hxy'') hy'.2
  subst hyeq
  obtain ⟨c⟩ := hgy
  obtain ⟨τ, hτ, hT⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.exists_isLogTranslation hL (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1) c
  refine ⟨x, hxn, hzx, hgx, y, hy.1, dominates_trans hxy'' hLogBlowupPoint.1, m₁, hm₁, m₂, hm₂, N, hN, c, τ, hτ, hT,
    fun w hw => ?_⟩
  obtain ⟨hwX, hwx⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.mem_tube_and_hasCenter_of_mem_tube_singleton A hxn hw
  obtain ⟨hP1, hP2⟩ := hP w hw
  have hwy' : IsCenterOnNormalizedBlowup A.F t' w y'' := ⟨hyn'', hasCenter_of_dominates hwx hxy''⟩
  have hwy : IsCenterOnNormalizedBlowup A.F t w y := ⟨hy.1, hasCenter_of_dominates hwx (dominates_trans hxy'' hLogBlowupPoint.1)⟩
  refine ⟨hP1, fun r hr0 hr1 => ?_⟩
  have hBs := ((hC.lb.good A.pp ht ht' hwX hwy hwy' ⟨c⟩ hLogBlowupPoint).2.2 W hW).2 r hr0 hr1
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.coeff_bound_iff_ballSup_le_idealNorm hC A ht hW hwX hwy c τ hτ hT hr0 hr1, ← hBs,
    ← _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.coeff_bound_iff_ballSup_le_idealNorm hC A ht' hW hwX hwy' c'' τ'' hτ'' hT'' hr0 hr1]
  exact hP2 r hr0 hr1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.TaylorRadiusFormula.hasTaylorRadiusFormula_of_movesVisibly (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hWeightedBoundProperties : WeightedBoundProperties k) (hBU : BoundednessLiftsToBlowup k) (hSA : CoeffSpanProperties k) :
    ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) (z : A.Point) (x y : Subalgebra k A.K) (c : Desingularization.LogRegularModels.LogCoordinates y (A.uniformizerIdeal y))
    (τ : SeriesAlgHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (m₁ m₂ : A.K), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W → z ∈ A.F.tube A.space →
    IsCenterOnNormalizedBlowup A.F W z x → IsCenterOnNormalizedBlowup A.F t z y → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal x → Desingularization.LogRegularModels.Dominates x y → IsDeformation τ → IsLogTranslation c 1 τ → m₁ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x →
    m₂ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x → m₁ / m₂ ∈ x → PreservesCoeffs (rescaleSeries (fun _ => m₁ / m₂) τ) x →
    (∃ M : Set A.K, (∀ m ∈ M, ∃ a ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, ∃ b ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, m = a / b) ∧ MovesVisibly x M (rescaleSeries (fun _ => m₁ / m₂) τ)) →
    A.HasTaylorRadiusFormula t W z := by
  intro A t W z x y c τ m₁ m₂ ht hW _ hx hy hgx hxy hτ hT hm₁ hm₂ hvx hK hVis
  refine ⟨x, hx.1, hx.2, hgx, y, hy.1, hxy, m₁, hm₁, m₂, hm₂, 1, one_pos, c, τ, hτ, hT, fun w hw => ?_⟩
  obtain ⟨hwX, hwx⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.mem_tube_and_hasCenter_of_mem_tube_singleton A hx.1 hw
  have hwy : IsCenterOnNormalizedBlowup A.F t w y := ⟨hy.1, hasCenter_of_dominates hwx hxy⟩
  refine ⟨(_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.toFun_le_and_ballIn_iff_of_monomial_ratio hL hWeightedBoundProperties hBU hSA A t W w x y c τ 0 ht hW hwX ⟨hx.1, hwx⟩ hwy hxy hτ hT le_rfl zero_le_one
    m₁ m₂ hm₁ hm₂ hvx hK hVis).1, fun r hr0 hr1 => ?_⟩
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.coeff_bound_iff_ballSup_le_idealNorm hC A ht hW hwX hwy c τ hτ hT hr0 hr1,
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.ballSup_le_idealNorm_iff hL hC hWeightedBoundProperties hBU hSA A t W w x y c τ r ht hW hwX ⟨hx.1, hwx⟩ hwy hxy hτ hT hr0 hr1, pow_one]
  exact (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.toFun_le_and_ballIn_iff_of_monomial_ratio hL hWeightedBoundProperties hBU hSA A t W w x y c τ r ht hW hwX ⟨hx.1, hwx⟩ hwy hxy hτ hT hr0 hr1
    m₁ m₂ hm₁ hm₂ hvx hK hVis).2

end Desingularization.SemistableReduction.CubeTranslations.TaylorRadiusFormula
