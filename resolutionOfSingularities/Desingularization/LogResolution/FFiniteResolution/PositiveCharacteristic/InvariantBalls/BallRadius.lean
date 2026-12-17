import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LogTaylorTranslation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallInUnitBall
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.BallRadius
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem hasBallRadius_iff_exists_monomials (hL : CommutativeAlgebraHypotheses k) (hC : OrderCalculus k) : ∀ (A : LocalizedFrame k) (t W : IdealSheaf k A.K) (z : A.Point), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W →
    z ∈ A.F.tube A.space →
    (A.HasBallRadius t W z ↔ ∃ x y, IsCenterOnBlowup A.F W z x ∧ IsCenterOnBlowup A.F t z y ∧ IsLogRegular A.boundaryIdeal x ∧ IsLogRegular A.boundaryIdeal y ∧ Dominates x y ∧
      ∃ m₁ ∈ monomials A.boundaryIdeal x, ∃ m₂ ∈ monomials A.boundaryIdeal x, ∃ N : ℕ, 0 < N ∧ ∀ w ∈ A.F.tube {x}, w.v m₁ ≤ w.v m₂ ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (ballSup A.F t W r w ≤ A.idealNorm W w ↔ r ^ N * w.v m₂ ≤ w.v m₁)) := by
  intro A t W z ht hW _
  constructor
  · rintro ⟨x, hxn, hzx, hgx, y, hyn, hxy, m₁, hm₁, m₂, hm₂, N, hN, c, τ, hτ, hT, hP⟩
    refine ⟨x, y, ⟨hxn, hzx⟩, ⟨hyn, hasCenter_of_dominates hzx hxy⟩, hgx, ⟨c⟩, hxy, m₁, hm₁, m₂, hm₂, N, hN,
      fun w hw => ?_⟩
    obtain ⟨hwX, hwx⟩ := mem_tube_and_hasCenter_of_mem_tube_singleton A hxn hw
    obtain ⟨hP1, hP2⟩ := hP w hw
    refine ⟨hP1, fun r hr0 hr1 => ?_⟩
    have key := forall_coeff_le_idealNorm_iff_ballSup_le hC A ht hW hwX ⟨hyn, hasCenter_of_dominates hwx hxy⟩ c τ hτ hT hr0 hr1
    exact key.symm.trans (hP2 r hr0 hr1)
  · rintro ⟨x, y, hx, hy, hgx, ⟨c⟩, hxy, m₁, hm₁, m₂, hm₂, N, hN, hB⟩
    obtain ⟨τ, hτ, hT⟩ := exists_isLogTaylorTranslation hL (isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1) c
    refine ⟨x, hx.1, hx.2, hgx, y, hy.1, hxy, m₁, hm₁, m₂, hm₂, N, hN, c, τ, hτ, hT, fun w hw => ?_⟩
    obtain ⟨hwX, hwx⟩ := mem_tube_and_hasCenter_of_mem_tube_singleton A hx.1 hw
    refine ⟨(hB w hw).1, fun r hr0 hr1 => ?_⟩
    have key := forall_coeff_le_idealNorm_iff_ballSup_le hC A ht hW hwX ⟨hy.1, hasCenter_of_dominates hwx hxy⟩ c τ hτ hT hr0 hr1
    exact key.trans ((hB w hw).2 r hr0 hr1)

theorem hasBallRadius_of_isLogBlowupPoint (hL : CommutativeAlgebraHypotheses k) (hC : OrderCalculus k) : ∀ (A : LocalizedFrame k) (t t' W : IdealSheaf k A.K) (z : A.Point) y y', A.F.IsAdmissibleIdeal A.space t →
    A.F.IsAdmissibleIdeal A.space t' → A.F.IsAdmissibleIdeal A.space W → z ∈ A.F.tube A.space → IsCenterOnBlowup A.F t z y → IsCenterOnBlowup A.F t' z y' → IsLogRegular A.boundaryIdeal y →
    IsLogBlowupPoint A.boundaryIdeal y y' → A.HasBallRadius t' W z → A.HasBallRadius t W z := by
  intro A t t' W z y y' ht ht' hW _ hy hy' hgy hLogBlowupPoint hR
  obtain ⟨x, hxn, hzx, hgx, y'', hyn'', hxy'', m₁, hm₁, m₂, hm₂, N, hN, c'', τ'', hτ'', hT'', hP⟩ := hR
  have hyeq : y'' = y' :=
    hL.valuation_point.cen_uniq (hL.normalizedBlowup.var A.F.var ht'.1).1 hyn'' hy'.1 (hasCenter_of_dominates hzx hxy'') hy'.2
  subst hyeq
  obtain ⟨c⟩ := hgy
  obtain ⟨τ, hτ, hT⟩ := exists_isLogTaylorTranslation hL (isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1) c
  refine ⟨x, hxn, hzx, hgx, y, hy.1, dominates_trans hxy'' hLogBlowupPoint.1, m₁, hm₁, m₂, hm₂, N, hN, c, τ, hτ, hT,
    fun w hw => ?_⟩
  obtain ⟨hwX, hwx⟩ := mem_tube_and_hasCenter_of_mem_tube_singleton A hxn hw
  obtain ⟨hP1, hP2⟩ := hP w hw
  have hwy' : IsCenterOnBlowup A.F t' w y'' := ⟨hyn'', hasCenter_of_dominates hwx hxy''⟩
  have hwy : IsCenterOnBlowup A.F t w y := ⟨hy.1, hasCenter_of_dominates hwx (dominates_trans hxy'' hLogBlowupPoint.1)⟩
  refine ⟨hP1, fun r hr0 hr1 => ?_⟩
  have hBs := ((hC.lb.good A.pp ht ht' hwX hwy hwy' ⟨c⟩ hLogBlowupPoint).2.2 W hW).2 r hr0 hr1
  rw [forall_coeff_le_idealNorm_iff_ballSup_le hC A ht hW hwX hwy c τ hτ hT hr0 hr1, ← hBs,
    ← forall_coeff_le_idealNorm_iff_ballSup_le hC A ht' hW hwX hwy' c'' τ'' hτ'' hT'' hr0 hr1]
  exact hP2 r hr0 hr1

theorem hasBallRadius_of_movesVisibly (hL : CommutativeAlgebraHypotheses k) (hC : OrderCalculus k) (hGaussBoundRules : GaussBoundRules k) (hBU : BoundedPassesToBlowup k) (hSA : PowerSeriesMapProperties k) :
    ∀ (A : LocalizedFrame k) (t W : IdealSheaf k A.K) (z : A.Point) (x y : Subalgebra k A.K) (c : LogCoordinates y (A.boundaryIdeal y))
    (τ : PowerSeriesHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (m₁ m₂ : A.K), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W → z ∈ A.F.tube A.space →
    IsCenterOnBlowup A.F W z x → IsCenterOnBlowup A.F t z y → IsLogRegular A.boundaryIdeal x → Dominates x y → IsConstantCoeffSection τ → IsLogTaylorTranslation c 1 τ → m₁ ∈ monomials A.boundaryIdeal x →
    m₂ ∈ monomials A.boundaryIdeal x → m₁ / m₂ ∈ x → Preserves (rescaleFamily (fun _ => m₁ / m₂) τ) x →
    (∃ M : Set A.K, (∀ m ∈ M, ∃ a ∈ monomials A.boundaryIdeal x, ∃ b ∈ monomials A.boundaryIdeal x, m = a / b) ∧ MovesVisibly x M (rescaleFamily (fun _ => m₁ / m₂) τ)) →
    A.HasBallRadius t W z := by
  intro A t W z x y c τ m₁ m₂ ht hW _ hx hy hgx hxy hτ hT hm₁ hm₂ hvx hK hVis
  refine ⟨x, hx.1, hx.2, hgx, y, hy.1, hxy, m₁, hm₁, m₂, hm₂, 1, one_pos, c, τ, hτ, hT, fun w hw => ?_⟩
  obtain ⟨hwX, hwx⟩ := mem_tube_and_hasCenter_of_mem_tube_singleton A hx.1 hw
  have hwy : IsCenterOnBlowup A.F t w y := ⟨hy.1, hasCenter_of_dominates hwx hxy⟩
  have h0 := apply_le_and_isBallInUnitBall_iff_of_monomials hL hGaussBoundRules hBU hSA A t W w x y c τ 0 ht hW hwX ⟨hx.1, hwx⟩ hwy hxy hτ hT le_rfl
    zero_le_one m₁ m₂ hm₁ hm₂ hvx hK hVis
  refine ⟨h0.1, fun r hr0 hr1 => ?_⟩
  rw [forall_coeff_le_idealNorm_iff_ballSup_le hC A ht hW hwX hwy c τ hτ hT hr0 hr1,
    ballSup_le_idealNorm_iff_isBallInUnitBall hL hC hGaussBoundRules hBU hSA A t W w x y c τ r ht hW hwX ⟨hx.1, hwx⟩ hwy hxy hτ hT hr0 hr1, pow_one]
  exact (apply_le_and_isBallInUnitBall_iff_of_monomials hL hGaussBoundRules hBU hSA A t W w x y c τ r ht hW hwX ⟨hx.1, hwx⟩ hwy hxy hτ hT hr0 hr1
    m₁ m₂ hm₁ hm₂ hvx hK hVis).2

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.BallRadius
