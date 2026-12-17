import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.PrincipalizedIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfMonomialPoint
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem maxTaylorCoeffNorm_mul_pow_le_iff (hL : CubeTowers.AlgebraicLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (A : LocalizedFrame vk) {t W₁ : IdealSheaf vk A.K} {D : ℕ → IdealSheaf vk A.K} {d : ℕ → ℕ}
    (ht : A.IsStableIdeal t) (hW₁ : A.IsStableIdeal W₁) (hD : ∀ n, A.IsStableIdeal (D n))
    (hDd : ∀ n, ∀ w ∈ A.F.tube A.variety, HasLogCoordinatesAtCenter A.F t w → A.idealNorm (D n) w = A.idealNorm t w ^ d n * maxTaylorCoeffNorm A.F t W₁ n w)
    {w : A.Point} (hw : w ∈ A.F.tube A.variety) (hg : HasLogCoordinatesAtCenter A.F t w) {ν n : ℕ} (hn : n ≤ ν) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    maxTaylorCoeffNorm A.F t W₁ n w * r ^ n ≤ A.idealNorm W₁ w ↔
      r ^ ν.factorial * A.idealNorm (normalizedPow D ν.factorial n) w ≤ A.idealNorm (normalizedProductPow t W₁ d ν.factorial n) w := by
  have h1 := (hC.num A.K A.j A.F t W₁ ht.1 hW₁.1 w hw).2 hg
  have ht' := (hC.num A.K A.j A.F t t ht.1 ht.1 w hw).2 hg
  have hst := (hC.see.st A).2.2
  have hQp : A.F.IsAdmissibleIdeal A.variety (idealPow t (d n)) := ((hst t t ht ht).2.2 (d n)).1
  have hQm : A.F.IsAdmissibleIdeal A.variety (idealMul W₁ (idealPow t (d n))) := (hst W₁ _ hW₁ ((hst t t ht ht).2.2 (d n))).1.1
  unfold normalizedProductPow normalizedPow
  rw [idealNorm_idealPow hL A hQm _ hw, idealNorm_idealMul hL A hW₁.1 hQp hw, idealNorm_idealPow hL A ht.1 _ hw, idealNorm_idealPow hL A (hD n).1 _ hw,
    hDd n w hw hg]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [Nat.div_zero, pow_zero, pow_zero, pow_zero, mul_one, mul_one, h1.1]
    exact ⟨fun _ => pow_le_one₀ hr0 hr1, fun _ => le_rfl⟩
  · have hDn : 0 ≤ maxTaylorCoeffNorm A.F t W₁ n w := by
      have := h1.2.2.1 (Nat.zero_le n); simp only at this; rw [h1.1] at this; exact h1.2.1.le.trans this
    exact mul_pow_le_iff_pow_mul_pow_div_le h1.2.1.le hDn ht'.2.1 hr0 hn0 (Nat.factorial_pos ν) (Nat.dvd_factorial hn0 hn)

theorem hasCenter_and_mem_tube_of_mem_tube_singleton (hL : CubeTowers.AlgebraicLemmas vk) (A : LocalizedFrame vk) {W : IdealSheaf vk A.K} (hW : A.F.IsAdmissibleIdeal A.variety W) {x : Subalgebra vk.integer A.K}
    (hx : x ∈ normalizedBlowup A.variety W) {w : A.Point} (hw : w ∈ A.F.tube {x}) : w.HasCenter x ∧ w ∈ A.F.tube A.variety := by
  have hwx : w.HasCenter x := by
    obtain ⟨-, -, R, hR, hc⟩ := hw; rw [Set.mem_singleton_iff.1 hR] at hc; exact hc
  refine ⟨hwx, ?_⟩
  have hm := (hL.model.var (hL.model.isModel_normalizedBlowup (hL.model.self A.F).1 hW)).2.2.2.2.1
  rw [← hm]; exact ⟨hw.1, hw.2.1, x, hx, hwx⟩

theorem ballRadiusIsMonomialRoot_of_isPrincipalAtCenter (hL : CubeTowers.AlgebraicLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hCB : NormConstantOnBallIff vk) (hRF : RhoCharacterization vk) (A : LocalizedFrame vk)
    {t W₁ W J : IdealSheaf vk A.K} {D : ℕ → IdealSheaf vk A.K} {d : ℕ → ℕ} {ν : ℕ}
    (ht : A.IsStableIdeal t) (hW₁ : A.IsStableIdeal W₁) (hW : A.IsStableIdeal W) (hJ : A.IsStableIdeal J) (hD : ∀ n, A.IsStableIdeal (D n))
    (hν : ∀ w ∈ A.F.tube A.variety, HasLogCoordinatesAtCenter A.F t w → maxTaylorCoeffNorm A.F t W₁ ν w = supNormOnBall A.F t W₁ 1 w)
    (hDd : ∀ n, ∀ w ∈ A.F.tube A.variety, HasLogCoordinatesAtCenter A.F t w → A.idealNorm (D n) w = A.idealNorm t w ^ d n * maxTaylorCoeffNorm A.F t W₁ n w)
    (href : IsLogRefinement A.F W₁ W) {ζ : A.Point} (hζ : ζ ∈ A.F.tube A.variety) (hgt : HasLogCoordinatesAtCenter A.F t ζ) (hg1 : HasLogCoordinatesAtCenter A.F W₁ ζ)
    (hpt : IsPrincipalAtCenter A.F W₁ t ζ) (hpr : IsPrincipalAtCenter A.F W (idealListProd (principalizedIdeals t W₁ J D d ν)) ζ) : A.BallRadiusIsMonomialRoot t W ζ := by
  set L := ν.factorial with hLdef
  obtain ⟨x, hxc, -⟩ := hC.cn.ex (F := A.F) hW.1 hζ
  obtain ⟨y, hyc, hyg⟩ := hgt
  obtain ⟨y₁, hy₁c, hy₁g⟩ := hg1
  have hr := href ζ hζ y₁ x hy₁c hxc
  have hLogBlowupPoint := hr.2 hy₁g
  have hxg := (hC.lb.good A.pp hW₁.1 hW.1 hζ hy₁c hxc hy₁g hLogBlowupPoint).1
  obtain ⟨R, hRc, hRp⟩ := hpt
  have hRy : R = y₁ := (hC.cn.ex (F := A.F) hW₁.1 hζ).unique hRc hy₁c
  rw [hRy] at hRp
  have hdy : Dominates y₁ y := (hC.cn.dom (F := A.F) ht.1 hW₁.1 hζ hyc hy₁c).2 hRp
  have hdxy := dominates_trans hr.1 hdy
  obtain ⟨R', hR'c, hR'p⟩ := hpr
  have hR'x : R' = x := (hC.cn.ex (F := A.F) hW.1 hζ).unique hR'c hxc
  rw [hR'x] at hR'p
  have hprin := isPrincipalAt_of_isPrincipalAt_idealListProd hC A hW.1 hxc.1 _ (isStableIdeal_of_mem_principalizedIdeals hC A d ht hW₁ hJ hD ν) hR'p
  have hζx : ζ ∈ A.F.tube {x} := ⟨hζ.1, hζ.2.1, x, rfl, hxc.2⟩
  have hpos : ∀ I, A.F.IsAdmissibleIdeal A.variety I → ∀ w ∈ A.F.tube A.variety, HasLogCoordinatesAtCenter A.F t w → 0 < A.idealNorm I w :=
    fun I hI w hw hg => ((hC.num A.K A.j A.F t I ht.1 hI w hw).2 hg).2.1
  have hgζ : HasLogCoordinatesAtCenter A.F t ζ := ⟨y, hyc, hyg⟩
  obtain ⟨ns, hns, hmin⟩ := Finset.exists_min_image (Finset.range (ν + 1))
    (fun n => A.idealNorm (normalizedProductPow t W₁ d L n) ζ / A.idealNorm (normalizedPow D L n) ζ) ⟨0, by simp⟩
  have hnsν : ns ≤ ν := by simp only [Finset.mem_range] at hns; omega
  have hQa := fun n => (isStableIdeal_normalizedProductPow hC A d ht hW₁ L n).1
  have hQb := fun n => (isStableIdeal_normalizedPow hC A hD L n).1
  have hstm := (hC.see.st A).2.2
  have hunif : ∀ n ≤ ν, ∀ w ∈ A.F.tube {x},
      A.idealNorm (normalizedProductPow t W₁ d L ns) w * A.idealNorm (normalizedPow D L n) w ≤ A.idealNorm (normalizedProductPow t W₁ d L n) w * A.idealNorm (normalizedPow D L ns) w := by
    intro n hn w hw
    have hQ1 := (hstm _ _ (isStableIdeal_normalizedProductPow hC A d ht hW₁ L n) (isStableIdeal_normalizedPow hC A hD L ns)).1.1
    have hQ2 := (hstm _ _ (isStableIdeal_normalizedProductPow hC A d ht hW₁ L ns) (isStableIdeal_normalizedPow hC A hD L n)).1.1
    have hlev := fun (w' : A.Point) (hw' : w' ∈ A.F.tube {x}) => hC.cn.level (F := A.F) (s := W)
      (a := idealMul (normalizedProductPow t W₁ d L n) (normalizedPow D L ns)) (b := idealMul (normalizedProductPow t W₁ d L ns) (normalizedPow D L n)) hW.1 hQ1 hQ2 hxc.1
      (hprin _ (crossSumIdeal_mem_principalizedIdeals hC A d ν hnsν hn)) hw'
    have hζle : A.idealNorm (idealMul (normalizedProductPow t W₁ d L ns) (normalizedPow D L n)) ζ ≤ A.idealNorm (idealMul (normalizedProductPow t W₁ d L n) (normalizedPow D L ns)) ζ := by
      rw [idealNorm_idealMul hL A (hQa ns) (hQb n) hζ, idealNorm_idealMul hL A (hQa n) (hQb ns) hζ]
      have := hmin n (by simp only [Finset.mem_range]; omega)
      rwa [div_le_div_iff₀ (hpos _ (hQb ns) ζ hζ hgζ) (hpos _ (hQb n) ζ hζ hgζ)] at this
    have := (hlev w hw).1 ((hlev ζ hζx).2 hζle)
    have hwX := (hasCenter_and_mem_tube_of_mem_tube_singleton hL A hW.1 hxc.1 hw).2
    exact (idealNorm_idealMul hL A (hQa ns) (hQb n) hwX).symm.trans_le (this.trans_eq (idealNorm_idealMul hL A (hQa n) (hQb ns) hwX))
  obtain ⟨m₁, hm₁, -, hm₁n⟩ := hC.cn.pr_mono (F := A.F) hW.1 (hQa ns) hxc.1 (hprin _ (normalizedProductPow_mem_principalizedIdeals hC A d ν hnsν))
  obtain ⟨m₂, hm₂, -, hm₂n⟩ := hC.cn.pr_mono (F := A.F) hW.1 (hQb ns) hxc.1 (hprin _ (normalizedPow_mem_principalizedIdeals hC A d ν hnsν))
  have hyPt : IsPoint y := isPoint_of_mem_of_isSeparatedVariety (hL.normalizedBlowup_properties.var A.F.var ht.1.1).1 hyc.1
  have c : LogCoordinates y (A.boundaryIdeal y) := Classical.choice hyg
  obtain ⟨τ, hτ0, hτT, -⟩ := (hL.taylorPt A.K A.boundaryIdeal y hyPt c).1 1
  refine (hRF.iff A t W ζ ht.1 hW.1 hζ).2 ⟨x, y, hxc, hyc, hxg, hyg, hdxy, m₁, hm₁, m₂, hm₂, L,
    Nat.factorial_pos ν, fun w hw => ?_⟩
  obtain ⟨hwx, hwX⟩ := hasCenter_and_mem_tube_of_mem_tube_singleton hL A hW.1 hxc.1 hw
  have hwy₁ := hasCenter_of_dominates hwx hr.1
  have hwy := hasCenter_of_dominates hwy₁ hdy
  have hgw : HasLogCoordinatesAtCenter A.F t w := ⟨y, ⟨hyc.1, hwy⟩, hyg⟩
  rw [← hm₁n w hw, ← hm₂n w hw]
  refine ⟨?_, fun r hr0 hr1 => ?_⟩
  · have ha0 : A.idealNorm (normalizedProductPow t W₁ d L 0) w = 1 := by
      unfold normalizedProductPow; rw [Nat.div_zero, idealNorm_idealPow hL A (hstm W₁ _ hW₁ ((hstm t t ht ht).2.2 (d 0))).1.1 0 hwX, pow_zero]
    have hb0 : A.idealNorm (normalizedPow D L 0) w = 1 := by
      unfold normalizedPow; rw [Nat.div_zero, idealNorm_idealPow hL A (hD 0).1 0 hwX, pow_zero]
    have := hunif 0 (Nat.zero_le _) w hw
    rwa [ha0, hb0, mul_one, one_mul] at this
  · have cb1 := hCB A t W₁ w y₁ y c τ r ht.1 hW₁.1 hwX ⟨hy₁c.1, hwy₁⟩ ⟨hyc.1, hwy⟩ hdy hτ0 hτT hr0 hr1
    have cb2 := hCB A t W w x y c τ r ht.1 hW.1 hwX ⟨hxc.1, hwx⟩ ⟨hyc.1, hwy⟩ hdxy hτ0 hτT hr0 hr1
    rw [cb2.1, cb1.2 W x hW.1 ⟨hxc.1, hwx⟩ hLogBlowupPoint, ← cb1.1,
      supNormOnBall_le_iff hC A ht.1 hW₁.1 hwX hgw (hν w hwX hgw) hr0 hr1]
    have e : (∀ n ≤ ν, maxTaylorCoeffNorm A.F t W₁ n w * r ^ n ≤ A.idealNorm W₁ w) ↔
        ∀ n ≤ ν, r ^ L * A.idealNorm (normalizedPow D L n) w ≤ A.idealNorm (normalizedProductPow t W₁ d L n) w :=
      forall₂_congr fun n hn => maxTaylorCoeffNorm_mul_pow_le_iff hL hC A ht hW₁ hD hDd hwX hgw hn hr0 hr1
    rw [e]
    constructor
    · intro h; exact h ns hnsν
    · intro h n hn
      have hb := hpos _ (hQb ns) w hwX hgw
      have hbn := (hpos _ (hQb n) w hwX hgw).le
      refine le_of_mul_le_mul_right ?_ hb
      calc r ^ L * A.idealNorm (normalizedPow D L n) w * A.idealNorm (normalizedPow D L ns) w
          = (r ^ L * A.idealNorm (normalizedPow D L ns) w) * A.idealNorm (normalizedPow D L n) w := by ring
        _ ≤ A.idealNorm (normalizedProductPow t W₁ d L ns) w * A.idealNorm (normalizedPow D L n) w := mul_le_mul_of_nonneg_right h hbn
        _ ≤ A.idealNorm (normalizedProductPow t W₁ d L n) w * A.idealNorm (normalizedPow D L ns) w := hunif n hn w hw

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfMonomialPoint
