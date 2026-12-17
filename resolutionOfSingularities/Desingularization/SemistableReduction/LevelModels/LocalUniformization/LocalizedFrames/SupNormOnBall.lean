import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.CriticalRadius
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsGammaRadius
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isOpenSubspace_self {K : Type u} [Field K] [Algebra k K] {X : ModelSpace vk K} (h : IsSeparatedVariety X) : IsOpenSubspace X X := by
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := h
  refine ⟨le_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨B, hB, hRB⟩ := hR'
  refine ⟨B, hch B hB, hRB, ?_⟩
  rw [hX]; exact Set.subset_biUnion_of_mem hB

theorem isStableIdeal_integralClosureIdeal (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) (A : LocalizedFrame vk) {I : IdealSheaf vk A.K} (hI : A.IsStableIdeal I) :
    A.IsStableIdeal (CommutativeAlgebra.integralClosureIdeal I) ∧ BallFamilies.IsStrictlyStable A.c A.variety (CommutativeAlgebra.integralClosureIdeal I) := by
  have hInv : BallFamilies.IsStable A.c A.variety I := ⟨hI.1.1, hI.1.2.1, hI.2⟩
  have hE := (FC.chainProperties.isEquivariant_and_isEquivariant_blowup A.c A.F.var A.F.inv hInv).1
  have hS := (FC.stability.icl_rad A.c A.F.var A.F.inv hE hInv).1
  have hS' := ((FC.stability.sinv A.c A.F.var A.F.inv).1 hS).1
  have hQ := (L.model.qops (L.model.self A.F).1 (isOpenSubspace_self A.F.var) hI.1 hI.1).2.2.2
  exact ⟨⟨hQ, hS'.2.2⟩, hS⟩

section
variable (C : LogTaylorCalculus vk) (A : LocalizedFrame vk) {s J : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s) (hJ : A.F.IsAdmissibleIdeal A.variety J) {w : A.Point}
  (hw : w ∈ A.F.tube A.variety) (hg : HasLogCoordinatesAtCenter A.F s w)
include C hs hJ hw hg

theorem supNormOnBall_one_pos : 0 < supNormOnBall A.F s J 1 w := by
  obtain ⟨hD0, hpos, -, hDle, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  have := hDle 0; rw [hD0] at this; linarith

theorem maxTaylorCoeffNorm_pos (n : ℕ) : 0 < maxTaylorCoeffNorm A.F s J n w := by
  obtain ⟨hD0, hpos, hmono, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  have : maxTaylorCoeffNorm A.F s J 0 w ≤ maxTaylorCoeffNorm A.F s J n w := hmono (Nat.zero_le n)
  rw [hD0] at this; linarith

theorem maxTaylorCoeffNorm_div_nonneg_and_le_one : ∀ n, 0 ≤ maxTaylorCoeffNorm A.F s J n w / supNormOnBall A.F s J 1 w ∧ maxTaylorCoeffNorm A.F s J n w / supNormOnBall A.F s J 1 w ≤ 1 := by
  intro n
  have hB := supNormOnBall_one_pos C A hs hJ hw hg
  have hD := maxTaylorCoeffNorm_pos C A hs hJ hw hg n
  obtain ⟨-, -, -, hDle, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  exact ⟨div_nonneg hD.le hB.le, (div_le_one hB).2 (hDle n)⟩

theorem maxTaylorCoeffNorm_eq_supNormOnBall_one_iff (ν : ℕ) : maxTaylorCoeffNorm A.F s J ν w = supNormOnBall A.F s J 1 w ↔
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → supNormOnBall A.F s J 1 w * r ^ ν ≤ supNormOnBall A.F s J r w := by
  have hB := supNormOnBall_one_pos C A hs hJ hw hg
  have hDp := maxTaylorCoeffNorm_pos C A hs hJ hw hg
  obtain ⟨hD0, hpos, hmono, hDle, hB1, hBs0, hball, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  constructor
  · intro h r h0 h1; rw [← h]; exact (hball r h0 h1).1 ν
  · intro h
    by_contra hne
    have hlt : maxTaylorCoeffNorm A.F s J ν w < supNormOnBall A.F s J 1 w := lt_of_le_of_ne (hDle ν) hne
    have ht : Filter.Tendsto (fun r : ℝ => supNormOnBall A.F s J 1 w * r ^ ν) (nhdsWithin 1 (Set.Iio 1))
        (nhds (supNormOnBall A.F s J 1 w * 1 ^ ν)) :=
      ((continuous_const.mul (continuous_pow ν)).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_pow, mul_one] at ht
    have hev1 := ht.eventually (lt_mem_nhds hlt)
    have hev2 : ∀ᶠ r in nhdsWithin (1:ℝ) (Set.Iio 1), 0 < r :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))
    have hev3 : ∀ᶠ r in nhdsWithin (1:ℝ) (Set.Iio 1), r < 1 := self_mem_nhdsWithin
    obtain ⟨r, hr, hr0, hr1⟩ := (hev1.and (hev2.and hev3)).exists
    obtain ⟨n, hn⟩ := (hball r hr0.le hr1.le).2
    have key := h r hr0.le hr1.le
    rw [← hn] at key
    rcases le_or_gt n ν with hnν | hnν
    · have h1 : maxTaylorCoeffNorm A.F s J n w * r ^ n ≤ maxTaylorCoeffNorm A.F s J n w :=
        mul_le_of_le_one_right (hDp n).le (pow_le_one₀ hr0.le hr1.le)
      have h2 : maxTaylorCoeffNorm A.F s J n w ≤ maxTaylorCoeffNorm A.F s J ν w := hmono hnν
      linarith
    · have h1 : maxTaylorCoeffNorm A.F s J n w * r ^ n ≤ supNormOnBall A.F s J 1 w * r ^ n :=
        mul_le_mul_of_nonneg_right (hDle n) (pow_nonneg hr0.le n)
      have h2 : r ^ n ≤ r ^ (ν + 1) := pow_le_pow_of_le_one hr0.le hr1.le hnν
      have h3 : supNormOnBall A.F s J 1 w * r ^ (ν + 1) < supNormOnBall A.F s J 1 w * r ^ ν := by
        rw [pow_succ, ← mul_assoc]
        exact mul_lt_of_lt_one_right (mul_pos hB (pow_pos hr0 ν)) hr1
      nlinarith [mul_le_mul_of_nonneg_left h2 hB.le]

theorem gaussNorm_eq_supNormOnBall_div (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ValuationSpaceFamilies.GaussNormCharts.gaussNorm (fun n => maxTaylorCoeffNorm A.F s J n w / supNormOnBall A.F s J 1 w) r = supNormOnBall A.F s J r w / supNormOnBall A.F s J 1 w := by
  have hB := supNormOnBall_one_pos C A hs hJ hw hg
  obtain ⟨-, -, -, -, -, -, hball, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  have hcc := maxTaylorCoeffNorm_div_nonneg_and_le_one C A hs hJ hw hg
  unfold ValuationSpaceFamilies.GaussNormCharts.gaussNorm
  apply le_antisymm
  · apply ciSup_le; intro n
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((hball r h0 h1).1 n) hB.le
  · obtain ⟨n, hn⟩ := (hball r h0 h1).2
    refine le_trans (le_of_eq ?_) (le_ciSup (ValuationSpaceFamilies.GaussNormCharts.CriticalRadiusBounds.bddAbove_range_coeff_mul_pow hcc h0 h1) n)
    rw [div_mul_eq_mul_div, hn]
end

section
variable (C : LogTaylorCalculus vk) (A : LocalizedFrame vk) {s : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s) {w : A.Point}
  (hw : w ∈ A.F.tube A.variety) (hg : HasLogCoordinatesAtCenter A.F s w)
include C hs hw hg

theorem gammaRadius_spec {J : IdealSheaf vk A.K} (hJ : A.F.IsAdmissibleIdeal A.variety J) (ν : ℕ) (hν : 1 ≤ ν)
    (hord : maxTaylorCoeffNorm A.F s J ν w = supNormOnBall A.F s J 1 w) :
    0 < gammaRadius A s J ν w ∧ gammaRadius A s J ν w ≤ 1 ∧ supNormOnBall A.F s J (gammaRadius A s J ν w) w = gammaRadius A s J ν w ^ ν * supNormOnBall A.F s J 1 w ∧
    (∃ n < ν, maxTaylorCoeffNorm A.F s J n w * gammaRadius A s J ν w ^ n = supNormOnBall A.F s J 1 w * gammaRadius A s J ν w ^ ν) ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 → (supNormOnBall A.F s J r w ≤ supNormOnBall A.F s J 1 w * r ^ ν ↔ gammaRadius A s J ν w ≤ r) := by
  have hB := supNormOnBall_one_pos C A hs hJ hw hg
  set c : ℕ → ℝ := fun n => maxTaylorCoeffNorm A.F s J n w / supNormOnBall A.F s J 1 w with hcdef
  have h := ValuationSpaceFamilies.GaussNormCharts.criticalRadiusProperties c ν hν (maxTaylorCoeffNorm_div_nonneg_and_le_one C A hs hJ hw hg) (div_pos (maxTaylorCoeffNorm_pos C A hs hJ hw hg 0) hB)
    ⟨ν, le_rfl, by simp only [c, hord]; exact div_self hB.ne'⟩
  change 0 < gammaRadius A s J ν w ∧ gammaRadius A s J ν w ≤ 1 ∧ ValuationSpaceFamilies.GaussNormCharts.gaussNorm c (gammaRadius A s J ν w) = gammaRadius A s J ν w ^ ν ∧
    (∃ n < ν, c n * gammaRadius A s J ν w ^ n = gammaRadius A s J ν w ^ ν) ∧ (gammaRadius A s J ν w < 1 → c ν = 1) ∧
    ∀ r, 0 < r → r ≤ 1 → (ValuationSpaceFamilies.GaussNormCharts.gaussNorm c r ≤ r ^ ν ↔ gammaRadius A s J ν w ≤ r) at h
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := h
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [gaussNorm_eq_supNormOnBall_div C A hs hJ hw hg _ h1.le h2, div_eq_iff hB.ne'] at h3; exact h3
  · obtain ⟨n, hn, he⟩ := h4
    refine ⟨n, hn, ?_⟩
    simp only [c] at he
    rw [div_mul_eq_mul_div, div_eq_iff hB.ne'] at he
    rw [he, mul_comm]
  · intro r hr0 hr1
    rw [← h6 r hr0 hr1, gaussNorm_eq_supNormOnBall_div C A hs hJ hw hg r hr0.le hr1, div_le_iff₀ hB, mul_comm (r ^ ν)]

theorem maxTaylorCoeffNorm_eq_supNormOnBall_congr {J J' : IdealSheaf vk A.K} (hJ : A.F.IsAdmissibleIdeal A.variety J) (hJ' : A.F.IsAdmissibleIdeal A.variety J')
    (hB : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → supNormOnBall A.F s J r w = supNormOnBall A.F s J' r w) (ν : ℕ) :
    maxTaylorCoeffNorm A.F s J ν w = supNormOnBall A.F s J 1 w ↔ maxTaylorCoeffNorm A.F s J' ν w = supNormOnBall A.F s J' 1 w := by
  rw [maxTaylorCoeffNorm_eq_supNormOnBall_one_iff C A hs hJ hw hg, maxTaylorCoeffNorm_eq_supNormOnBall_one_iff C A hs hJ' hw hg]
  refine forall_congr' fun r => forall_congr' fun h0 => forall_congr' fun h1 => ?_
  rw [hB r h0 h1, hB 1 zero_le_one le_rfl]

theorem gammaRadius_eq_of_supNormOnBall_eq {J J' : IdealSheaf vk A.K} (hJ : A.F.IsAdmissibleIdeal A.variety J) (hJ' : A.F.IsAdmissibleIdeal A.variety J')
    (hB : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → supNormOnBall A.F s J r w = supNormOnBall A.F s J' r w) (ν : ℕ) (hν : 1 ≤ ν)
    (hord : maxTaylorCoeffNorm A.F s J ν w = supNormOnBall A.F s J 1 w) :
    gammaRadius A s J ν w = gammaRadius A s J' ν w := by
  have hord' := (maxTaylorCoeffNorm_eq_supNormOnBall_congr C A hs hw hg hJ hJ' hB ν).1 hord
  obtain ⟨a1, a2, -, -, a5⟩ := gammaRadius_spec C A hs hw hg hJ ν hν hord
  obtain ⟨b1, b2, -, -, b5⟩ := gammaRadius_spec C A hs hw hg hJ' ν hν hord'
  apply le_antisymm
  · refine (a5 _ b1 b2).1 ?_
    rw [hB _ b1.le b2, hB 1 zero_le_one le_rfl]; exact (b5 _ b1 b2).2 le_rfl
  · refine (b5 _ a1 a2).1 ?_
    rw [← hB _ a1.le a2, ← hB 1 zero_le_one le_rfl]; exact (a5 _ a1 a2).2 le_rfl

theorem supNormOnBall_integralClosureIdeal (L : AlgebraicLemmas vk) {I : IdealSheaf vk A.K} (hI : A.F.IsAdmissibleIdeal A.variety I) (hI' : A.F.IsAdmissibleIdeal A.variety (CommutativeAlgebra.integralClosureIdeal I))
    (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : supNormOnBall A.F s (CommutativeAlgebra.integralClosureIdeal I) r w = supNormOnBall A.F s I r w := by
  obtain ⟨R, hR, hgood⟩ := hg
  obtain ⟨η, hη, R', -, -, -, -, -, hJ⟩ := C.ballPt _ _ _ s A.pp hs w hw R hR hgood r h0 h1
  rw [← (hJ _ hI').1, ← (hJ _ hI).1]
  obtain ⟨-, -, R0, hR0, hc0⟩ := hη
  exact (L.valuation_point.norm_ops A.F.var hI.1 hI.1 ⟨R0, hR0, hc0⟩).2.2.2.1
end

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsGammaRadius
