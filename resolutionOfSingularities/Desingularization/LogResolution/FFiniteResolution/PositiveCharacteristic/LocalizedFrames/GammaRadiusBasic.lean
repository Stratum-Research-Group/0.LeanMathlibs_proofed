import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.RadiusOfCoeffBound
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsGammaRadius
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} (h : IsNormalSeparatedVariety X) : IsOpenIn X X := by
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := h
  refine ⟨le_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨B, hB, hRB⟩ := hR'
  refine ⟨B, hch B hB, hRB, ?_⟩
  rw [hX]
  exact Set.subset_biUnion_of_mem hB

theorem isStable_integralClosureIdeal (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (A : LocalizedFrame k) {I : IdealSheaf k A.K} (hI : A.IsStable I) :
    A.IsStable (BirationalSubalgebras.integralClosureIdeal I) ∧ BallFamilies.IsStrictlyStable A.c A.space (BirationalSubalgebras.integralClosureIdeal I) := by
  have hInv : BallFamilies.IsStable A.c A.space I := ⟨hI.1.1, hI.1.2.1, hI.2⟩
  have hE := (FC.chainProperties.isEquivariant_and_blowup_of_isStable A.c A.F.var A.F.inv hInv).1
  have hS := (FC.stability.icl_rad A.c A.F.var A.F.inv hE hInv).1
  have hS' := ((FC.stability.sinv A.c A.F.var A.F.inv).1 hS).1
  have hQ := (L.model.qops (L.model.self A.F).1 (isOpenIn_self A.F.var) hI.1 hI.1).2.2.2.1
  exact ⟨⟨hQ, hS'.2.2⟩, hS⟩

section
variable (C : OrderCalculus k) (A : LocalizedFrame k) {s J : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) (hJ : A.F.IsAdmissibleIdeal A.space J) {w : A.Point}
  (hw : w ∈ A.F.tube A.space) (hg : IsLogRegularAtCenter A.F s w)
include C hs hJ hw hg

theorem ballSup_one_pos : 0 < ballSup A.F s J 1 w := by
  obtain ⟨hD0, hpos, -, hDle, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  have := hDle 0
  rw [hD0] at this
  linarith

theorem maxDerivNorm_pos (n : ℕ) : 0 < maxDerivNorm A.F s J n w := by
  obtain ⟨hD0, hpos, hmono, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  have : maxDerivNorm A.F s J 0 w ≤ maxDerivNorm A.F s J n w := hmono (Nat.zero_le n)
  rw [hD0] at this
  linarith

theorem maxDerivNorm_div_ballSup_mem_Icc : ∀ n, 0 ≤ maxDerivNorm A.F s J n w / ballSup A.F s J 1 w ∧ maxDerivNorm A.F s J n w / ballSup A.F s J 1 w ≤ 1 := by
  intro n
  have hB := ballSup_one_pos C A hs hJ hw hg
  have hD := maxDerivNorm_pos C A hs hJ hw hg n
  obtain ⟨-, -, -, hDle, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  exact ⟨div_nonneg hD.le hB.le, (div_le_one hB).2 (hDle n)⟩

theorem maxDerivNorm_eq_ballSup_one_iff (ν : ℕ) : maxDerivNorm A.F s J ν w = ballSup A.F s J 1 w ↔
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s J 1 w * r ^ ν ≤ ballSup A.F s J r w := by
  have hB := ballSup_one_pos C A hs hJ hw hg
  have hDp := maxDerivNorm_pos C A hs hJ hw hg
  obtain ⟨hD0, hpos, hmono, hDle, hB1, hBs0, hball, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  constructor
  · intro h r h0 h1
    rw [← h]
    exact (hball r h0 h1).1 ν
  · intro h
    by_contra hne
    have hlt : maxDerivNorm A.F s J ν w < ballSup A.F s J 1 w := lt_of_le_of_ne (hDle ν) hne
    have ht : Filter.Tendsto (fun r : ℝ => ballSup A.F s J 1 w * r ^ ν) (nhdsWithin 1 (Set.Iio 1))
        (nhds (ballSup A.F s J 1 w * 1 ^ ν)) :=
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
    · have h1 : maxDerivNorm A.F s J n w * r ^ n ≤ maxDerivNorm A.F s J n w :=
        mul_le_of_le_one_right (hDp n).le (pow_le_one₀ hr0.le hr1.le)
      have h2 : maxDerivNorm A.F s J n w ≤ maxDerivNorm A.F s J ν w := hmono hnν
      linarith
    · have h1 : maxDerivNorm A.F s J n w * r ^ n ≤ ballSup A.F s J 1 w * r ^ n :=
        mul_le_mul_of_nonneg_right (hDle n) (pow_nonneg hr0.le n)
      have h2 : r ^ n ≤ r ^ (ν + 1) := pow_le_pow_of_le_one hr0.le hr1.le hnν
      have h3 : ballSup A.F s J 1 w * r ^ (ν + 1) < ballSup A.F s J 1 w * r ^ ν := by
        rw [pow_succ, ← mul_assoc]
        exact mul_lt_of_lt_one_right (mul_pos hB (pow_pos hr0 ν)) hr1
      nlinarith [mul_le_mul_of_nonneg_left h2 hB.le]

theorem gaussNorm_div_ballSup_eq (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    CubeVariables.GaussNormRadii.gaussNorm (fun n => maxDerivNorm A.F s J n w / ballSup A.F s J 1 w) r = ballSup A.F s J r w / ballSup A.F s J 1 w := by
  have hB := ballSup_one_pos C A hs hJ hw hg
  obtain ⟨-, -, -, -, -, -, hball, -⟩ := (C.num _ _ _ _ _ hs hJ w hw).2 hg
  have hcc := maxDerivNorm_div_ballSup_mem_Icc C A hs hJ hw hg
  unfold CubeVariables.GaussNormRadii.gaussNorm
  apply le_antisymm
  · apply ciSup_le
    intro n
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((hball r h0 h1).1 n) hB.le
  · obtain ⟨n, hn⟩ := (hball r h0 h1).2
    refine le_trans (le_of_eq ?_) (le_ciSup (CubeVariables.GaussNormRadii.RadiusEstimates.bddAbove_range_mul_pow hcc h0 h1) n)
    rw [div_mul_eq_mul_div, hn]
end

section
variable (C : OrderCalculus k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {w : A.Point}
  (hw : w ∈ A.F.tube A.space) (hg : IsLogRegularAtCenter A.F s w)
include C hs hw hg

theorem gammaRadius_spec {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) (ν : ℕ) (hν : 1 ≤ ν)
    (hord : maxDerivNorm A.F s J ν w = ballSup A.F s J 1 w) :
    0 < gammaRadius A s J ν w ∧ gammaRadius A s J ν w ≤ 1 ∧ ballSup A.F s J (gammaRadius A s J ν w) w = gammaRadius A s J ν w ^ ν * ballSup A.F s J 1 w ∧
    (∃ n < ν, maxDerivNorm A.F s J n w * gammaRadius A s J ν w ^ n = ballSup A.F s J 1 w * gammaRadius A s J ν w ^ ν) ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 → (ballSup A.F s J r w ≤ ballSup A.F s J 1 w * r ^ ν ↔ gammaRadius A s J ν w ≤ r) := by
  have hB := ballSup_one_pos C A hs hJ hw hg
  set c : ℕ → ℝ := fun n => maxDerivNorm A.F s J n w / ballSup A.F s J 1 w with hcdef
  have h := CubeVariables.GaussNormRadii.thresholdRadiusProperties c ν hν (maxDerivNorm_div_ballSup_mem_Icc C A hs hJ hw hg) (div_pos (maxDerivNorm_pos C A hs hJ hw hg 0) hB)
    ⟨ν, le_rfl, by simp only [c, hord]; exact div_self hB.ne'⟩
  change 0 < gammaRadius A s J ν w ∧ gammaRadius A s J ν w ≤ 1 ∧ CubeVariables.GaussNormRadii.gaussNorm c (gammaRadius A s J ν w) = gammaRadius A s J ν w ^ ν ∧
    (∃ n < ν, c n * gammaRadius A s J ν w ^ n = gammaRadius A s J ν w ^ ν) ∧ (gammaRadius A s J ν w < 1 → c ν = 1) ∧
    ∀ r, 0 < r → r ≤ 1 → (CubeVariables.GaussNormRadii.gaussNorm c r ≤ r ^ ν ↔ gammaRadius A s J ν w ≤ r) at h
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := h
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [gaussNorm_div_ballSup_eq C A hs hJ hw hg _ h1.le h2, div_eq_iff hB.ne'] at h3
    exact h3
  · obtain ⟨n, hn, he⟩ := h4
    refine ⟨n, hn, ?_⟩
    simp only [c] at he
    rw [div_mul_eq_mul_div, div_eq_iff hB.ne'] at he
    rw [he, mul_comm]
  · intro r hr0 hr1
    rw [← h6 r hr0 hr1, gaussNorm_div_ballSup_eq C A hs hJ hw hg r hr0.le hr1, div_le_iff₀ hB, mul_comm (r ^ ν)]

theorem maxDerivNorm_eq_ballSup_congr {J J' : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) (hJ' : A.F.IsAdmissibleIdeal A.space J')
    (hB : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s J r w = ballSup A.F s J' r w) (ν : ℕ) :
    maxDerivNorm A.F s J ν w = ballSup A.F s J 1 w ↔ maxDerivNorm A.F s J' ν w = ballSup A.F s J' 1 w := by
  rw [maxDerivNorm_eq_ballSup_one_iff C A hs hJ hw hg, maxDerivNorm_eq_ballSup_one_iff C A hs hJ' hw hg]
  refine forall_congr' fun r => forall_congr' fun h0 => forall_congr' fun h1 => ?_
  rw [hB r h0 h1, hB 1 zero_le_one le_rfl]

theorem gammaRadius_eq_of_ballSup_eq_of_maxDerivNorm_eq {J J' : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) (hJ' : A.F.IsAdmissibleIdeal A.space J')
    (hB : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s J r w = ballSup A.F s J' r w) (ν : ℕ) (hν : 1 ≤ ν)
    (hord : maxDerivNorm A.F s J ν w = ballSup A.F s J 1 w) :
    gammaRadius A s J ν w = gammaRadius A s J' ν w := by
  have hord' := (maxDerivNorm_eq_ballSup_congr C A hs hw hg hJ hJ' hB ν).1 hord
  obtain ⟨a1, a2, -, -, a5⟩ := gammaRadius_spec C A hs hw hg hJ ν hν hord
  obtain ⟨b1, b2, -, -, b5⟩ := gammaRadius_spec C A hs hw hg hJ' ν hν hord'
  apply le_antisymm
  · refine (a5 _ b1 b2).1 ?_
    rw [hB _ b1.le b2, hB 1 zero_le_one le_rfl]
    exact (b5 _ b1 b2).2 le_rfl
  · refine (b5 _ a1 a2).1 ?_
    rw [← hB _ a1.le a2, ← hB 1 zero_le_one le_rfl]
    exact (a5 _ a1 a2).2 le_rfl

theorem ballSup_integralClosureIdeal (L : CommutativeAlgebraHypotheses k) {I : IdealSheaf k A.K} (hI : A.F.IsAdmissibleIdeal A.space I) (hI' : A.F.IsAdmissibleIdeal A.space (BirationalSubalgebras.integralClosureIdeal I))
    (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : ballSup A.F s (BirationalSubalgebras.integralClosureIdeal I) r w = ballSup A.F s I r w := by
  obtain ⟨R, hR, hgood⟩ := hg
  obtain ⟨η, hη, R', -, -, -, -, -, hJ⟩ := C.ballPt _ _ _ s A.pp hs w hw R hR hgood r h0 h1
  rw [← (hJ _ hI').1, ← (hJ _ hI).1]
  obtain ⟨-, -, R0, hR0, hc0⟩ := hη
  exact (L.valuation_point.norm_ops A.F.var hI.1 hI.1 ⟨R0, hR0, hc0⟩).2.2.2.1
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsGammaRadius
