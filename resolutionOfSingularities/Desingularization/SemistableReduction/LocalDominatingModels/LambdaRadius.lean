import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.BallSupLogRefinement
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes.ExistsLambdaRadius
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem existsLambdaRadius_of_existsStableIdealNormEq (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (C : NormCalculus k) (FC : FamilyResults k) (DE : Desingularization.SemistableReduction.BallFamilies.ExistsStableIdealNormEq k) :
    ExistsLambdaRadius k := by
  intro A s W g₁ g₂ hs hW h1 h2 hg
  obtain ⟨hW', hSI⟩ := isStable_and_isStrictlyStable_integralClosureIdeal L FC hW
  obtain ⟨ν, hν⟩ := C.bound A.K A.j A.F s (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal W) hs.1 hW'.1
  choose D d hD using fun n => DE A s (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal W) n hs hW' hSI
  have S : StableIdealData A s (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal W) g₁ g₂ ν D d := ⟨hs, hW', h1, h2, fun n => (hD n).1, fun n => (hD n).2, hν⟩
  have hH := isStable_mulIdeal C hW (isStable_mulIdeal C (isStable_powIdeal C hs (cumulativeDegree d ν)) (isStable_powIdeal C h2 ν))
  refine ⟨termSumFactorialPow s g₁ g₂ ν D d, balancedSumIdeal s g₁ g₂ ν D d, termSumIdeal s g₁ g₂ ν D d, ν.factorial, cumulativeDegree d ν, ν,
    cumulativeDegree d ν * ν.factorial, ν * ν.factorial, isStable_termSumFactorialPow C S, isStable_balancedSumIdeal C S, isStable_termSumIdeal C S, Nat.factorial_pos ν,
    fun w hw hG => ?_, fun s' hs' hLR hPr => ?_⟩
  · obtain ⟨-, -, h12⟩ := hg w hw hG
    have h2p := idealNorm_pos C hs h2 hw hG
    have ht0 : 0 ≤ A.idealNorm g₁ w / A.idealNorm g₂ w := div_nonneg (idealNorm_nonneg L h1 hw) h2p.le
    have ht1 : A.idealNorm g₁ w / A.idealNorm g₂ w ≤ 1 := (div_le_one h2p).2 h12
    have hBW : ∀ r, 0 ≤ r → r ≤ 1 → ballSup A.F s W r w = ballSup A.F s (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal W) r w :=
      fun r h0 h1 => (ballSup_integralClosureIdeal L C FC hs hW hw hG h0 h1).symm
    refine ⟨?_, ?_, fun Λ hΛ hab r hr0 hr1 => ?_⟩
    · rw [idealNorm_termSumIdeal L C S hw hG h2p h12, hBW _ ht0 ht1]; ring
    · rw [idealNorm_termSumFactorialPow L C S hw, idealNorm_termSumIdeal L C S hw hG h2p h12, hBW _ ht0 ht1, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring
    · rw [hBW r hr0 hr1, hBW _ ht0 ht1]; exact ballSup_le_ballSup_div_iff L C S hw hG h12 hΛ hab hr0 hr1
  · set V₀ : Desingularization.LogRegularModels.Model k A.K := {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s | IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R} with hV₀
    have hop := C.cn.opens (F := A.F) hs.1 hs.1 hs.1 V₀ (List.mem_cons_self ..)
    have hop' := C.cn.opens (F := A.F) hs'.1 hs'.1 hs'.1 {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s' | IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R}
      (List.mem_cons_self ..)
    have hpre := C.cn.pre (F := A.F) hs.1 hs'.1 hop.1 hop.2.1
    have hVeq : {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s' | ∃ y ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s, Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal y ∧ Desingularization.LogRegularModels.Dominates R y} =
        {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.F.X s' | ∃ y ∈ V₀, Desingularization.LogRegularModels.Dominates R y} := by
      ext R; constructor
      · rintro ⟨hR, y, hy, hgy, hd⟩; exact ⟨hR, y, ⟨hy, hgy⟩, hd⟩
      · rintro ⟨hR, y, ⟨hy, hgy⟩, hd⟩; exact ⟨hR, y, hy, hgy, hd⟩
    have hmodel : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space s') := ⟨s', hs'.1, rfl⟩
    have htube : A.F.tube (Desingularization.LogRegularModels.normalizedBlowup A.space s') = A.F.tube A.space := (L.model.var hmodel).2.2.2.2.1
    refine ⟨⟨hs', hH, isStable_termSumFactorialPow C S, isStable_balancedSumIdeal C S, isStable_termSumIdeal C S⟩, Nat.factorial_pos ν, by rw [hVeq]; exact hpre.1,
      by rw [hVeq]; exact hpre.2, ⟨hop'.2.2.1, ⊤, hop.2.2.1, hop.2.2.2, le_rfl, subset_rfl⟩, ?_, ?_⟩
    · rintro R ⟨hR, y, hy, hgy, hd⟩
      obtain ⟨⟨w, hw, -, hwc⟩, -⟩ := L.model.surj hmodel hR
      exact (ballSup_eq_of_isLogRefinement C hs hs' hLR hw hR hwc hy hgy hd).2.1
    · rintro w ⟨hwR, hwπ, R, ⟨hR, y, hy, hgy, hd⟩, hwc⟩ Λ hΛ hab
      have hw : w ∈ A.F.tube A.space := htube ▸ ⟨hwR, hwπ, R, hR, hwc⟩
      obtain ⟨hG, -, hT⟩ := ballSup_eq_of_isLogRefinement C hs hs' hLR hw hR hwc hy hgy hd
      obtain ⟨hse1, hse2, h12⟩ := hg w hw hG
      obtain ⟨-, hΛ1, -, hBΛ, η, -, hJ, hcη, haη, hbη⟩ := lambda_mem_Ioc_and_exists_point L C S hw hG hse1 hse2 h12 hΛ hab
      have h2p := idealNorm_pos C hs h2 hw hG
      refine ⟨hΛ1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hT _ (isStable_termSumFactorialPow C S).1 Λ hΛ hΛ1, ← hJ _ (isStable_termSumFactorialPow C S).1, haη]
      · rw [hT _ (isStable_balancedSumIdeal C S).1 Λ hΛ hΛ1, ← hJ _ (isStable_balancedSumIdeal C S).1]; exact hbη
      · rw [hT _ (isStable_termSumIdeal C S).1 Λ hΛ hΛ1, ← hJ _ (isStable_termSumIdeal C S).1, hcη]
      · rw [hT _ hH.1 Λ hΛ hΛ1, pow_zero, mul_one, ballSup_mulIdeal_powIdeal L C FC hs hW h2 hw hG hse2 _ _ hΛ hΛ1, hBΛ,
          idealNorm_termSumIdeal L C S hw hG h2p h12]; ring
      · intro r hr hr1
        have hr0 : 0 ≤ r := hΛ.trans hr.le
        rw [hT _ hH.1 Λ hΛ hΛ1, hT _ hH.1 r hr0 hr1, ballSup_mulIdeal_powIdeal L C FC hs hW h2 hw hG hse2 _ _ hΛ hΛ1,
          ballSup_mulIdeal_powIdeal L C FC hs hW h2 hw hG hse2 _ _ hr0 hr1]
        have hPpos : 0 < A.idealNorm s w ^ cumulativeDegree d ν * A.idealNorm g₂ w ^ ν := by
          have := idealNorm_pos C hs hs hw hG; positivity
        refine mul_lt_mul_of_pos_right ?_ hPpos
        rw [hBΛ]
        exact lt_of_not_ge fun h => absurd ((ballSup_le_ballSup_div_iff L C S hw hG h12 hΛ hab hr0 hr1).1 h) (not_le.2 hr)
      · intro hΛeq
        have see : ∀ J, A.IsStable J → A.idealNorm J η ≤ A.idealNorm J w → A.ModelBoundsTaylorNorm s J w := fun J hJs hle =>
          (C.num A.K A.j A.F s J hs.1 hJs.1 w hw).1.2 ⟨hG, calc
            ballSup A.F s J 1 w = ballSup A.F s J Λ w := by rw [hΛeq]
            _ = A.idealNorm J η := (hJ J hJs.1).symm
            _ ≤ A.idealNorm J w := hle⟩
        have sa := see _ (isStable_termSumFactorialPow C S) haη.le
        have sb := see _ (isStable_balancedSumIdeal C S) hbη
        have sc := see _ (isStable_termSumIdeal C S) hcη.le
        have ops : ∀ a b : Desingularization.LogRegularModels.IdealSheaf k A.K, A.IsStable a → A.IsStable b → (A.ModelBoundsTaylorNorm s (mulIdeal a b) w ↔ A.ModelBoundsTaylorNorm s a w ∧ A.ModelBoundsTaylorNorm s b w) :=
          fun a b ha hb => (C.see.ops A s a b hs.1 ha.1 hb.1 w hw).1
        have sbc := (ops _ _ (isStable_balancedSumIdeal C S) (isStable_termSumIdeal C S)).2 ⟨sb, sc⟩
        have sabc := (ops _ _ (isStable_termSumFactorialPow C S) (isStable_mulIdeal C (isStable_balancedSumIdeal C S) (isStable_termSumIdeal C S))).2 ⟨sa, sbc⟩
        have hsee := (ops _ _ (isStable_mulIdeal C (isStable_termSumFactorialPow C S) (isStable_mulIdeal C (isStable_balancedSumIdeal C S) (isStable_termSumIdeal C S))) h2).2 ⟨sabc, hse2⟩
        obtain ⟨R', hCR', hpr⟩ := hPr w hw hsee
        have pm : ∀ a b : Desingularization.LogRegularModels.IdealSheaf k A.K, A.IsStable a → A.IsStable b → (IsPrincipalAt (Desingularization.LogRegularModels.pullback A.F.X (mulIdeal a b)) R' ↔
            IsPrincipalAt (Desingularization.LogRegularModels.pullback A.F.X a) R' ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.F.X b) R') :=
          fun a b ha hb => C.cn.pr_mul (F := A.F) hs'.1 ha.1 hb.1 hCR'.1
        obtain ⟨habc, -⟩ := (pm _ _ (isStable_mulIdeal C (isStable_termSumFactorialPow C S) (isStable_mulIdeal C (isStable_balancedSumIdeal C S) (isStable_termSumIdeal C S))) h2).1 hpr
        obtain ⟨pa, pbc⟩ := (pm _ _ (isStable_termSumFactorialPow C S) (isStable_mulIdeal C (isStable_balancedSumIdeal C S) (isStable_termSumIdeal C S))).1 habc
        obtain ⟨pb, pc⟩ := (pm _ _ (isStable_balancedSumIdeal C S) (isStable_termSumIdeal C S)).1 pbc
        exact ⟨⟨R', hCR', pa⟩, ⟨R', hCR', pb⟩, ⟨R', hCR', pc⟩⟩

end Desingularization.SemistableReduction.Cubes
