import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PresentationChainBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem seminormPoint_apply_zero (w : SeminormPoint vk K) : w.v 0 = 0 := by
  by_contra h
  exact h ((w.supp 0 w.R.zero_mem).2 (fun hu => hu.2.1 rfl))

theorem isBoundedOnPolydisc_of_hasCoeffsInWithoutConstant (hWeightedBoundProperties : WeightedBoundProperties vk) {σ σ' : Type} {R : Subalgebra vk.integer K} {c : σ → MvPowerSeries σ' K} (hc : HasCoeffsInWithoutConstant R c)
    {u : SeminormPoint vk K} (hu : u.HasCenter R) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ i, constantCoeff (c i) = 0 ∧ IsBoundedOnPolydisc u (fun _ => r) (c i) r := by
  intro i
  refine ⟨(hc i).2, fun d => hu.1 ((hc i).1 d), fun d => ?_⟩
  rw [hWeightedBoundProperties.rp_const]
  by_cases hd : d = 0
  · subst hd
    rw [coeff_zero_eq_constantCoeff_apply, (hc i).2, seminormPoint_apply_zero, zero_mul]; exact hr0
  · have hdeg : Finsupp.degree d ≠ 0 := fun h => hd ((Finsupp.degree_eq_zero_iff d).1 h)
    have h1 : u.v (coeff d (c i)) ≤ 1 := (hu.2 _ ((hc i).1 d)).1
    have h2 : r ^ Finsupp.degree d ≤ r := pow_le_of_le_one hr0 hr1 hdeg
    calc u.v (coeff d (c i)) * r ^ Finsupp.degree d ≤ 1 * r :=
          mul_le_mul h1 h2 (pow_nonneg hr0 _) zero_le_one
      _ = r := one_mul r

theorem isBoundedOnPolydisc_of_hasCoeffsIn (hWeightedBoundProperties : WeightedBoundProperties vk) {σ : Type} {R : Subalgebra vk.integer K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn R F)
    {u : SeminormPoint vk K} (hu : u.HasCenter R) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : IsBoundedOnPolydisc u (fun _ => r) F 1 := by
  refine ⟨fun d => hu.1 (hF d), fun d => ?_⟩
  rw [hWeightedBoundProperties.rp_const]
  calc u.v (coeff d F) * r ^ Finsupp.degree d ≤ 1 * 1 :=
        mul_le_mul (hu.2 _ (hF d)).1 (pow_le_one₀ hr0 hr1) (pow_nonneg hr0 _) zero_le_one
    _ = 1 := one_mul 1

end

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem pullback_eq_span_of_mem_spec (hL : CubeTowers.AlgebraicLemmas vk) (A : LocalizedFrame vk) {s J : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (hJ : IsCoherentIdealSheaf A.variety J)
    {y₀ y₁ : Subalgebra vk.integer A.K} (hy₀ : y₀ ∈ normalizedBlowup A.variety s) (hy₁ : y₁ ∈ spec y₀) :
    y₁ ∈ normalizedBlowup A.variety s ∧ y₀ ≤ y₁ ∧ pullback A.variety J y₁ = span y₁ (pullback A.variety J y₀) := by
  obtain ⟨hX, -, -, -, hVs, -, hMod, -, -, hos, -⟩ := normalizedBlowup_isAdmissibleBlowup_and_tube_eq hL A hs
  have h := (hL.var.gen hVs hy₀).1 hy₁
  have hJs := (hL.idls.pull_idl hX hos hMod.1 hJ).1
  exact ⟨h.1, h.2, hL.idls.gen hVs hJs hy₀ h.1 h.2⟩

theorem supNormOnBall_le_idealNorm_of_le_at_gaussPoint (hL : CubeTowers.AlgebraicLemmas vk) (hF : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hTS : TaylorMapsAreMutualSubstitutions vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (A : LocalizedFrame vk)
    {t W : IdealSheaf vk A.K} (ht : A.IsStableIdeal t) (hW : A.IsStableIdeal W) {w u : A.Point} (hw : w ∈ A.F.tube A.variety) (hgu : A.c.IsGaussPoint w u)
    (hu : u ∈ A.F.tube A.variety) {y₀ : Subalgebra vk.integer A.K} (hy₀ : IsCenterOnModel A.F t w y₀) (C₀ : LogCoordinates y₀ (A.boundaryIdeal y₀))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    supNormOnBall A.F t W r u ≤ A.idealNorm W u → supNormOnBall A.F t W r w ≤ A.idealNorm W w := by
  intro hBu
  obtain ⟨hX, hMX, hoX, hMt, hVt, hIt, hMod, -, -, hot, -⟩ := normalizedBlowup_isAdmissibleBlowup_and_tube_eq hL A ht
  obtain ⟨y₁, ⟨hy₁, hu₁⟩, -⟩ := hL.model.centre hMt hu
  obtain ⟨l, hl, -, hkl, -, -, -⟩ := exists_isPresentationWordAt_normalizedBlowup hL hF A ht hy₀.1
  have hInvt : IsStable A.c A.variety t := ⟨ht.1.1, ht.1.2.1, ht.2⟩
  have hgen := hF.gaussPointProperties.gen A.c hMX hoX A.F.inv w hw u hgu t hInvt ht.1.2.2 y₀ hy₀.1 y₁ hy₁ hy₀.2 hu₁ l hl
  have hPt₀ : IsPoint y₀ := isPoint_of_mem_variety hL.var hVt hy₀.1
  obtain ⟨τ₀, hm₀, hT₀, hk₀⟩ := (hL.taylorPt A.K A.boundaryIdeal y₀ hPt₀ C₀).1 1
  have hk₀' : ∀ f ∈ y₀, HasCoeffsIn y₀ (τ₀ f) := hk₀ y₀.one_mem
  obtain ⟨C₁, τ₁, cc, cc', hm₁, hT₁, hcc, -, hsub, -⟩ := hTS A t y₀ y₁ C₀ τ₀ ht hy₀.1 hy₁ hgen.2.1 hm₀ hT₀
  have htw := ((hC.taylor_expansion A.K A.j A.F t W ht.1 hW.1 w hw y₀ hy₀ C₀ τ₀ hm₀ hT₀).2 r hr0 hr1)
  have htu := ((hC.taylor_expansion A.K A.j A.F t W ht.1 hW.1 u hu y₁ ⟨hy₁, hu₁⟩ C₁ τ₁ hm₁ hT₁).2 r hr0 hr1)
  obtain ⟨-, hy01, hpg⟩ := pullback_eq_span_of_mem_spec hL A ht hW.1.1 hy₀.1 hgen.2.1
  have hJs := (hL.idls.pull_idl hX hot hMod.1 hW.1.1).1
  have hfy : pullback A.variety W y₀ ⊆ y₀ := (idealSheaf_apply_subset_fg_nonzero hL hVt hJs hy₀.1).1
  have hsb := (hL.standing_hypotheses.sb A.K A.j A.F A.variety A.variety A.c hMX hoX A.F.inv).2.2.2 W hW.1
  have hnm : A.idealNorm W w = A.idealNorm W u := (hsb.1 hW) w hw u hgu
  obtain ⟨f, hf, d, hfd⟩ := htw.2
  rw [← hfd, hnm]
  refine le_trans ?_ hBu
  have hfy₁ : f ∈ pullback A.variety W y₁ := by rw [hpg]; exact Submodule.subset_span hf
  have hBd : IsBoundedOnPolydisc u (fun _ => r) (τ₁ f) (supNormOnBall A.F t W r u) := by
    refine ⟨fun d => ?_, fun d => ?_⟩
    · obtain ⟨τ₁', hm₁', hT₁', hk₁'⟩ := (hL.taylorPt A.K A.boundaryIdeal y₁ (isPoint_of_mem_variety hL.var hVt hy₁) C₁).1 1
      have e : τ₁' = τ₁ := (hL.taylorPt A.K A.boundaryIdeal y₁ (isPoint_of_mem_variety hL.var hVt hy₁) C₁).2 τ₁' τ₁ hm₁' hm₁
        (fun i => by rw [hT₁'.1 i, hT₁.1 i]) (fun i => by rw [hT₁'.2.1 i, hT₁.2.1 i])
        (fun i => by rw [hT₁'.2.2 i, hT₁.2.2 i])
      rw [← e]
      exact hu₁.1 (hk₁' y₁.one_mem f ((idealSheaf_apply_subset_fg_nonzero hL hVt hJs hy₁).1 hfy₁) d)
    · rw [hWeightedBoundProperties.rp_const]; exact htu.1 f hfy₁ d
  have hBd0 : IsBoundedOnPolydisc u (fun _ => r) (τ₀ f) (supNormOnBall A.F t W r u) := by
    rw [hsub f]
    exact hWeightedBoundProperties.subst (fun _ => hr0) (fun _ => hr0) hBd (isBoundedOnPolydisc_of_hasCoeffsInWithoutConstant hWeightedBoundProperties hcc hu₁ hr0 hr1)
  have h1 := hBd0.2 d
  rw [hWeightedBoundProperties.rp_const] at h1
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)) h1
  have hh : coeff d (τ₀ f) ∈ y₀ := hk₀' f (hfy hf) d
  rw [hgen.1 _ hh]
  have := valuation_coeff_le_gaussNorm hF.gauss hy₀.2 (hkl _ hh) 0
  rwa [coeff_zero_eq_constantCoeff_apply, isDeformationMap_word l] at this

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
