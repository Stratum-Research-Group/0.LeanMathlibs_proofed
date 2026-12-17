import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SupNormBoundAtGaussPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GenericTranslate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem supNormOnBall_le_idealNorm_at_gaussPoint (hL : CubeTowers.AlgebraicLemmas vk) (hF : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hTS : TaylorMapsAreMutualSubstitutions vk) (hCB : WeightedBoundCommutes vk)
    (hCond : NormConstantOnBallIff vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (A : LocalizedFrame vk)
    {t W : IdealSheaf vk A.K} (ht : A.IsStableIdeal t) (hW : A.IsStableIdeal W) {w u : A.Point} (hw : w ∈ A.F.tube A.variety) (hgu : A.c.IsGaussPoint w u)
    (hu : u ∈ A.F.tube A.variety) {x₀ y₀ : Subalgebra vk.integer A.K} (hx₀ : IsCenterOnModel A.F W w x₀) (hy₀ : IsCenterOnModel A.F t w y₀)
    (hD : Dominates x₀ y₀) (C₀ : LogCoordinates y₀ (A.boundaryIdeal y₀)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    supNormOnBall A.F t W r w ≤ A.idealNorm W w → supNormOnBall A.F t W r u ≤ A.idealNorm W u := by
  intro hBw
  obtain ⟨hX, hMX, hoX, hMt, hVt, hIt, hMod, hQπ, -, hot, -⟩ := normalizedBlowup_isAdmissibleBlowup_and_tube_eq hL A ht
  obtain ⟨y₁, ⟨hy₁, hu₁⟩, -⟩ := hL.model.centre hMt hu
  obtain ⟨l, hl, hkp, hkl, hπl, -, hicl⟩ := exists_isPresentationWordAt_normalizedBlowup hL hF A ht hy₀.1
  have hInvt : IsStable A.c A.variety t := ⟨ht.1.1, ht.1.2.1, ht.2⟩
  have hgen := hF.gaussPointProperties.gen A.c hMX hoX A.F.inv w hw u hgu t hInvt ht.1.2.2 y₀ hy₀.1 y₁ hy₁ hy₀.2 hu₁ l hl
  have hPt₀ : IsPoint y₀ := isPoint_of_mem_variety hL.var hVt hy₀.1
  obtain ⟨τ₀, hm₀, hT₀, hk₀⟩ := (hL.taylorPt A.K A.boundaryIdeal y₀ hPt₀ C₀).1 1
  have hk₀' : MapsCoeffsInto τ₀ y₀ := hk₀ y₀.one_mem
  obtain ⟨C₁, τ₁, cc, cc', hm₁, hT₁, -, hcc', -, hsub'⟩ := hTS A t y₀ y₁ C₀ τ₀ ht hy₀.1 hy₁ hgen.2.1 hm₀ hT₀
  have hPt₁ : IsPoint y₁ := isPoint_of_mem_variety hL.var hVt hy₁
  have hk₁ : MapsCoeffsInto τ₁ y₁ := by
    obtain ⟨τ₁', hm₁', hT₁', hk₁'⟩ := (hL.taylorPt A.K A.boundaryIdeal y₁ hPt₁ C₁).1 1
    have e : τ₁' = τ₁ := (hL.taylorPt A.K A.boundaryIdeal y₁ hPt₁ C₁).2 τ₁' τ₁ hm₁' hm₁
      (fun i => by rw [hT₁'.1 i, hT₁.1 i]) (fun i => by rw [hT₁'.2.1 i, hT₁.2.1 i])
      (fun i => by rw [hT₁'.2.2 i, hT₁.2.2 i])
    rw [← e]; exact hk₁' y₁.one_mem
  have htu := ((hC.taylor_expansion A.K A.j A.F t W ht.1 hW.1 u hu y₁ ⟨hy₁, hu₁⟩ C₁ τ₁ hm₁ hT₁).2 r hr0 hr1)
  obtain ⟨-, hy01, hpg⟩ := pullback_eq_span_of_mem_spec hL A ht hW.1.1 hy₀.1 hgen.2.1
  have hJs := (hL.idls.pull_idl hX hot hMod.1 hW.1.1).1
  have hfy : pullback A.variety W y₀ ⊆ y₀ := (idealSheaf_apply_subset_fg_nonzero hL hVt hJs hy₀.1).1
  have hsb := (hL.standing_hypotheses.sb A.K A.j A.F A.variety A.variety A.c hMX hoX A.F.inv).2.2.2 W hW.1
  have hnm : A.idealNorm W w = A.idealNorm W u := (hsb.1 hW) w hw u hgu
  have hBall := ((hCond A t W w x₀ y₀ C₀ τ₀ r ht.1 hW.1 hw hx₀ hy₀ hD hm₀ hT₀ hr0 hr1).1).1 hBw
  obtain ⟨m, hm, hxm, hnmw⟩ := hC.cn.pr_mono hW.1 hW.1 hx₀.1 ((hL.normalizedBlowup_properties.var hX hW.1.1).2.2.1 x₀ hx₀.1)
  have hwx : w ∈ A.F.tube {x₀} := ⟨hw.1, hw.2.1, x₀, rfl, hx₀.2⟩
  have hT : A.idealNorm W w = w.v m := hnmw w hwx
  have ht0 : 0 ≤ w.v m := w.nonneg m
  obtain ⟨τω, hτω, hτωm⟩ := hF.seriesExpansion_exists.word_hom l
  have hτωf : (⇑τω) = (expansionOfList l).τ := funext hτω
  have hkτω : MapsCoeffsInto τω y₀ := by rw [hτωf]; exact hkl
  obtain ⟨hπy, -, -, -, -, -, hπne⟩ := idealSheaf_apply_subset_fg_nonzero hL hVt hQπ.1 hy₀.1
  have h0rad : (0 : A.K) ∈ radical y₀ (A.boundaryIdeal y₀) := ⟨y₀.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hkrad : ∀ p ∈ l, MapsCoeffsInto p.τ (radical y₀ (A.boundaryIdeal y₀)) := fun p hp => hF.keep.krad p.τ (hkp p hp) hπy (hπl p hp)
  have hrad2 := hF.seriesExpansion_exists.word_keeps l (S := radical y₀ (A.boundaryIdeal y₀)) h0rad hkrad
  have hπτ : ∀ f ∈ A.boundaryIdeal y₀, HasCoeffsIn (radical y₀ (A.boundaryIdeal y₀)) (τω f) := fun f hf d => by
    rw [hτω]; exact hrad2 f (mem_radical_of_mem hπy hf) d
  have hComm : CommutesUpToSubstitution y₀ τω τ₀ :=
    (hF.logSubmersive_taylor_substitution A.boundaryIdeal y₀ C₀ τ₀ hPt₀ hπy hπne hm₀ hT₀ (expansionOfList l) τω hτω hτωm
      (by rw [hτωf]; exact GaussPointDescent.mapsFieldOfDefinitionToPowerSeries_of_isPresentationWordAt A.c hl) hkτω hπτ).2.1
  have hNx : IsNormal x₀ := (hL.base.pt (isPoint_of_mem_variety hL.var (hL.normalizedBlowup_properties.var hX hW.1.1).1 hx₀.1)).2.1
  have hiclm : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal y₀ (pullback A.variety W y₀) ⊆ span x₀ {m} := by
    rw [← integralClosureIdeal_span_singleton_of_isNormal hL.icl hNx hxm]
    apply hL.icl.mono hD.1
    intro x hx
    exact hL.icl.span.2.2.1 (Submodule.subset_span (pullback_subset_of_dominates hD hx))
  have h0icl : (0 : A.K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal y₀ (pullback A.variety W y₀) := by
    rw [← hL.icl.span.1]; exact Submodule.zero_mem _
  have hwicl := hF.seriesExpansion_exists.word_keeps l (S := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal y₀ (pullback A.variety W y₀)) h0icl (hicl W hW)
  have hBoundedOnPolydisc : ∀ s ∈ pullback A.variety W y₀, IsBoundedOnPolydisc u (fun _ => r) (τ₀ s) (w.v m) := by
    intro s hs
    have hsy : s ∈ y₀ := hfy hs
    have hsicl : s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal y₀ (pullback A.variety W y₀) := hL.icl.span.2.2.1 (Submodule.subset_span hs)
    have hB1 : IsBoundedOnPolydisc w (Sum.elim (fun _ => r) (fun _ => 1)) (composeExpansions τ₀ τω s) (w.v m) := by
      rw [hWeightedBoundProperties.dbl_iff]
      intro d e
      have he : coeff e (τω s) ∈ span x₀ {m} := by rw [hτω]; exact hiclm (hwicl s hsicl e)
      obtain ⟨a, ha, hae⟩ := mem_span_singleton.1 he
      have hBa := hBall.1 a ha
      have hBm := hBall.2 m hm
      have hprod := hWeightedBoundProperties.mul (fun _ => hr0) hBa hBm
      rw [← map_mul, ← hae, one_mul] at hprod
      refine ⟨hprod.1 d, ?_⟩
      rw [hWeightedBoundProperties.rp_const, hWeightedBoundProperties.rp_const, one_pow, mul_one, ← hWeightedBoundProperties.rp_const]
      exact hprod.2 d
    have : Finite (expansionOfList l).σ := (expansionOfList l).fin
    have hB2 := hCB y₀ w τω τ₀ s r (w.v m) hy₀.2 hr0 hr1 hτωm hm₀ hkτω hk₀' hsy hComm hB1
    rw [hWeightedBoundProperties.dbl_iff] at hB2
    refine ⟨fun e => hu₁.1 (hy01 (hk₀' s hsy e)), fun e => ?_⟩
    have hce : coeff e (τ₀ s) ∈ y₀ := hk₀' s hsy e
    rw [hWeightedBoundProperties.rp_const, hgen.1 _ hce, ← hτωf]
    show (⨆ d, w.v (coeff d (τω (coeff e (τ₀ s))))) * r ^ Finsupp.degree e ≤ w.v m
    rw [Real.iSup_mul_of_nonneg (pow_nonneg hr0 _)]
    apply ciSup_le
    intro d
    have := (hB2 d e).2
    rw [hWeightedBoundProperties.rp_const, hWeightedBoundProperties.rp_const, one_pow, mul_one] at this
    exact this
  have hall : ∀ f ∈ pullback A.variety W y₁, IsBoundedOnPolydisc u (fun _ => r) (τ₁ f) (w.v m) := by
    intro f hf
    rw [hpg] at hf
    unfold span at hf
    induction hf using Submodule.span_induction with
    | mem s hs =>
      rw [hsub' s (hy01 (hfy hs))]
      exact hWeightedBoundProperties.subst (fun _ => hr0) (fun _ => hr0) (hBoundedOnPolydisc s hs) (isBoundedOnPolydisc_of_hasCoeffsInWithoutConstant hWeightedBoundProperties hcc' hu₁ hr0 hr1)
    | zero =>
      rw [map_zero]
      refine ⟨fun d => by simp, fun d => ?_⟩
      simp only [map_zero, seminormPoint_apply_zero, zero_mul]; exact ht0
    | add a b _ _ ha hb => rw [map_add]; exact (hWeightedBoundProperties.add (fun _ => hr0) ha hb).1
    | smul a b _ hb =>
      have e : a • b = (a : A.K) * b := rfl
      rw [e, map_mul]
      have := hWeightedBoundProperties.mul (fun _ => hr0) (isBoundedOnPolydisc_of_hasCoeffsIn hWeightedBoundProperties (hk₁ a a.2) hu₁ hr0 hr1) hb
      rwa [one_mul] at this
  obtain ⟨f, hf, d, hfd⟩ := htu.2
  rw [← hfd, ← hnm, hT]
  have := (hall f hf).2 d
  rwa [hWeightedBoundProperties.rp_const] at this

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
