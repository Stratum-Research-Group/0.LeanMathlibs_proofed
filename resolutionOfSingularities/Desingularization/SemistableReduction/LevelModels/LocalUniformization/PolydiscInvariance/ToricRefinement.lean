import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.VariableRescaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TorusPresentationInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

namespace DirectionConclusionOfNotBallInvariant
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem scalesByUnit_mono {σ : Type} {S T : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K} {m : K} (h : S ≤ T)
    (hs : ScalesByUnit (S : Set K) τ m) : ScalesByUnit (T : Set K) τ m := by
  obtain ⟨U, hU, hU0, he⟩ := hs
  exact ⟨U, fun d => h (hU d), hU0, he⟩

theorem rescaleBy_renameVariables {σ τ : Type} (e : σ ≃ τ) (B : PowerSeriesHom vk K σ) (h : K) :
    rescaleBy (fun _ => h) (RenameVariables.renameVariables e B) = fun f => rename e (rescaleBy (fun _ => h) B f) := by
  funext f
  ext d
  rw [rescaleBy, coeff_rescale_const, RenameVariables.renameVariables_apply, RenameVariables.coeff_rename_equiv, RenameVariables.coeff_rename_equiv, rescaleBy,
    coeff_rescale_const, RenameVariables.degree_equivMapDomain]

theorem scalesByUnit_rescaleBy_renameVariables {σ τ : Type} (e : σ ≃ τ) {B : PowerSeriesHom vk K σ} {h m : K} {S : Set K}
    (hs : ScalesByUnit S (rescaleBy (fun _ => h) B) m) : ScalesByUnit S (rescaleBy (fun _ => h) (RenameVariables.renameVariables e B)) m := by
  rw [rescaleBy_renameVariables]
  exact scalesByUnit_rename e hs

theorem mapsFieldOfDefinitionToPowerSeries_of_isCoordinateTranslation (hR : SemistableChartLogCoordinates vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hAC : BallIsProductOfAxes vk) (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) {l : Cr.CoordIndex}
    {α : PowerSeriesHom vk K Unit} (h : Cr.IsCoordinateTranslation l α) : MapsFieldOfDefinitionToPowerSeries vk ⇑α := by
  obtain ⟨⟨q, hq, -⟩, hax, -⟩ := hR.ball Cr
  choose β hβ _ using hax
  have hco := (hAC q Cr.coord Cr.isMultiplicative β hq (fun l' => ⟨(hβ l').1, (hβ l').2.2⟩)).1
  have e : α = β l := isCoordinateTranslation_unique hPowerSeriesExtension Cr hq.2.1 h (hβ l)
  obtain ⟨L, hL, hc⟩ := hTL Cr.coord Cr.isMultiplicative q hq.1 hq.2.2.2.1 hq.2.1 (CubeTowers.essFiniteType_of_isPoint Cr.pt)
  refine ⟨L, hL, fun f hf d => ?_⟩
  have ed : d = Finsupp.single () (d ()) := by
    ext u
    simp
  rw [ed, e, ← hco]
  exact hc f hf _

end DirectionConclusionOfNotBallInvariant

attribute [local instance 10000] DirectionConclusionOfNotBallInvariant.instAlgebraIntegerRatFunc

open Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant in
theorem directionConclusionOfNotBallInvariant_of_toricRefinement (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (n : ℕ) (hB : SpecLocalizationProperties vk) (hGE : GaussExtensionProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hWeightedBoundProperties : WeightedBoundProperties vk)
    (hR : SemistableChartLogCoordinates vk) (hBallGaussPointProperties : BallGaussPointProperties vk) (hAC : BallIsProductOfAxes vk) (hD : ScaledMapsCoeffsIntoOfDenominatorDividingPow vk) (hAW : SeparableAlgebraicityOfWords vk) (hBC : ScaledBallCarried vk)
    (hChartAfterGaussExtension : ExistsChartAfterGaussExtension vk n) (hToricRefinement : ToricRefinement vk) (hChartFromBlowup : ChartFromBlowup vk) (hKD : MapsCoeffsIntoDescends vk) (hVD : VisibleDescends vk) (hScaledMapsCoeffsInto : ScaledDeformationMapsCoeffsIntoNormalization vk)
    (hAN : AwayCoherentNormalLocalization vk) (hRatFuncLift : ExistsRatFuncLiftOfFirstVar (k := k)) (hVS : VarsSnocOfIntermediateField (k := k)) (hAU : AdjoinVariablesPreservesCoordinateLine vk) (hExistsCenterOfValuation : ExistsCenterOfValuation vk)
    (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) : DirectionConclusionOfNotBallInvariant vk n := by
  intro K _ _ j K₀ χ η R P p Γ _ σ α gen D m τ q hIn htr hnf
  classical
  obtain ⟨M, cap, m₀, η₁, hM1, ht0, ht1, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩, hkq, hka, hE, hunf, hdτ, hdσ⟩ :=
    exists_pow_isMaximalFixingPush_of_coordinateDirectionData hR hPowerSeriesExtension hD hBallGaussPointProperties hAC K₀ χ η R P p Γ σ α gen D m τ q hIn hnf
  have hd := hIn.data
  have hql : MapsFieldOfDefinitionToPowerSeries vk q := hTL τ.coord τ.isMultiplicative q hIn.ball.1 hIn.ball.2.2.2.1 hIn.ball.2.1 (CubeTowers.essFiniteType_of_isPoint hd.pt)
  have hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀ := hql.imp fun _ h => h.1
  have hpR : p ∈ R := hd.p_mem.1
  have hp0 : p ≠ 0 := hd.p_unit.2.1
  have hhR : p ^ M ∈ R := R.pow_mem hpR M
  have hh0 : p ^ M ≠ 0 := pow_ne_zero _ hp0
  set t := η.v (p ^ M) with ht
  set r := 2 * m₀ / t ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hgen : ∀ γ, ∃ l, ¬ IsInvariantUnderPolydisc η₁ (fun _ => r) (α γ l) ∧ gen γ l := by
    intro γ
    obtain ⟨l, hl⟩ := hunf γ
    refine ⟨l, hl, ?_⟩
    by_contra hng
    have hfix := ExtensionFixing.isInvariantUnderUnitPolydisc_of_isTorusPresentation hPowerSeriesExtension hWeightedBoundProperties K₀ χ hd.vars η₁
      (fun a => by obtain ⟨q', hq', ht'⟩ := hd.exists_torus a; exact ⟨q', hE.fixes_presentations q' hq', ht'⟩)
      (α γ l) (hIn.tor γ l hng).1 (hIn.tor γ l hng).2
    exact hl (fun f hf => hWeightedBoundProperties.mono (hfix f hf) (fun _ => ⟨hr0.le, c8⟩) le_rfl)
  obtain ⟨η₁p, A, R₁, φP, e, hU, hSet, htrd, hFB, hAR, hRA, hφ, hφT⟩ :=
    exists_torusInvariantSetup_ratFunc hB hExistsCenterOfValuation hVS hGE hPowerSeriesExtension hAW hBC hWeightedBoundProperties hR hBallGaussPointProperties K₀ χ η R P p Γ σ α gen D m τ q hIn hE c5 c10 hlev hql
  have hax : ∀ a : (Σ γ, (σ γ).CoordIndex), ∃ (C' : FramedSemistableRing η₁p) (l' : C'.CoordIndex) (α' : PowerSeriesHom vk (RatFunc K) Unit),
      C'.IsCoordinateTranslation l' α' ∧ IsExtensionFixing (toRatFunc k K) ![RatFunc.X] (α a.1 a.2) α' ∧ IsDeformationMap α' := fun a =>
    exists_isCoordinateTranslation_ratFunc hR hGE hAU hU c10 (σ a.1) (hIn.below a.1).1 hd.cen hE.cen a.2 (α a.1 a.2) (hIn.axis a.1 a.2)
  choose σ' l' αK hαax hαext hαm using hax
  have hΨ0 : (0 : RatFunc K) ∉ ({toRatFunc k K p, RatFunc.X} : Finset (RatFunc K)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h0 => hp0 ?_, fun h0 => RatFunc.X_ne_zero h0.symm⟩
    exact (map_eq_zero_iff _ (toRatFunc k K).toRingHom.injective).1 h0.symm
  obtain ⟨s, c, ℓ, hc, hcb, hF⟩ := hChartAfterGaussExtension _ _ η₁p _ R₁ _ hSet (by rw [htrd]; exact htr) hFB
    {toRatFunc k K p, RatFunc.X} hΨ0 (Σ γ, (σ γ).CoordIndex) σ' l' αK cap 2 hαax c1 c4 one_lt_two
  have hDsq : D ≤ D ^ 2 := by nlinarith [hIn.D_ge]
  have hr2 : D ^ 2 * (r * 2) ≤ cap := by rw [hr]; linarith [c6]
  have hvp : η.v p ^ M = t := by rw [ht, seminormPoint_toFun_pow η (hd.loc.1 hpR) M]
  refine ⟨s + 1, M, Fin.cons m₀ c, fun γ l => (ℓ ⟨γ, l⟩).succ, fun γ l => c (ℓ ⟨γ, l⟩) < cap, {0},
    fun b => ?_, fun b hb => ?_, fun γ => ?_, ?_⟩
  · refine Fin.cases ⟨c5, c10⟩ (fun b => ?_) b
    simp only [Fin.cons_succ]
    exact hc b
  · rw [Set.mem_singleton_iff] at hb
    subst hb
    rw [Fin.cons_zero, hvp]
    exact c9
  · obtain ⟨l, hl, hg⟩ := hgen γ
    have hnf1 : ¬ IsInvariantUnderPolydisc η₁p (fun _ => r) (αK ⟨γ, l⟩) := fun hf =>
      hl ((hGE.invariantWithRadius_iff (α γ l) (αK ⟨γ, l⟩) isPurelyTranscendentalBy_toRatFunc_X hU.gext (fun a => by rw [Fin.fin_one_eq_zero a]; simpa using c5.le)
        (fun _ => hr0.le) (hIn.axis γ l).1 (hαext ⟨γ, l⟩)).1 hf)
    have hlt := (hcb ⟨γ, l⟩).2 r hr0 hnf1
    have hcl : 0 < c (ℓ ⟨γ, l⟩) := (hc _).1
    have hD1 := hIn.D_ge
    refine ⟨l, hg, ?_, ?_, fun l' hl' => ?_⟩
    · show c (ℓ ⟨γ, l⟩) < cap
      nlinarith
    · simp only [Fin.cons_succ]
      nlinarith
    · simp only [Fin.cons_succ]
      have : cap ≤ c (ℓ ⟨γ, l'⟩) := not_lt.1 hl'
      nlinarith
  · intro K' _ _ i v η' R' E hV hG' hEf hvE hEform hR'pt hR'sp hcen' hB0
    obtain ⟨i₁, hi₁, hi₁X, hV₁⟩ := hRatFuncLift i v hV
    have hfr : IsFractionSubalgebra η₁p.R := by rw [hU.top]; exact isFractionSubalgebra_top
    obtain ⟨η₁', hG₁, -⟩ := hGE.ex i₁ (fun b : Fin s => v b.succ) c η₁p hV₁ hfr (fun b => (hc b).1)
    obtain ⟨C0, h0ch, h0den, h0see, h0seev, h0P, h0T, h0ax⟩ := hF K' i₁ (fun b : Fin s => v b.succ) η₁' hV₁ hG₁
    have hqτ : ScalesByUnit (τ.R : Set K) q (p ^ M) :=
      (hR.mon τ).2.2.2.2 q hIn.ball.1 (preservesCoordinates_of_isTranslationBall hR hPowerSeriesExtension τ hIn.ball) (p ^ M)
        (MonomialDenominators.isMonomial_pow hR τ hIn.belowτ.2.2.1 M)
    have hqτp : ScalesByUnit (τ.R : Set K) q p :=
      (hR.mon τ).2.2.2.2 q hIn.ball.1 (preservesCoordinates_of_isTranslationBall hR hPowerSeriesExtension τ hIn.ball) p hIn.belowτ.2.2.1
    have hsqr : ScalesByUnit (R : Set K) (rescaleBy (fun _ => p ^ M) (RenameVariables.renameVariables e q)) p :=
      scalesByUnit_rescaleBy_renameVariables e (scalesByUnit_rescaleBy_of_mem hhR (scalesByUnit_mono hIn.belowτ.1 hqτp))
    have hsqrh : ScalesByUnit (R : Set K) (rescaleBy (fun _ => p ^ M) (RenameVariables.renameVariables e q)) (p ^ M) :=
      scalesByUnit_rescaleBy_renameVariables e (scalesByUnit_rescaleBy_of_mem hhR (scalesByUnit_mono hIn.belowτ.1 hqτ))
    have hb := RenameVariables.isTranslationBall_renameVariables e hIn.ball
    have hxR : ∀ a, (τ.coord ∘ e.symm) a ∈ R ∧ ((τ.isMultiplicative ∘ e.symm) a = true → p ^ M / (τ.coord ∘ e.symm) a ∈ R) := by
      intro a
      exact ⟨hIn.belowτ.1 (coord_mem_ring τ _), fun hε => hdτ _ hε⟩
    have hA := exists_blowupCharts_preservesCoordinates hB hGE hPowerSeriesExtension hWeightedBoundProperties hR hBallGaussPointProperties hToricRefinement hChartFromBlowup hScaledMapsCoeffsInto hlev hd.pt hpR hd.p_unit hd.loc hM1
      (fun q hq => hd.keeps q hq) c5 c10 hE.top hE.cen hRA hU.gext hU.top φP (RenameVariables.renameVariables e q)
      (RenameVariables.isDeformationMap_renameVariables e hIn.ball.1)
      (by obtain ⟨L, hL, hc⟩ := hql
          exact ⟨L, hL, fun f hf d => by rw [RenameVariables.renameVariables_apply, RenameVariables.coeff_rename_equiv]; exact hc f hf _⟩)
      (mapsCoeffsInto_rescaleBy_renameVariables e hkq) hsqr (isGaussPointOfBall_renameVariables e hE.push) hφ c hc i v η' R' E hV hG'
      hEf hvE hEform hR'pt hR'sp hcen' (hB0 0 rfl) i₁ hi₁ hi₁X hV₁ η₁' hG₁ C0 h0ch h0den
      (h0see _ (by simp)) (h0see _ (by simp)) h0seev h0P h0T
    obtain ⟨T, jj, C, C1, φ', q', hTf, hTR', hjT, hj0, hpn, hz, hC1, hgenC, hmono, hdenC, ⟨hrr, hxu⟩, hsat, hPC,
      hTC, hkφ, hle01, hmon01, hkept01, hsee, hR'C1, hR'z, hφm, hq'm, hq', hφq', hiR, hη₁'top, hG1', hCs, hC1s⟩ := hA
    refine ⟨T, jj, C, hTf, hTR', hjT, hj0, hpn, hz, hmono, hPC, hTC, fun γ l α' hα' => ?_, hCs⟩
    have hext1 : IsExtensionFixing i₁ (fun b : Fin s => v b.succ) (αK ⟨γ, l⟩) α' :=
      isExtensionFixing_comp isPurelyTranscendentalBy_toRatFunc_X hi₁ (hαext ⟨γ, l⟩) (fun f d => hα'.1 f d)
        (fun a => by rw [Fin.fin_one_eq_zero a]; simp only [Matrix.cons_val_fin_one]; rw [hi₁X]; exact hα'.2 0)
        (fun b => hα'.2 b.succ)
    have h0 := h0ax ⟨γ, l⟩ α' hext1
    have hsα : ScalesByUnit (R : Set K) (rescaleBy (fun _ => p ^ M) (α γ l)) p :=
      scalesByUnit_rescaleBy_of_mem hhR (scalesByUnit_mono (hIn.below γ).1 ((hR.mon (σ γ)).2.2.2.2 (α γ l) (hIn.axis γ l).1
        (preservesCoordinates_of_isCoordinateTranslation hR hPowerSeriesExtension _ (hIn.axis γ l)) p (hIn.below γ).2.2.1))
    have hipu : IsUnitIn η'.R (i p) := by
      have hle := hG'.2.1.1
      refine ⟨hle (Algebra.subset_adjoin (Or.inl ⟨p, hd.p_unit.1, rfl⟩)),
        (map_ne_zero_iff _ i.toRingHom.injective).2 hp0, ?_⟩
      rw [← map_inv₀]
      exact hle (Algebra.subset_adjoin (Or.inl ⟨_, hd.p_unit.2.2, rfl⟩))
    have hhη₁ : η₁'.v (i (p ^ M)) = η.v (p ^ M) := by
      rw [← hG1'.1.2]
      exact hE.eq (p ^ M) hhR hh0 (by rw [div_self hh0]; exact R.one_mem)
    have hm0t : m₀ < η.v (p ^ M) := lt_of_lt_of_le c7 (by nlinarith)
    exact preservesCoordinates_and_movesVisibly_rescaleBy_variable hB hR hWeightedBoundProperties hKD hVD hScaledMapsCoeffsInto hAN hd.pt hpR hp0 hM1 hm0t c2 hb (mapsCoeffsInto_rescaleBy_renameVariables e hkq) hsqrh hxR
      (hIn.axis γ l).1 (mapsFieldOfDefinitionToPowerSeries_of_isCoordinateTranslation hR hPowerSeriesExtension hAC hTL (σ γ) (hIn.axis γ l)) (hka γ l) hsα hV hG' hEf hvE hEform hR'pt hR'sp (hB0 0 rfl) hipu hcen' hη₁'top
      (fun b => hG₁.2.2.1 b) hhη₁ hC1 hgenC hmono hdenC hrr hxu hsat hkφ hle01 hmon01 hkept01 hsee hR'z hφm hq'm hq'
      hφq' hiR (ℓ ⟨γ, l⟩) α' hα' h0 hCs hC1s

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
