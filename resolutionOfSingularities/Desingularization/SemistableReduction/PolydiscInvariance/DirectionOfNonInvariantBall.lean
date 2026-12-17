import Desingularization.SemistableReduction.PolydiscInvariance.RescaledSeriesOfSpecialization
import Desingularization.SemistableReduction.PolydiscInvariance.CoordinateTorusInvariance
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

namespace DirectionConclusionOfNotInvariantBall
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mapsToUnitMultiple_mono {σ : Type} {S T : Subalgebra k K} {τ : K → MvPowerSeries σ K} {m : K} (h : S ≤ T)
    (hs : MapsToUnitMultiple (S : Set K) τ m) : MapsToUnitMultiple (T : Set K) τ m := by
  obtain ⟨U, hU, hU0, he⟩ := hs
  exact ⟨U, fun d => h (hU d), hU0, he⟩

theorem rescaleSeries_rename {σ τ : Type} (e : σ ≃ τ) (B : SeriesAlgHom k K σ) (h : K) :
    rescaleSeries (fun _ => h) (VariableRenaming.rename e B) = fun f => rename e (rescaleSeries (fun _ => h) B f) := by
  funext f
  ext d
  rw [rescaleSeries, coeff_rescale_const, VariableRenaming.rename_apply, VariableRenaming.coeff_rename_eq_coeff_equivMapDomain_symm, VariableRenaming.coeff_rename_eq_coeff_equivMapDomain_symm, rescaleSeries,
    coeff_rescale_const, VariableRenaming.degree_equivMapDomain]

theorem mapsToUnitMultiple_rescaleSeries_rename {σ τ : Type} (e : σ ≃ τ) {B : SeriesAlgHom k K σ} {h m : K} {S : Set K}
    (hs : MapsToUnitMultiple S (rescaleSeries (fun _ => h) B) m) : MapsToUnitMultiple S (rescaleSeries (fun _ => h) (VariableRenaming.rename e B)) m := by
  rw [rescaleSeries_rename]
  exact mapsToUnitMultiple_rename e hs

end DirectionConclusionOfNotInvariantBall

open Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall in
theorem directionConclusionOfNotInvariantBall_of_ballIsProductOfAxes (k : Type u) [Field k] (n : ℕ) (hB : SubalgebraSpectrumProperties k) (hGE : GaussExtensionProperties k) (hDeformationExtensionProperties : DeformationExtensionProperties k) (hWeightedBoundProperties : WeightedBoundProperties k)
    (hR : RegularChartLogCoordCorrespondence k) (hBallGaussPointProperties : BallGaussPointProperties k) (hAC : BallIsProductOfAxes k) (hD : PreservesCoeffsAfterScaling k) (hAW : CarriedDeformationsSeparablyAlgebraic k) (hBC : ScaledBallCarried k)
    (hVisibleCoordinateCharts : VisibleCoordinateChartsOnGaussExtension k n) (hToricRefinement : ToricRefinementExists k) (hChartFromInvariantBlowup : ChartComesFromInvariantBlowup k) (hKD : PreservesCoeffsDescendsToSpecialization k) (hVD : VisibilityDescendsToSpecialization k) (hScaledPreservesCoeffs : ScaledDeformationPreservesCoeffs k)
    (hAN : AwayIsNoetherianNormal k) (hVarsFactor : VarsFactorThroughRatFunc k) (hVS : VarsSnocTrdeg k) (hAU : CoordinateLineExtends k) (hExistsCenterOfBoundedSubalg : ExistsCenterOfBoundedSubalgebra k) : DirectionConclusionOfNotInvariantBall k n := by
  intro K _ _ j K₀ χ η R P p Γ _ σ α gen D m τ q hIn htr hnf
  classical
  obtain ⟨M, cap, m₀, η₁, hM1, ht0, ht1, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩, hkq, hka, hE, hunf⟩ :=
    exists_isMaximalFixingPush_of_not_isInvariantUnderPolydisc hR hDeformationExtensionProperties hD hBallGaussPointProperties hAC K₀ χ η R P p Γ σ α gen D m τ q hIn hnf
  have hd := hIn.data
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
    have hfix := ExtendedPresentation.isInvariantUnderUnitPolydisc_of_isCoordinateTorus hDeformationExtensionProperties hWeightedBoundProperties K₀ χ hd.vars η₁
      (fun a => by obtain ⟨q', hq', ht'⟩ := hd.exists_torus a; exact ⟨q', hE.fixes_presentations q' hq', ht'⟩)
      (α γ l) (hIn.tor γ l hng).1 (hIn.tor γ l hng).2
    exact hl (fun f hf => hWeightedBoundProperties.mono (hfix f hf) (fun _ => ⟨hr0.le, c8⟩) le_rfl)
  obtain ⟨η₁p, A, R₁, φP, e, hU, hSet, htrd, hFB, hAR, hRA, hφ, hφT⟩ :=
    exists_torusInvariantData_of_isMaximalFixingPush hB hExistsCenterOfBoundedSubalg hVS hGE hDeformationExtensionProperties hAW hBC hWeightedBoundProperties hR hBallGaussPointProperties K₀ χ η R P p Γ σ α gen D m τ q hIn hE c5 c10
  have hax : ∀ a : (Σ γ, (σ γ).CoordinateIndex), ∃ (C' : LogCoordinateSystem η₁p) (l' : C'.CoordinateIndex) (α' : SeriesAlgHom k (RatFunc K) Unit),
      C'.IsCoordinateTranslation l' α' ∧ ExtendsFixing (toRatFunc k K) ![RatFunc.X] (α a.1 a.2) α' ∧ IsDeformation α' := fun a =>
    exists_isCoordinateTranslation_extendsFixing hR hGE hAU hU c10 (σ a.1) (hIn.below a.1).1 hd.cen hE.cen a.2 (α a.1 a.2) (hIn.axis a.1 a.2)
  choose σ' l' αK hαax hαext hαm using hax
  have hΨ0 : (0 : RatFunc K) ∉ ({toRatFunc k K p, RatFunc.X} : Finset (RatFunc K)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h0 => hp0 ?_, fun h0 => RatFunc.X_ne_zero h0.symm⟩
    exact (map_eq_zero_iff _ (toRatFunc k K).toRingHom.injective).1 h0.symm
  obtain ⟨s, c, ℓ, hc, hcb, hF⟩ := hVisibleCoordinateCharts _ _ η₁p _ R₁ _ hSet (by rw [htrd]; exact htr) hFB
    {toRatFunc k K p, RatFunc.X} hΨ0 (Σ γ, (σ γ).CoordinateIndex) σ' l' αK cap 2 hαax c1 c4 one_lt_two
  have hDsq : D ≤ D ^ 2 := by nlinarith [hIn.D_ge]
  have hr2 : D ^ 2 * (r * 2) ≤ cap := by rw [hr]; linarith [c6]
  have hvp : η.v p ^ M = t := by rw [ht, toFun_pow_of_mem_ring η (hd.loc.1 hpR) M]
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
      hl ((hGE.invariantRadius_iff (α γ l) (αK ⟨γ, l⟩) isPureTranscendentalExtension_toRatFunc hU.gext (fun a => by rw [Fin.fin_one_eq_zero a]; simpa using c5.le)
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
    obtain ⟨i₁, hi₁, hi₁X, hV₁⟩ := hVarsFactor i v hV
    have hfr : SpansFractionField η₁p.R := by rw [hU.top]; exact spansFractionField_top
    obtain ⟨η₁', hG₁, -⟩ := hGE.ex i₁ (fun b : Fin s => v b.succ) c η₁p hV₁ hfr (fun b => (hc b).1)
    obtain ⟨C0, h0ch, h0den, h0see, h0seev, h0P, h0T, h0ax⟩ := hF K' i₁ (fun b : Fin s => v b.succ) η₁' hV₁ hG₁
    have hqτ : MapsToUnitMultiple (τ.R : Set K) q (p ^ M) :=
      (hR.mon τ).2.2.2.2 q hIn.ball.1 (preservesChart_of_isCoordinateBall hR hDeformationExtensionProperties τ hIn.ball) (p ^ M)
        (MonomialLocalization.isMonomial_pow hR τ hIn.belowτ.2.2.1 M)
    have hqτp : MapsToUnitMultiple (τ.R : Set K) q p :=
      (hR.mon τ).2.2.2.2 q hIn.ball.1 (preservesChart_of_isCoordinateBall hR hDeformationExtensionProperties τ hIn.ball) p hIn.belowτ.2.2.1
    have hsqr : MapsToUnitMultiple (R : Set K) (rescaleSeries (fun _ => p ^ M) (VariableRenaming.rename e q)) p :=
      mapsToUnitMultiple_rescaleSeries_rename e (mapsToUnitMultiple_rescaleSeries hhR (mapsToUnitMultiple_mono hIn.belowτ.1 hqτp))
    have hsqrh : MapsToUnitMultiple (R : Set K) (rescaleSeries (fun _ => p ^ M) (VariableRenaming.rename e q)) (p ^ M) :=
      mapsToUnitMultiple_rescaleSeries_rename e (mapsToUnitMultiple_rescaleSeries hhR (mapsToUnitMultiple_mono hIn.belowτ.1 hqτ))
    have hb := VariableRenaming.isCoordinateBall_rename e hIn.ball
    have hxR : ∀ a, (τ.coord ∘ e.symm) a ∈ R ∧ ((τ.isMonomialIndex ∘ e.symm) a = true → p ^ M / (τ.coord ∘ e.symm) a ∈ R) := by
      intro a
      refine ⟨hIn.belowτ.1 (coord_mem_ring τ _), fun hε => ?_⟩
      simp only [Function.comp_apply] at hε ⊢
      generalize e.symm a = i0 at hε ⊢
      rcases i0 with a' | b'
      · exact pow_div_monomialCoord_mem hR τ hIn.belowτ hM1 a'
      · simp [LogCoordinateSystem.isMonomialIndex] at hε
    have hA := exists_blowup_logCoordinateSystem_preservesChart hB hGE hDeformationExtensionProperties hWeightedBoundProperties hR hBallGaussPointProperties hToricRefinement hChartFromInvariantBlowup hScaledPreservesCoeffs hd.pt hpR hd.p_unit hd.loc hM1
      (fun q hq => hd.keeps q hq) c5 c10 hE.top hE.cen hRA hU.gext hU.top φP (VariableRenaming.rename e q)
      (VariableRenaming.isDeformation_rename e hIn.ball.1) (preservesCoeffs_rescaleSeries_rename e hkq) hsqr (isGaussPointOfBall_rename e hE.push) hφ c hc i v η' R' E hV hG'
      hEf hvE hEform hR'pt hR'sp hcen' (hB0 0 rfl) i₁ hi₁ hi₁X hV₁ η₁' hG₁ C0 h0ch h0den
      (h0see _ (by simp)) (h0see _ (by simp)) h0seev h0P h0T
    obtain ⟨T, jj, C, C1, φ', q', hTf, hTR', hjT, hj0, hpn, hz, hC1, hgenC, hmono, hdenC, ⟨hrr, hxu⟩, hsat, hPC,
      hTC, hkφ, hle01, hmon01, hkept01, hsee, hR'C1, hR'z, hφm, hq'm, hq', hφq', hiR, hη₁'top, hG1'⟩ := hA
    refine ⟨T, jj, C, hTf, hTR', hjT, hj0, hpn, hz, hmono, hPC, hTC, fun γ l α' hα' => ?_⟩
    have hext1 : ExtendsFixing i₁ (fun b : Fin s => v b.succ) (αK ⟨γ, l⟩) α' :=
      extendsFixing_comp isPureTranscendentalExtension_toRatFunc hi₁ (hαext ⟨γ, l⟩) (fun f d => hα'.1 f d)
        (fun a => by rw [Fin.fin_one_eq_zero a]; simp only [Matrix.cons_val_fin_one]; rw [hi₁X]; exact hα'.2 0)
        (fun b => hα'.2 b.succ)
    have h0 := h0ax ⟨γ, l⟩ α' hext1
    have hsα : MapsToUnitMultiple (R : Set K) (rescaleSeries (fun _ => p ^ M) (α γ l)) p :=
      mapsToUnitMultiple_rescaleSeries hhR (mapsToUnitMultiple_mono (hIn.below γ).1 ((hR.mon (σ γ)).2.2.2.2 (α γ l) (hIn.axis γ l).1
        (preservesChart_of_isCoordinateTranslation hR hDeformationExtensionProperties _ (hIn.axis γ l)) p (hIn.below γ).2.2.1))
    have hipu : Desingularization.LogRegularModels.IsUnitIn η'.R (i p) := by
      have hle := hG'.2.1.1
      refine ⟨hle (Algebra.subset_adjoin (Or.inl ⟨p, hd.p_unit.1, rfl⟩)),
        (map_ne_zero_iff _ i.toRingHom.injective).2 hp0, ?_⟩
      rw [← map_inv₀]
      exact hle (Algebra.subset_adjoin (Or.inl ⟨_, hd.p_unit.2.2, rfl⟩))
    have hhη₁ : η₁'.v (i (p ^ M)) = η.v (p ^ M) := by
      rw [← hG1'.1.2]
      exact hE.eq (p ^ M) hhR hh0 (by rw [div_self hh0]; exact R.one_mem)
    have hm0t : m₀ < η.v (p ^ M) := lt_of_lt_of_le c7 (by nlinarith)
    exact preservesCoeffs_and_visible_rescaleSeries_of_specialization hB hR hWeightedBoundProperties hKD hVD hScaledPreservesCoeffs hAN hd.pt hpR hp0 hM1 hm0t c2 hb (preservesCoeffs_rescaleSeries_rename e hkq) hsqrh hxR
      (hIn.axis γ l).1 (hka γ l) hsα hV hG' hEf hvE hEform hR'pt hR'sp (hB0 0 rfl) hipu hcen' hη₁'top
      (fun b => hG₁.2.2.1 b) hhη₁ hC1 hgenC hmono hdenC hrr hxu hsat hkφ hle01 hmon01 hkept01 hsee hR'z hφm hq'm hq'
      hφq' hiR (ℓ ⟨γ, l⟩) α' hα' h0

end Desingularization.SemistableReduction.CubeTranslations
