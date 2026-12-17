import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.IdentityChartPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ClosedPointValuation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.FiniteTypeLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.LocalIntegralClosureTest
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationNormOfPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.TiltNormConditions
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UncountablePerfectValuation
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.SpecIdealSheafComap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationCriterion
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.idealNormAt_eq_valuationNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {X : Scheme.{u}} (U : X.affineOpens) (φ : Γ(X, U) →+* O)
    (w : Valuation Γ(X, U) ℝ≥0) (hw : ∀ a, w a ≤ 1) (hφ : ∀ a, Vp.v (φ a) = w a) (J : X.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec) J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm w (J.ideal U) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt
  rw [Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.comap_fromSpec_eq_specIdealSheaf J U.2,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.comap_specIdealSheaf_specMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm_map φ w hw Vp.v Vp.le_one hφ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.fromSpec_comp_base_apply {X : Scheme.{u}} (U : X.affineOpens) (φ : Γ(X, U) →+* O) (x : Spec (CommRingCat.of O)) :
    (Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec).base x = U.2.fromSpec.base (PrimeSpectrum.comap φ x) := by
  rfl

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.tilt_valuation_criterion_of_local_test {p : ℕ} [Fact p.Prime] (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.LocalValuativeIntegralClosureTest.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.IdealsEqOfTiltNormsEq.{u} p := by
  intro R I I' hI hI' ζ Z hZc hZn H
  obtain ⟨O, _, _, _, Vp, hAC, hF1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.existsUncountablePerfectValuation.{u} p
  obtain ⟨W, hW, hζW, -⟩ := exists_isAffineOpen_mem_and_subset (x := ζ) (U := ⊤) trivial
  let U : R.X.affineOpens := ⟨W, hW⟩
  let P : PrimeSpectrum Γ(R.X, U) := hW.primeIdealOf ⟨ζ, hζW⟩
  have hζ : U.2.fromSpec.base P = ζ := hW.fromSpec_primeIdealOf _
  have hfg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.IsFiniteTypeOverZMod p Γ(R.X, U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.isFiniteTypeOverZMod_sections R U
  have : IsNoetherianRing Γ(R.X, U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.isNoetherianRing_of_isFiniteTypeOverZMod hfg
  have : IsReduced Γ(R.X, U) := by have := R.reduced; infer_instance
  have key : ∀ w : Valuation Γ(R.X, U) ℝ≥0, (∀ a, w a ≤ 1) → w.supp ∈ minimalPrimes Γ(R.X, U) →
      (∀ a, w a < 1 ↔ a ∈ P.asIdeal) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm w (I.ideal U) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm w (I'.ideal U) := by
    intro w hw hmin hc
    obtain ⟨φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.exists_ringHom_valuation_eq Vp hF1 hfg w hw
    have hcl : ∀ x : Spec (CommRingCat.of O), IsClosed ({x} : Set (Spec (CommRingCat.of O))) →
        (Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec).base x = ζ := by
      intro x hx
      erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.fromSpec_comp_base_apply U φ x, ← hζ]
      refine congrArg _ (PrimeSpectrum.ext (Ideal.ext fun a => ?_))
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.mem_closedPoint_iff_valuation_lt_one Vp x hx (φ a)).trans (by rw [hφ, hc])
    have hgen : ∃ x, (Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec).base x ∉ Z := by
      refine ⟨⟨⊥, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.bot_isPrime_of_perfectCompleteValuation Vp⟩, ?_⟩
      erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.fromSpec_comp_base_apply U φ]
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.fromSpec_minimal_not_mem_of_isNowhereDense U _ ?_ Z hZc hZn
      convert hmin using 1
      ext a
      change φ a ∈ (⊥ : Ideal O) ↔ _
      rw [Ideal.mem_bot, Valuation.mem_supp_iff, ← hφ]
      exact ⟨fun h => by rw [h, map_zero], Vp.eq_zero _⟩
    have h := H O Vp hAC hF1 _ hcl hgen
    rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.idealNormAt_eq_valuationNorm Vp U φ w hw hφ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.idealNormAt_eq_valuationNorm Vp U φ w hw hφ] at h
  have h1 := hL Γ(R.X, U) hfg (I.ideal U) (I'.ideal U) (hI' U) P.asIdeal P.2
    (fun w hw hmin hc => (key w hw hmin hc).le)
  have h2 := hL Γ(R.X, U) hfg (I'.ideal U) (I.ideal U) (hI U) P.asIdeal P.2
    (fun w hw hmin hc => (key w hw hmin hc).ge)
  obtain ⟨s, hs, hs'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.exists_uniform_multiplier (IsNoetherian.noetherian _) h1
  obtain ⟨t, ht, ht'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.exists_uniform_multiplier (IsNoetherian.noetherian _) h2
  refine ⟨R.X.basicOpen (s * t), ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ideal_eq_of_le_basicOpen I I' U (s * t) ?_ ?_⟩
  · rw [← hζ]
    show P ∈ U.2.fromSpec ⁻¹ᵁ R.X.basicOpen (s * t)
    rw [U.2.fromSpec_preimage_basicOpen]
    exact P.2.mul_notMem hs ht
  · intro a ha
    rw [mul_comm s t, mul_assoc]
    exact (I'.ideal U).mul_mem_left _ (hs' a ha)
  · intro a ha
    rw [mul_assoc]
    exact (I.ideal U).mul_mem_left _ (ht' a ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.tilt_valuation_criterion (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.IdealsEqOfTiltNormsEq.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.tilt_valuation_criterion_of_local_test (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.local_valuative_integral_closure_test p)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationCriterion
