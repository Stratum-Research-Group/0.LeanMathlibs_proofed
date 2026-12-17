import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NormBoundConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.MaximalValuationImage
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.QuotientEvaluation
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →+* WittVector p O)
    (Φ : MvPowerSeries (Fin n) (WittVector p O)) :
    (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}) →+* (WittVector p O ⧸ Ideal.span {ψ Φ}) :=
  Ideal.quotientMap _ ψ (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_comap.2 (Ideal.subset_span rfl))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval_mk {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →+* WittVector p O)
    (Φ F : MvPowerSeries (Fin n) (WittVector p O)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval ψ Φ (Ideal.Quotient.mk _ F) = Ideal.Quotient.mk _ (ψ F) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.norm_eq_sSup_image (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Y : Scheme.{u}} (K : Y.IdealSheafData) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p)
    (I : Ideal (χ.S ⧸ Ideal.span {χ.C.equation p})) (hI : K.comap χ.c = _root_.Desingularization.Blowup.specIdealSheaf I) (j : χ.S →+* WittVector p O)
    (ξ : WittVector p O) (h1 : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ})
    (η : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {ξ}))
    (h2 : ∀ s, Ideal.Quotient.mk (Ideal.span {ξ}) (j s) = η (Ideal.Quotient.mk _ s)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j K = sSup ((fun y => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ y : ℝ)) '' ((I.map η : Ideal _) : Set _)) := by
  have e : (Ideal.quotEquivOfEq h1).toRingHom.comp (Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))) = η := by
    apply Ideal.Quotient.ringHom_ext
    ext s
    simp only [RingHom.comp_apply, Ideal.quotientMap_mk]
    rw [← h2 s]
    exact Ideal.quotEquivOfEq_mk h1 (j s)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ideal_norm_eq_sSup Vp K χ j I hI ξ h1 (Ideal.quotEquivOfEq h1).toRingHom (fun w => Ideal.quotEquivOfEq_mk h1 w), e]

end

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.norm_le_of_ball_points (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O)) {Y : Scheme.{u}}
    (K : Y.IdealSheafData) (χz : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p)
    (φ : (χz.S ⧸ Ideal.span {χz.C.equation p}) →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}))
    (hfg : ∀ I : Ideal (χz.S ⧸ Ideal.span {χz.C.equation p}), I.FG)
    (jP : χz.S →+* WittVector p O)
    (hP1 : Ideal.span {jP (χz.C.equation p)} = Ideal.span {MvPowerSeries.constantCoeff Φ})
    (hP2 : ∀ s, Ideal.Quotient.mk _ (jP s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval MvPowerSeries.constantCoeff Φ (φ (Ideal.Quotient.mk _ s)))
    (hQ : ∀ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ → ∃ jQ : χz.S →+* WittVector p O, Ideal.span {jQ (χz.C.equation p)} = Ideal.span {ψ Φ} ∧
        (∀ s, Ideal.Quotient.mk _ (jQ s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval ψ.toRingHom Φ (φ (Ideal.Quotient.mk _ s))) ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χz jQ K ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χz jP K) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NormBound Vp Φ (MvPowerSeries.constantCoeff Φ) (Spec.map (CommRingCat.ofHom φ) ≫ χz.c) K := by
  obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (K.comap χz.c)
  have hl : K.comap (Spec.map (CommRingCat.ofHom φ) ≫ χz.c) = _root_.Desingularization.Blowup.specIdealSheaf (I.map φ) := by
    rw [Scheme.IdealSheafData.comap_comp, hI, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap]
  have hInK : ∀ F, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.MemPulledIdeal Φ (Spec.map (CommRingCat.ofHom φ) ≫ χz.c) K F ↔ Ideal.Quotient.mk _ F ∈ I.map φ := by
    intro F
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.MemPulledIdeal
    rw [hl]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.mem_specIdealSheaf_top_iff _ _
  intro F hF ε ψ hψ
  rw [hInK] at hF
  obtain ⟨jQ, hQ1, hQ2, hQ3⟩ := hQ ε ψ hψ
  have hbdd : ∀ (ξ : WittVector p O) (S : Set (WittVector p O ⧸ Ideal.span {ξ})),
      BddAbove ((fun y => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ y : ℝ)) '' S) :=
    fun ξ S => ⟨1, by rintro _ ⟨y, _, rfl⟩; exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_le_one Vp ξ y⟩
  have hQv : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ Φ) (ψ F) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χz jQ K := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.norm_eq_sSup_image Vp K χz I hI jQ (ψ Φ) hQ1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval ψ.toRingHom Φ).comp φ) hQ2, ← Ideal.map_map]
    refine le_csSup (hbdd _ _) ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval ψ.toRingHom Φ (Ideal.Quotient.mk _ F), Ideal.mem_map_of_mem _ hF, ?_⟩
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (ψ Φ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval ψ.toRingHom Φ (Ideal.Quotient.mk _ F)) : ℝ) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval_mk]
    exact congrArg (fun x : NNReal => (x : ℝ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk Vp (ψ Φ) (ψ F))
  have hPeq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.norm_eq_sSup_image Vp K χz I hI jP _ hP1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval MvPowerSeries.constantCoeff Φ).comp φ) hP2
  obtain ⟨g, hg, hmax⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.exists_max_valuation_image (fun y => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (MvPowerSeries.constantCoeff Φ) y : ℝ))
    (fun a b => by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_add_le Vp _ a b) (fun a b => by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mul_le Vp _ a b)
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval MvPowerSeries.constantCoeff Φ).comp φ) I (hfg I)
  obtain ⟨F', hF'⟩ := Ideal.Quotient.mk_surjective (φ g)
  refine ⟨F', (hInK F').2 (hF' ▸ Ideal.mem_map_of_mem _ hg), ?_⟩
  have hPv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χz jP K ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (MvPowerSeries.constantCoeff Φ) (MvPowerSeries.constantCoeff F') : ℝ) := by
    rw [hPeq]
    refine csSup_le ⟨_, 0, zero_mem _, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    refine (hmax y hy).trans (le_of_eq ?_)
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, RingHom.comp_apply, ← hF', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval_mk]
  exact_mod_cast hQv.trans (hQ3.trans hPv)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.QuotientEvaluation
