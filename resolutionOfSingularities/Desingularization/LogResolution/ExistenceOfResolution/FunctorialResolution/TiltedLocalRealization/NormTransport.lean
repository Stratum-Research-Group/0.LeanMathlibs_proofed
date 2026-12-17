import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.LogLiftComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogLiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.SmallRootExponent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.FiniteGeneratorsOfNorm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.BallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.SameUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogLiftAndSncTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.NormTransport
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.lift_comp_tiltMap_eq_comp {O S T : Type u} [CommRing O] [CommRing S] [CommRing T] (g : S →+* T)
    (η : (T ⧸ Ideal.span {((p : ℕ) : T)}) →+* O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p g)) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η).comp g := by
  ext x
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP, Ideal.quotientMap_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.center_distance_self {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u}
    [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist Vp C τ τ = 0 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.sameCenter_refl {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u}
    [CommRing S] (τ : S →+* O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter Vp τ τ := by
  intro s
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.norm_transport_along_common_chart {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J : X.V.IdealSheafData) (D : ℕ) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X J)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (hχ : χ.IsStrictWithColours X L γ)
    (χ₄ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ₄.C)
    (ψq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ₄.S ⧸ Ideal.span {χ₄.C.equation p}))
    (hψq : ψq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Ψ.Φ)
    (hψc : χ₄.c = Spec.map (CommRingCat.ofHom ψq) ≫ χ.c)
    (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L₁ : Fin s → Finset (Fin χ₁.n)) (tb₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ₁.S) (Jb₁ : tb₁.Vb.X.IdealSheafData)
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J D χ₁ L₁ tb₁ Jb₁) (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ₁.C χ₄.C)
    (φq : (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}) →+* (χ₄.S ⧸ Ideal.span {χ₄.C.equation p}))
    (hφq : φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ)
    (hφc : χ₄.c = Spec.map (CommRingCat.ofHom φq) ≫ χ₁.c)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp)
    (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (η : (χ₄.S ⧸ Ideal.span {((p : ℕ) : χ₄.S)}) →+* O) (hη : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ₄.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η))
    (j' : χ.S →+* WittVector p O) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j')
    (hc' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Ψ.Φ)))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' J ^ D = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (tb₁.point (η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ))) Jb₁ := by
  obtain ⟨k, hk, hkc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint Vp χ₄ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η) hη
  obtain ⟨⟨τ₀, hkL⟩, hkD⟩ := hk
  have hkΨ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ (k.comp Ψ.Φ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.isChartUntiltPoint_comp_logLift Vp χ χ₄ Ψ k ⟨⟨τ₀, hkL⟩, hkD⟩
  have hcΨ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C (k.comp Ψ.Φ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Ψ.Φ))) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.lift_comp_tiltMap_eq_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePullsBackAlongLogLift Vp χ.n χ₄.n χ.S χ₄.S hac χ.C χ₄.C Ψ k τ₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η) hkL hkD hkc
  have hkΦ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ (k.comp Φ.Φ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.isChartUntiltPoint_comp_logLift Vp χ₁ χ₄ Φ k ⟨⟨τ₀, hkL⟩, hkD⟩
  have hcΦ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ₁.C (k.comp Φ.Φ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ))) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.lift_comp_tiltMap_eq_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePullsBackAlongLogLift Vp χ₁.n χ₄.n χ₁.S χ₄.S hac χ₁.C χ₄.C Φ k τ₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η) hkL hkD hkc
  have hr : 2 ≤ X.r0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.two_le_rootExponent s X χ L γ hχ O Vp j' hj'
  have hα : ∀ i, χ.C.α i = X.r0 * γ i := hχ.2.2.2.1
  set τ' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Ψ.Φ)) with hτ'
  have hpos : (0 : ℝ) < Vp.v (τ' (∏ l, χ.C.coord l ^ γ l)) := by
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ' ≠ 0 := hc'.1.1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.monomialValue_eq_pow χ.C X.r0 γ hα τ'] at h0
    have h1 : τ' (∏ l, χ.C.coord l ^ γ l) ≠ 0 := fun h => h0 (by rw [h, zero_pow (by omega)])
    have : Vp.v (τ' (∏ l, χ.C.coord l ^ γ l)) ≠ 0 := fun h => h1 (Vp.eq_zero _ h)
    exact_mod_cast pos_iff_ne_zero.2 this
  obtain ⟨hsc, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ball_ascent Vp hac χ X.r0 hr γ hα (k.comp Ψ.Φ) j' hkΨ hj' τ' τ' hcΨ hc'
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.sameCenter_refl Vp τ') (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.center_distance_self]; exact_mod_cast hpos)
  have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ (k.comp Ψ.Φ) J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' J :=
    hJ.2.2 O Vp hac hF1 χ L γ hχ (k.comp Ψ.Φ) j' hkΨ hj' hsc hd
  have hI1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 X.V) χ₄ k χ (k.comp Ψ.Φ) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.image_point_comp_logLift (𝟙 X.V) χ χ₄ Ψ ψq hψq (by rw [Category.comp_id]; exact hψc) k
  have hI2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 X.V) χ₄ k χ₁ (k.comp Φ.Φ) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.image_point_comp_logLift (𝟙 X.V) χ₁ χ₄ Φ φq hφq (by rw [Category.comp_id]; exact hφc) k
  have hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ χ₁ (k.comp Ψ.Φ) (k.comp Φ.Φ) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm _ _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_of_imagePoint_id hI1))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_of_imagePoint_id hI2)
  have hci : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ (k.comp Ψ.Φ) J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₁ (k.comp Φ.Φ) J :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p X.V J O Vp χ χ₁ _ _ hkΨ hkΦ hS
  rw [← hb, hci, hT.2.2 O Vp hac hF1 (k.comp Φ.Φ) (η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) hkΦ hcΦ]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.NormTransport
