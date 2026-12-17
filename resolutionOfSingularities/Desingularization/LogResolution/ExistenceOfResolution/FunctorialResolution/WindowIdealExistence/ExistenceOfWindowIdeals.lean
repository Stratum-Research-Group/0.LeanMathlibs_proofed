import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)}
    {γ : Fin χ.n → ℕ} (h : χ.IsStrictWithColours X L γ) : χ.IsStrict X.π X.B :=
  ⟨h.2.2.2.2.1, fun n => ⟨L n, (h.2.2.2.2.2.2.2 n).1, (h.2.2.2.2.2.2.2 n).2⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.exists_corresponding_tilt_point {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) :
    ∃ τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) := by
  obtain ⟨⟨τ₀, hL⟩, hd⟩ := hj
  have hsh := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed Vp hAC
  choose σ hσ using fun i => hsh _ hd (j (χ.C.coord i))
  obtain ⟨τ, -, hc, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondenceExists Vp χ.n χ.S hAC χ.C j τ₀ σ hL hd hσ
  have hp : ∀ a ∈ Ideal.span {((p : ℕ) : χ.S)}, τ a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [map_mul, map_natCast, CharP.cast_eq_zero]
  refine ⟨Ideal.Quotient.lift _ τ hp, ?_⟩
  have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (Ideal.Quotient.lift _ τ hp) = τ :=
    RingHom.ext fun a => Ideal.Quotient.lift_mk (Ideal.span {((p : ℕ) : χ.S)}) τ hp
  rw [heq]
  exact hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.tower_gauge_eq_of_samePoint (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.CenterNormChartIndependent.{u} p) {s : ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants)
    {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {J : X.V.IdealSheafData} (hD : 0 < Θ.D) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X J)
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp)
    (hS1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L₁ : Fin s → Finset (Fin χ₁.n)} {γ₁ : Fin χ₁.n → ℕ} (h₁ : χ₁.IsStrictWithColours X L₁ γ₁)
    {tb₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ₁.S} {Jb₁ : tb₁.Vb.X.IdealSheafData} (ht₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J Θ.D χ₁ L₁ tb₁ Jb₁)
    {χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L₂ : Fin s → Finset (Fin χ₂.n)} {γ₂ : Fin χ₂.n → ℕ} (h₂ : χ₂.IsStrictWithColours X L₂ γ₂)
    {tb₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ₂.S} {Jb₂ : tb₂.Vb.X.IdealSheafData} (ht₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J Θ.D χ₂ L₂ tb₂ Jb₂)
    {j₁ : χ₁.S →+* WittVector p O} {j₂ : χ₂.S →+* WittVector p O}
    {τb₁ : (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)}) →+* O} {τb₂ : (χ₂.S ⧸ Ideal.span {((p : ℕ) : χ₂.S)}) →+* O}
    (hj₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁) (hj₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂) (hsame : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂)
    (hc₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ₁.C j₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb₁)) (hc₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ₂.C j₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb₂)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltWindowNorm T Θ χ₁.C L₁ tb₁ Jb₁ Vp (tb₁.point τb₁) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltWindowNorm T Θ χ₂.C L₂ tb₂ Jb₂ Vp (tb₂.point τb₂) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltWindowNorm
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hC s T hT X J Θ.D hD hJ O Vp hAC hS1 χ₁ L₁ γ₁ h₁ tb₁ Jb₁ ht₁ χ₂ L₂ γ₂ h₂ tb₂ Jb₂ ht₂ j₁ j₂ τb₁ τb₂
    hj₁ hj₂ hsame hc₁ hc₂ i]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.window_ideal_exists_of (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.GlueIntegrallyClosedIdealsOnCharts.{u} p) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltIdealNormChartIndependent.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.CenterNormChartIndependent.{u} p) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.UntiltPointsRelocate.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealExists.{u} p := by
  intro s T hT Θ X J hJ hA
  obtain ⟨hD, -, hA⟩ := hA
  choose χ L γ hst hoi hz tb Jb h using hA
  choose KC hKC hKCs hKCn using fun z hz => (h z hz).2.2.2.2.2.2
  obtain ⟨K', hK'i, hK's, hK'n⟩ := hG X.V X.str X.π X.B X.crs (fun z => χ z.1 z.2) (fun z => KC z.1 z.2)
    (fun z => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL (hst z.1 z.2), hoi z.1 z.2, hz z.1 z.2, hKC z.1 z.2, hKCs z.1 z.2⟩)
    (by
      intro O _ _ _ Vp hAC hS1 z₁ z₂ j₁ j₂ hj₁ hj₂ hsame
      obtain ⟨τ₁, hτ₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.exists_corresponding_tilt_point Vp hAC _ j₁ hj₁
      obtain ⟨τ₂, hτ₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.exists_corresponding_tilt_point Vp hAC _ j₂ hj₂
      rw [hKCn z₁.1 z₁.2 O Vp hAC hS1 j₁ τ₁ hj₁ hτ₁, hKCn z₂.1 z₂.2 O Vp hAC hS1 j₂ τ₂ hj₂ hτ₂,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.tower_gauge_eq_of_samePoint hC hT Θ hD hJ Vp hAC hS1 (hst z₁.1 z₁.2) (h z₁.1 z₁.2).1 (hst z₂.1 z₂.2) (h z₂.1 z₂.2).1
          hj₁ hj₂ hsame hτ₁ hτ₂])
  refine ⟨K', hK'i, hK's, ?_⟩
  intro O _ _ _ Vp hAC hS1 χ₀ L₀ γ₀ h₀ tb₀ Jb₀ ht₀ j τb hj hc
  obtain ⟨z, hzs, hzR⟩ := hR s X O Vp hAC hS1 χ₀ L₀ γ₀ h₀ j hj
  obtain ⟨j', hj', hsame⟩ := hzR (χ z hzs) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL (hst z hzs)) (hoi z hzs) (hz z hzs)
  obtain ⟨τ', hτ'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.exists_corresponding_tilt_point Vp hAC _ j' hj'
  rw [hI X.V K' O Vp χ₀ (χ z hzs) j j' hj hj' hsame, hK'n O Vp hAC hS1 ⟨z, hzs⟩ j' hj',
    hKCn z hzs O Vp hAC hS1 j' τ' hj' hτ',
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.tower_gauge_eq_of_samePoint hC hT Θ hD hJ Vp hAC hS1 h₀ ht₀ (hst z hzs) (h z hzs).1 hj hj' hsame hc hτ']

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
