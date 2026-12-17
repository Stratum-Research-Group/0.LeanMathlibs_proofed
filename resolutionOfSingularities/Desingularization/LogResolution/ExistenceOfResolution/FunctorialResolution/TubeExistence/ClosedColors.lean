import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.ExistenceOfCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.LocalNormalCrossings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.BoundarySubsets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.ClosedCover
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterComparisonAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ClosedColors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.exists_closed_point {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) :
    ∃ x : Spec (CommRingCat.of O), IsClosed ({x} : Set (Spec (CommRingCat.of O))) := by
  have : Nontrivial O := ⟨⟨0, 1, fun h => by
    have := congrArg Vp.v h
    simp at this⟩⟩
  obtain ⟨M, hM⟩ := Ideal.exists_maximal O
  exact ⟨(⟨M, hM.isPrime⟩ : PrimeSpectrum O), (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hM⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.chartColor_eq_tubeColor {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p)
    (L : Fin s → Finset (Fin χ.n)) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) {W : Scheme.{u}} (ν : W ⟶ X.V)
    (m : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.chartColor T Θ X χ L tb Jb ν m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeColor T Θ χ L tb Jb ν m := by
  ext w
  constructor
  · rintro ⟨O, i1, i2, i3, Vp, hAC, hF1, j, τb, hj, hc, hw, ρ', hρ, hB⟩
    obtain ⟨x₀, hx₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.exists_closed_point Vp
    refine ⟨ρ'.base x₀, ⟨O, i1, i2, i3, Vp, hAC, hF1, j, τb, hj, hc, hw, ρ', hρ, fun x hx => ?_⟩, hB x₀ hx₀⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.closed_point_unique Vp x₀ x hx₀ hx]
  · rintro ⟨y, ⟨O, i1, i2, i3, Vp, hAC, hF1, j, τb, hj, hc, hw, ρ', hρ, hy⟩, hyB⟩
    exact ⟨O, i1, i2, i3, Vp, hAC, hF1, j, τb, hj, hc, hw, ρ', hρ, fun x hx => (hy x hx).symm ▸ hyB⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.chartColorsLocallySnc_of (hTR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesTransferSnc.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.ChartColorsLocallySnc.{u} p := by
  intro s T hT Θ X J K hJ hA hK W ν hν χ L γ hL hO tb Jb hC w hw hwC
  have h := hTR s T Θ X J K W ν χ L γ tb Jb ⟨hT, hJ, hA, hK, hν, hL, hO, hC⟩ w hw hwC
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.isSimpleNormalCrossingAt_congr h (fun n x' _ => ?_)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.chartColor_eq_tubeColor]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.windowIdealPowerValuativelyPrincipal_of (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.BoundaryPrincipalOnTubes.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.WindowIdealPowerValuativelyPrincipal.{u} p := by
  intro s T hT Θ X J K hJ hA hK W ν hν w hw
  have hz : ν.base w ∈ (X.π.support : Set X.V) := by
    rw [Scheme.IdealSheafData.support_comap] at hw
    exact hw
  obtain ⟨χ, L, γ, hL, hO, ⟨x, hx⟩, tb, Jb, hC⟩ := hA.2.2 _ hz
  exact hP s T Θ X J K W ν χ L γ tb Jb ⟨hT, hJ, hA, hK, hν, hL, hO, hC⟩ w hw ⟨x, hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.isClosed_of_locally_closed_trace {Y : Type*} [TopologicalSpace Y] (A Z : Set Y) (hZ : IsClosed Z) (hAZ : A ⊆ Z)
    (h : ∀ z ∈ Z, ∃ U : Set Y, IsOpen U ∧ z ∈ U ∧ ∃ F : Set Y, IsClosed F ∧ U ∩ F = U ∩ A) : IsClosed A := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨U, hU, hxU, F, hF, hUF⟩ := h x (closure_minimal hAZ hZ hx)
  have h1 : x ∈ closure (U ∩ A) := hU.inter_closure ⟨hxU, hx⟩
  rw [← hUF] at h1
  have h2 : x ∈ F := closure_minimal Set.inter_subset_right hF h1
  have h3 : x ∈ U ∩ A := hUF ▸ ⟨hxU, h2⟩
  exact h3.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.mem_boundary_and_chart_of_tubeRelation {s : ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p}
    {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ} (hL : χ.IsStrictWithColours X L γ) {tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S}
    {Jb : tb.Vb.X.IdealSheafData} {W : Scheme.{u}} {ν : W ⟶ X.V} {w : W} {y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelation T Θ χ L tb Jb ν w y) :
    w ∈ ((X.π.comap ν).support : Set W) ∧ ν.base w ∈ Set.range χ.c.base := by
  obtain ⟨O, _, _, _, Vp, -, -, j, τb, hj, -, ⟨P', hP', hcl⟩, -⟩ := h
  obtain ⟨x, hx, hxz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ X.π X.B (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL hL) j hj
  have hw' := hcl x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.isClosed_singleton_of_forall_specializes hx)
  have he : ν.base w = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base x := by
    rw [← hw', ← Scheme.Hom.comp_apply, hP']
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.support_comap]
    show ν.base w ∈ (X.π.support : Set X.V)
    rw [he]
    exact hxz
  · rw [he]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.chartColorClosed_of (hTop : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TopologicalTubeLemma.{u}) (hSt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TowerStagesNoetherianClosed.{u} p) (hTu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesPreserveSpecialization.{u} p)
    (hEW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverBase.{u} p) (hEY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverTower.{u} p) {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants)
    (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u}) (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p)
    (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData)
    (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb) (m : ℕ) :
    ∃ F : Set W, IsClosed F ∧ ν.base ⁻¹' Set.range χ.c.base ∩ F =
      ν.base ⁻¹' Set.range χ.c.base ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.chartColor T Θ X χ L tb Jb ν m := by
  have hS := hSt s T H.1 tb.Vb (tb.colour χ.C L) Jb H.2.2.2.2.2.2.2.2.1 Θ.m
  have : TopologicalSpace.NoetherianSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) := hS.1
  have hU : (⋃ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb m) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb).base ⁻¹' (⋃ m, tb.colour χ.C L m) :=
    H.2.2.2.2.2.2.2.2.2.2.1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.chartColor_eq_tubeColor]
  exact hTop W (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (ν.base ⁻¹' Set.range χ.c.base) ((X.π.comap ν).support : Set W)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelation T Θ χ L tb Jb ν) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb).base ⁻¹' (⋃ m, tb.colour χ.C L m)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb m)
    (X.π.comap ν).support.isClosed (hS.2 m) (fun y hy => hU ▸ Set.mem_iUnion.2 ⟨m, hy⟩)
    (hTu s T Θ X J K W ν χ L γ tb Jb H) (fun x hx => hEW s T Θ X J K W ν χ L γ tb Jb H x hx.2 hx.1)
    (fun y hy => hEY s T Θ X J K W ν χ L γ tb Jb H y hy) (fun x y h => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.mem_boundary_and_chart_of_tubeRelation H.2.2.2.2.2.1 h).1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.windowColorsClosed_of (hTop : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TopologicalTubeLemma.{u}) (hSt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TowerStagesNoetherianClosed.{u} p) (hTu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesPreserveSpecialization.{u} p)
    (hEW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverBase.{u} p) (hEY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverTower.{u} p) (hInd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.WindowColorsAgreeWithChartColors.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.WindowColorsClosed.{u} p := by
  intro s T hT Θ X J K hJ hA hK W ν hν m
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.isClosed_of_locally_closed_trace _ _ (X.π.comap ν).support.isClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.windowColor_subset_boundary T Θ X J ν m) ?_
  intro z hz
  have hz' : ν.base z ∈ (X.π.support : Set X.V) := by
    rw [Scheme.IdealSheafData.support_comap] at hz
    exact hz
  obtain ⟨χ, L, γ, hL, hO, hzC, tb, Jb, hC⟩ := hA.2.2 _ hz'
  have H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb := ⟨hT, hJ, hA, hK, hν, hL, hO, hC⟩
  have := hO
  refine ⟨ν.base ⁻¹' Set.range χ.c.base, χ.c.isOpenEmbedding.isOpen_range.preimage ν.continuous, hzC, ?_⟩
  obtain ⟨F, hF, hUF⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.chartColorClosed_of hTop hSt hTu hEW hEY T Θ X J K W ν χ L γ tb Jb H m
  refine ⟨F, hF, hUF.trans ?_⟩
  ext x
  refine ⟨fun ⟨hx, hc⟩ => ⟨hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.chartColor_subset T Θ X J χ L γ hL tb Jb hC.1 ν m hc⟩, fun ⟨hx, hw⟩ => ⟨hx, ?_⟩⟩
  exact hInd s T hT Θ X J K hJ hA hK W ν hν χ L γ hL hO tb Jb hC x hx m hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubesPreserveSpecializationPointwise_of_chartModel (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsChartModel.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesPreserveSpecializationPointwise.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb H O _ _ _ Vp hAC hF1 w₁ w₂ y₁ y₂ h₁ h₂
  have hm₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.mem_boundary_and_chart_of_tubeRelation (T := T) (Θ := Θ) H.2.2.2.2.2.1 (y := y₁) ⟨O, _, _, _, Vp, hAC, hF1, h₁⟩
  have hZC : ∃ x ∈ (X.π.support : Set X.V), x ∈ Set.range χ.c.base := by
    refine ⟨ν.base w₁, ?_, hm₁.2⟩
    have := hm₁.1
    rw [Scheme.IdealSheafData.support_comap] at this
    exact this
  obtain ⟨Kf, _, _, _, Kbf, _, _, _, jj, F, Fb, red, D, Tf, Tbf, ptW, ptY, -, -, -, hC, hCF, hCb, hCbF, hred, hπ, hπb,
    -, -, -, -, hoW, hoY, hO⟩ := hM s T Θ X J K W ν χ L γ tb Jb H hZC
  obtain ⟨i1, i2, hRC, hMP, hD⟩ := hO O Vp hAC hF1
  obtain ⟨P₁, τ₁, hc₁, hu₁, ht₁⟩ := hD w₁ y₁ h₁
  obtain ⟨P₂, τ₂, hc₂, hu₂, ht₂⟩ := hD w₂ y₂ h₂
  have hw₁ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.mem_boundary_and_chart_of_tubeRelation (T := T) (Θ := Θ) H.2.2.2.2.2.1 (y := y₁) ⟨O, _, _, _, Vp, hAC, hF1, h₁⟩).2
  have hw₂ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.mem_boundary_and_chart_of_tubeRelation (T := T) (Θ := Θ) H.2.2.2.2.2.1 (y := y₂) ⟨O, _, _, _, Vp, hAC, hF1, h₂⟩).2
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.centerLeIffTiltCenterLe_intLocalizationAtPrime Vp hF1 hAC Kf Kbf jj F Fb red D Tf Tbf hC hCF hCb hCbF hred hRC hπ hπb hMP
    P₁ P₂ τ₁ τ₂ (ptW w₁) (ptW w₂) (ptY y₁) (ptY y₂) hc₁ hc₂ hu₁ hu₂ ht₁ ht₂
  rw [hoW w₁ w₂ hw₁ hw₂, hoY, key]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubesPreserveSpecialization_of (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesPreserveSpecializationPointwise.{u} p) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.PerfectValuationAmalgamation.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelationExtends.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesPreserveSpecialization.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb H w₁ w₂ y₁ y₂ ⟨O₁, _, _, _, V₁, hac₁, hf₁, h₁⟩ ⟨O₂, _, _, _, V₂, hac₂, hf₂, h₂⟩
  obtain ⟨O₃, _, _, _, V₃, hac₃, hf₃, f₁, f₂, hv₁, hv₂⟩ := hA O₁ V₁ O₂ V₂ hac₁ hf₁ hac₂ hf₂
  exact hO s T Θ X J K W ν χ L γ tb Jb H O₃ V₃ hac₃ hf₃ w₁ w₂ y₁ y₂
    (hE s T Θ X J K W ν χ L γ tb Jb H O₁ V₁ O₃ V₃ f₁ hv₁ w₁ y₁ h₁)
    (hE s T Θ X J K W ν χ L γ tb Jb H O₂ V₂ O₃ V₃ f₂ hv₂ w₂ y₂ h₂)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubesTransferSnc_of (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesTransferRegularCoordinates.{u} p) (hTu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesPreserveSpecialization.{u} p) (hEW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverBase.{u} p)
    (hEA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverBaseAt.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesTransferSnc.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb H w hw hwC
  have := H.2.2.2.2.2.2.1
  have hopen : IsOpen (Set.range χ.c.base) := χ.c.isOpenEmbedding.isOpen_range
  obtain ⟨y, O, _, _, _, Vp, hAC, hF1, hy⟩ := hEW s T Θ X J K W ν χ L γ tb Jb H w hw hwC
  have hyR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelation T Θ χ L tb Jb ν w y := ⟨O, _, _, _, Vp, hAC, hF1, hy⟩
  obtain ⟨hreg, m, z, r, κ, b, hspan, hdim, hκ, hZ, ⟨ι, hι, hcol⟩, hunit⟩ :=
    hN s T Θ X J K W ν χ L γ tb Jb H O Vp hAC hF1 w y hy
  have hTub := hTu s T Θ X J K W ν χ L γ tb Jb H
  have huniq : ∀ (x' : W) (y₁ y₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelation T Θ χ L tb Jb ν x' y₁ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelation T Θ χ L tb Jb ν x' y₂ → y₁ = y₂ := fun x' y₁ y₂ h₁ h₂ =>
    ((hTub x' x' y₁ y₂ h₁ h₂).1 specializes_rfl).antisymm ((hTub x' x' y₂ y₁ h₂ h₁).1 specializes_rfl) |>.eq
  have hyn : ∀ n : {n : Fin Θ.s' // w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeColor T Θ χ L tb Jb ν (n : ℕ)}, y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb (n.1 : ℕ) := by
    intro n
    obtain ⟨y₀, h₀, hB⟩ := n.2
    rw [← huniq w y₀ y h₀ hyR]
    exact hB
  refine ⟨hreg, m, z, hspan, hdim, fun n => κ (ι ⟨(n.1 : ℕ), hyn n⟩), ?_, ?_⟩
  · intro n₁ n₂ h
    have h2 := hι (hκ h)
    have h3 : ((n₁.1 : ℕ)) = ((n₂.1 : ℕ)) := congrArg Subtype.val h2
    exact Subtype.ext (Fin.ext h3)
  · intro n x' hx'
    constructor
    · rintro ⟨y'', hy'', hB⟩
      have hx'Z := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.mem_boundary_and_chart_of_tubeRelation H.2.2.2.2.2.1 hy'').1
      have hx'C : ν.base x' ∈ Set.range χ.c.base := (hx'.map ν.continuous).mem_open hopen hwC
      obtain ⟨y', hy'⟩ := hEA s T Θ X J K W ν χ L γ tb Jb H O Vp hAC hF1 x' hx'Z hx'C
      have hy'R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelation T Θ χ L tb Jb ν x' y' := ⟨O, _, _, _, Vp, hAC, hF1, hy'⟩
      have he : y'' = y' := huniq x' y'' y' hy'' hy'R
      have hyA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelationAt Vp T Θ χ L tb Jb ν x' y'' := he.symm ▸ hy'
      have h' : y'' ⤳ y := (hTub x' w y'' y hy'' hyR).1 hx'
      have hb := (hcol ⟨(n.1 : ℕ), hyn n⟩ y'' h').1 hB
      exact fun hu => hb ((hunit _ x' hx' y'' h' hyA).1 hu)
    · intro hnu
      have hx'Z := hZ _ x' hx' hnu
      have hx'C : ν.base x' ∈ Set.range χ.c.base := (hx'.map ν.continuous).mem_open hopen hwC
      obtain ⟨y', hy'⟩ := hEA s T Θ X J K W ν χ L γ tb Jb H O Vp hAC hF1 x' hx'Z hx'C
      have hy'R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelation T Θ χ L tb Jb ν x' y' := ⟨O, _, _, _, Vp, hAC, hF1, hy'⟩
      have h' : y' ⤳ y := (hTub x' w y' y hy'R hyR).1 hx'
      exact ⟨y', hy'R, (hcol ⟨(n.1 : ℕ), hyn n⟩ y' h').2 (fun hb => hnu ((hunit _ x' hx' y' h' hy').2 hb))⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.boundaryPrincipalOnTubes_of (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.BoundaryPrincipalOnCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.BoundaryPrincipalOnTubes.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb H w hw hwC
  obtain ⟨d, U, g, hd, hwU, hg, heq⟩ := hP s T Θ X J K W ν χ L γ tb Jb H w hw hwC
  exact ⟨d, U, g, hd, hwU, hg, fun R _ _ _ φ => by rw [heq]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.topological_tube_lemma : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TopologicalTubeLemma.{u} := by
  intro X Y _ _ _ _ U Z Rel D B hZ hB hBD hsp hX hY hRZ
  obtain ⟨S, hS, hScl, hSirr, hSU⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hB
  have key : ∀ t ∈ S, ∃ x ∈ U, ∃ η, Rel x η ∧ IsGenericPoint η t := by
    intro t ht
    obtain ⟨η, hη⟩ := QuasiSober.sober (hSirr t ht) (hScl t ht)
    have hηB : η ∈ B := hSU ▸ Set.mem_sUnion.2 ⟨t, ht, hη.mem⟩
    obtain ⟨x, hxU, hx⟩ := hY η (hBD hηB)
    exact ⟨x, hxU, η, hx, hη⟩
  choose x hxU η hR hη using key
  refine ⟨⋃ t : S, closure {x t.1 t.2}, (haveI := hS.to_subtype; isClosed_iUnion_of_finite (fun _ => isClosed_closure)), ?_⟩
  ext a
  constructor
  · rintro ⟨haU, ha⟩
    simp only [Set.mem_iUnion] at ha
    obtain ⟨⟨t, ht⟩, hat⟩ := ha
    have hs : x t ht ⤳ a := specializes_iff_mem_closure.2 hat
    have haZ : a ∈ Z := hs.mem_closed hZ (hRZ _ _ (hR t ht))
    obtain ⟨y, hy⟩ := hX a ⟨haU, haZ⟩
    have := (hsp _ _ _ _ (hR t ht) hy).1 hs
    exact ⟨haU, y, hy, this.mem_closed hB (hSU ▸ Set.mem_sUnion.2 ⟨t, ht, (hη t ht).mem⟩)⟩
  · rintro ⟨haU, y, hy, hyB⟩
    obtain ⟨t, ht, hyt⟩ := Set.mem_sUnion.1 (hSU ▸ hyB)
    refine ⟨haU, ?_⟩
    simp only [Set.mem_iUnion]
    exact ⟨⟨t, ht⟩, specializes_iff_mem_closure.1 ((hsp _ _ _ _ (hR t ht) hy).2 ((hη t ht).specializes hyt))⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.semiF1_of_isometry {O₁ O₃ : Type u} [CommRing O₁] [CharP O₁ p] [PerfectRing O₁ p] (V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁)
    [CommRing O₃] [CharP O₃ p] [PerfectRing O₃ p] (V₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₃) (f : O₁ →+* O₃) (hf : ∀ a, V₃.v (f a) = V₁.v a)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₃ := by
  intro N w hw h1
  obtain ⟨τ, hτ⟩ := h N w hw h1
  refine ⟨fun i => f (τ i), fun g => ?_⟩
  rw [hτ g, ← hf, MvPolynomial.eval₂_comp_left]
  congr 2
  exact RingHom.ext_zmod _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ClosedColors
