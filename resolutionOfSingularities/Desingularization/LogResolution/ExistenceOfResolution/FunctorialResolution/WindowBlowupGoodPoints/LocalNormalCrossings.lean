import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.LocalNormalCrossings
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.isSimpleNormalCrossingAt_congr {X : Scheme.{u}} {ι : Type} {B B' : ι → Set X} {x : X} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsSimpleNormalCrossingAt X B x)
    (H : ∀ (n : ι) (x' : X), x' ⤳ x → (x' ∈ B n ↔ x' ∈ B' n)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsSimpleNormalCrossingAt X B' x := by
  obtain ⟨hr, m, z, hz, hd, σ, hσi, hσ⟩ := h
  refine ⟨hr, m, z, hz, hd, fun n => σ ⟨n.1, (H n.1 x specializes_rfl).mpr n.2⟩, ?_, ?_⟩
  · intro a b hab
    have := hσi hab
    exact Subtype.ext (Subtype.mk.inj this)
  · intro n x' hx'
    rw [← H n.1 x' hx']
    exact hσ ⟨n.1, (H n.1 x specializes_rfl).mpr n.2⟩ x' hx'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.chartColor_subset {p : ℕ} [Fact p.Prime] {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s)
    (J : X.V.IdealSheafData) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ)
    (hχ : χ.IsStrictWithColours X L γ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) (hJb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J Θ.D χ L tb Jb)
    {W : Scheme.{u}} (ν : W ⟶ X.V) (m : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.chartColor T Θ X χ L tb Jb ν m ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour T Θ X J ν m := by
  rintro w ⟨O, i1, i2, i3, Vp, hAC, hF1, j, τb, h⟩
  exact ⟨O, i1, i2, i3, Vp, hAC, hF1, χ, L, γ, hχ, tb, Jb, hJb, j, τb, h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.window_colors_locally_snc_of {p : ℕ} [Fact p.Prime] (hCh : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.ChartColorsLocallySnc.{u} p) (hInd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.WindowColorsAgreeWithChartColors.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.WindowColorsLocallySnc.{u} p := by
  intro s T hT Θ X J K hJ hA hK W ν hν w hw
  have hz : ν.base w ∈ (X.π.support : Set X.V) := by
    rw [Scheme.IdealSheafData.support_comap] at hw
    exact hw
  obtain ⟨χ, L, γ, hχ, hoi, hzr, tb, Jb, hAdm⟩ := hA.2.2 _ hz
  have hAdm' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsAdmissibleChart T Θ X J χ L tb Jb := hAdm
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.isSimpleNormalCrossingAt_congr (hCh s T hT Θ X J K hJ hA hK W ν hν χ L γ hχ hoi tb Jb hAdm' w hw hzr) ?_
  intro n x' hx'
  have hopen : IsOpen (Set.range χ.c.base) := χ.c.isOpenEmbedding.isOpen_range
  have hx'r : ν.base x' ∈ Set.range χ.c.base := (hx'.map ν.base.hom.continuous).mem_open hopen hzr
  exact ⟨fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.chartColor_subset T Θ X J χ L γ hχ tb Jb hAdm'.1 ν n h,
    hInd s T hT Θ X J K hJ hA hK W ν hν χ L γ hχ hoi tb Jb hAdm' x' hx'r n⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.LocalNormalCrossings
