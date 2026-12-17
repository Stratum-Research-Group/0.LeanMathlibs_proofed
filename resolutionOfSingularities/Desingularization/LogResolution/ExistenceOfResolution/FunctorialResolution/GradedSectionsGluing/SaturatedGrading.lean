import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.DirectSumDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.HomogeneousIdealsOnCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.WeightComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.HomogeneousComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.WeightComponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.SaturatedGrading
open AlgebraicGeometry CategoryTheory DirectSum

universe u

section

variable {X : Scheme.{u}}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.saturateGrading (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X where
  St := {V | ∀ z ∈ V.1, ∃ W ∈ g.St, z ∈ W.1 ∧ W.1 ≤ V.1}
  wt V l := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g V.1 l

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.mem_saturateGrading_charts_of_mem {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {V : X.affineOpens} (hV : V ∈ g.St) : V ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.saturateGrading g).St :=
  fun _ hz => ⟨V, hV, hz, le_rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.saturateGrading_ok {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} (hg : g.IsGradedCover) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.saturateGrading g).IsGradedCover := by
  refine ⟨fun x => ?_, fun V1 h1 V2 h2 x hx1 hx2 => ?_, fun V hV => ?_, fun V hV V' hV' h l s hs => ?_,
    fun V hV l s hs => ?_⟩
  · obtain ⟨U, hU, hxU⟩ := hg.1 x
    exact ⟨U, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.mem_saturateGrading_charts_of_mem hU, hxU⟩
  · obtain ⟨W1, hW1, hx1', hW1V⟩ := h1 x hx1
    obtain ⟨W2, hW2, hx2', hW2V⟩ := h2 x hx2
    obtain ⟨W3, hW3, hx3, h31, h32⟩ := hg.2.1 W1 hW1 W2 hW2 x hx1' hx2'
    exact ⟨W3, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.mem_saturateGrading_charts_of_mem hW3, hx3, h31.trans hW1V, h32.trans hW2V⟩
  · exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup_isInternal hg V.2.isCompact hV, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup_gradedMonoid hg V.1⟩
  · intro W hW hWV'
    have := hs W hW (hWV'.trans h)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_restrictHom]
    exact this
  · intro z hz
    have hzV : z ∈ V.1 := X.basicOpen_le s hz
    obtain ⟨W, hW, hzW, hWV⟩ := hV z hzV
    have hsW := hs W hW hWV
    refine ⟨X.affineBasicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom hWV s), hg.2.2.2.2 W hW l _ hsW, ?_, ?_⟩
    · show z ∈ X.basicOpen (X.presheaf.map (homOfLE hWV).op s)
      rw [Scheme.basicOpen_res]
      exact ⟨hzW, hz⟩
    · show X.basicOpen (X.presheaf.map (homOfLE hWV).op s) ≤ X.basicOpen s
      rw [Scheme.basicOpen_res]
      exact inf_le_right

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.isHom_saturateGrading_right {Z : Scheme.{u}} {gZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Z} {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {f : X ⟶ Z} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gZ g f) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gZ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.saturateGrading g) f := by
  refine ⟨fun y => ?_, fun U hU V hV h l s hs => ?_⟩
  · obtain ⟨U', hU', U, hU, hy, hle⟩ := hf.1 y
    exact ⟨U', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.mem_saturateGrading_charts_of_mem hU', U, hU, hy, hle⟩
  · intro W hW hWV
    have := hf.2 U hU W hW (hWV.trans h) l s hs
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_restrictHom]
    exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.isHom_saturateGrading_left {Y : Scheme.{u}} {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {gY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y} (hg : g.IsGradedCover) (hgY : gY.IsGradedCover) {f : Y ⟶ X}
    (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant g gY f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.saturateGrading g) gY f := by
  refine ⟨fun y => ?_, fun U hU U' hU' h l s hs => ?_⟩
  · obtain ⟨U', hU', U, hU, hy, hle⟩ := hf.1 y
    exact ⟨U', hU', U, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.mem_saturateGrading_charts_of_mem hU, hy, hle⟩
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.mem_weight_of_locally_mem gY hgY U' hU' l
    intro y hy
    have hyU : f.base y ∈ U.1 := h hy
    obtain ⟨W, hW, hyW, hWU⟩ := hU _ hyU
    obtain ⟨V, hV, W', hW', hyV, hVU', hW'W, hVW'⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.exists_graded_cover hg hgY hf hW hU' y hyW hy
    refine ⟨V, hV, hyV, hVU', ?_⟩
    have hsW' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom (hW'W.trans hWU) s ∈ g.wt W' l := hs W' hW' _
    have hm := hf.2 W' hW' V hV hVW' l _ hsW'
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_presheaf_map f (hW'W.trans hWU) s
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom hVU' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom h (f.app U.1 s)) ∈ gY.wt V l
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_restrictHom]
    change Y.presheaf.map (homOfLE hVW').op (f.app W'.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom (hW'W.trans hWU) s)) ∈ gY.wt V l at hm
    rw [e] at hm
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom hVW' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom _ (f.app U.1 s)) ∈ gY.wt V l at hm
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_restrictHom] at hm
    exact hm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.SaturatedGrading
