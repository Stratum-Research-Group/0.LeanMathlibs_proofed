import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.TaylorDataSettings
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames

theorem existsIsometricTowerLevel_of_hulls {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hH : ExistsHullExtension k p) (hF : FieldDataExists k p) (hL : TaylorDataExists k p) (hT : TaylorExpansionPreservesState k p) (hU : LayersProjectionSurjective k p)
    (hA : LayersHaveAutomorphismLift k p) (hG : LayersHaveHenselApproximation k p) (hJ : ExistsSmoothModelHull k p) (h0 : ExistsCountableFullFieldHull k p) (hI : FullHullsHaveIndependentCoordinates k p) :
    ExistsIsometricTowerLevel k p := by
  intro K P _ _ _ _ _ v η _ _ hn n t s j hj S κ hfr hsj hbig hSJ hst hdf
  obtain ⟨w, β, hst⟩ := hst
  obtain ⟨E₁, hE₁⟩ := hH K P v η n t s j hj S κ w β hn hfr hsj hbig hSJ hst
  obtain ⟨E, e, he, hc, ⟨L⟩⟩ := hF K P v η n t s j hj S κ w β hn hfr hsj hbig hSJ hst E₁
  obtain ⟨Y⟩ := hL K P v η n t s j hj S κ w β hn hfr hsj hbig hSJ hst E L
  have hhul := hE₁ E e he hc
  obtain ⟨hYJ, hYst⟩ := hT K P v η n t s j hj S κ w β hn hfr hsj hbig hSJ hst hdf E L Y
  have hs := hU K P v η n t s j hj S κ w β hn hfr hsj hbig hSJ hst E L Y
  have ha := hA K P v η n t s j hj S κ w β hn hfr hsj hbig hSJ hst E L Y hYst
  have hg := hG K P v η n t s j hj S κ w β hn hfr hsj hbig hSJ hst E L Y
  obtain ⟨W⟩ := hJ K P v η n t s j hj S κ w β hn hfr hsj hbig hSJ hst E L Y hhul
  obtain ⟨Z, hC⟩ := h0 K P v η n t s j hj S κ w β hn hfr hsj hbig hSJ hst E L Y hhul
  have hind := hI K P v η n t s j hj S κ w β hn hfr hsj hbig hSJ hst E L Y W Z
  exact ⟨E.Q, inferInstance, inferInstance, inferInstance, L.η,
    TaylorDataSettings.levelDataOfTaylorData hbig (Fact.out : p.Prime).pos hfr.sep hSJ hst L Y hs ha hg Z hind hC hYJ hYst W,
    fun g => (Y.iso g).trans (hn g), id, fun h _ => h⟩

end Desingularization.SemistableReduction.AffinoidFrames
