import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ChartDatumConstructions
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem exists_separableTranscendenceBasis {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hH : ExistsHulls k p) (hF : ExistsCompatibleFields k p) (hL : ExistsTowerLayer k p) (hT : towerLayerAt k p) (hU : surjectiveLayer k p)
    (hA : actionLayer k p) (hG : gradedLayer k p) (hJ : ExistsIdealHull k p) (h0 : ExistsBaseHull k p) (hI : layerInduction k p) :
    ExistsDenseEmbedding k p := by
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
    TranscendenceTail.mkOfChartDatum hbig (Fact.out : p.Prime).pos hfr.sep hSJ hst L Y hs ha hg Z hind hC hYJ hYst W,
    fun g => (Y.iso g).trans (hn g), id, fun h _ => h⟩

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
