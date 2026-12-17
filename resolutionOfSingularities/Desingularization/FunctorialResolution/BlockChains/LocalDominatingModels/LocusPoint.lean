import Desingularization.SemistableReduction.LocalDominatingModels.LocusPoint
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.NormCalculus
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupCenter
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule

namespace Desingularization.SemistableReduction.Cubes.LogNorm

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : Type u := ↥A.F.link

noncomputable instance _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.instTopologicalSpaceLocusPoint (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : TopologicalSpace (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) :=
  A.F.normTopology.induced Subtype.val

variable {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k}

namespace LocusPoint
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk (w : A.Point) (h : w ∈ A.F.link) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A := ⟨w, h⟩
end LocusPoint

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isCoherentIdeal_and_isCosupportedIn {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (h : A.F.IsAdmissibleIdeal A.space J) : Desingularization.LogRegularModels.IsCoherentIdeal A.space J ∧ Desingularization.LogRegularModels.IsCosupportedIn A.space J A.F.π :=
  ⟨h.1, fun R hR _ hf => h.2.2 R hR (subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hf⟩)⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.continuous_idealNorm (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (h : Desingularization.LogRegularModels.IsCoherentIdeal A.space J ∧ Desingularization.LogRegularModels.IsCosupportedIn A.space J A.F.π) :
    Continuous fun u : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A => Desingularization.LogRegularModels.idealNorm A.space J u.1 := by
  have h1 : @Continuous _ _ A.F.normTopology _ (Desingularization.LogRegularModels.idealNorm A.space J) :=
    continuous_iInf_dom
      (i := (⟨J, h⟩ : {J : Desingularization.LogRegularModels.IdealSheaf k A.K // Desingularization.LogRegularModels.IsCoherentIdeal A.F.X J ∧ Desingularization.LogRegularModels.IsCosupportedIn A.F.X J A.F.π}))
      continuous_induced_dom
  letI : TopologicalSpace A.Point := A.F.normTopology
  exact h1.comp continuous_induced_dom

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.hasNeighborhoodOnLink_iff_mem_interior (P : A.Point → Prop) (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) :
    HasNeighborhoodOnLink A.F P w.1 ↔ w ∈ interior {u : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A | P u.1} := by
  rw [mem_interior]
  constructor
  · rintro ⟨N, hN, hw, h⟩
    exact ⟨Subtype.val ⁻¹' N, fun u hu => h u.1 ⟨hu, u.2⟩,
      @isOpen_induced (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) A.Point A.F.normTopology Subtype.val N hN, hw⟩
  · rintro ⟨U, hU, hUo, hw⟩
    obtain ⟨N, hN, e⟩ := (isOpen_induced_iff (t := A.F.normTopology)).1 hUo
    refine ⟨N, hN, ?_, fun w' hw' => hU (show (⟨w', hw'.2⟩ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) ∈ U from e ▸ hw'.1)⟩
    have : w ∈ Subtype.val ⁻¹' N := e.symm ▸ hw
    exact this

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pos (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) : 0 < A.idealNorm J w :=
  (_root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsUniqueCenterInTube.exists_eq_idealNorm_and_pos_and_le_of_blockChain L.resolutionHypotheses_of_logRegularChartProperties (_root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter L.resolutionHypotheses_of_logRegularChartProperties hw).choose_spec hJ).2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_le_one (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) : A.idealNorm J w ≤ 1 :=
  (L.valuation_point.norm_ops A.F.var hJ hJ hw.2.2).2.2.2.2.2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_mulIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {I J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hI : Desingularization.LogRegularModels.IsCoherentIdeal A.space I) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) :
    A.idealNorm (mulIdeal I J) w = A.idealNorm I w * A.idealNorm J w :=
  (L.valuation_point.norm_ops A.F.var hI hJ hw.2.2).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_addIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {I J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hI : Desingularization.LogRegularModels.IsCoherentIdeal A.space I) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) :
    A.idealNorm (addIdeal I J) w = max (A.idealNorm I w) (A.idealNorm J w) :=
  (L.valuation_point.norm_ops A.F.var hI hJ hw.2.2).2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_powIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {I : Desingularization.LogRegularModels.IdealSheaf k A.K} (hI : Desingularization.LogRegularModels.IsCoherentIdeal A.space I) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (n : ℕ) :
    A.idealNorm (powIdeal I n) w = A.idealNorm I w ^ n :=
  (L.valuation_point.norm_ops A.F.var hI hI hw.2.2).2.2.1 n

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_unitIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {w : A.Point} (hw : w ∈ A.F.tube A.space) (h1 : Desingularization.LogRegularModels.IsCoherentIdeal A.space A.unitIdeal) :
    A.idealNorm A.unitIdeal w = 1 := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  exact ((L.valuation_point.norm_ops A.F.var h1 h1 hw.2.2).2.2.2.2.2.2 R hR c).2 (one_mem R)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_eq_of_log_eq (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {I J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hI : A.F.IsAdmissibleIdeal A.space I) (hJ : A.F.IsAdmissibleIdeal A.space J)
    {w w' : A.Point} (hw : w ∈ A.F.tube A.space) (hw' : w' ∈ A.F.tube A.space)
    (h : Real.log (A.idealNorm I w) = Real.log (A.idealNorm J w')) :
    A.idealNorm I w = A.idealNorm J w' :=
  Real.log_injOn_pos (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pos L hI hw) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pos L hJ hw') h

end Desingularization.SemistableReduction.Cubes.LogNorm
