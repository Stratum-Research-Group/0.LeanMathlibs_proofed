import Desingularization.SemistableReduction.Patching.NormalizedBlowupModel
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.NormCalculus
namespace Desingularization.SemistableReduction.Cubes.NormalizedBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isOpenSubspace_self (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (hv : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => L.var.pt hv hR⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isNormalizedBlowupModel_normalizedBlowup (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {s} (hs : F.IsAdmissibleIdeal F.X s) : F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup F.X s) :=
  L.model.isModel_blowup (L.model.self F).1 hs

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isNormalVariety_normalizedBlowup (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {s} (hs : F.IsAdmissibleIdeal F.X s) : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup F.X s) :=
  (L.model.var (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isNormalizedBlowupModel_normalizedBlowup L F hs)).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isAdmissibleIdeal_pullback_normalizedBlowup (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {s a} (hs : F.IsAdmissibleIdeal F.X s) (ha : F.IsAdmissibleIdeal F.X a) :
    F.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup F.X s) (Desingularization.LogRegularModels.pullback F.X a) :=
  L.model.pullbackIdealQuasiCoherent K j F _ _ a (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isNormalizedBlowupModel_normalizedBlowup L F hs) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isOpenSubspace_self L (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isNormalVariety_normalizedBlowup L F hs)) ha

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.mem_top_of_isCoherentIdeal {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hv : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    (ht : (⊤ : Subalgebra k K) ∈ W) (x : K) : x ∈ J ⊤ := by
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := L.idls.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isOpenSubspace_self L hv) hJ ht
  rw [hT]
  have h := Submodule.smul_mem (Submodule.span (⊤ : Subalgebra k K) T)
    (⟨x / f, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) (Submodule.subset_span hfT)
  rw [Subalgebra.smul_def] at h
  have h2 : x ∈ Submodule.span (⊤ : Subalgebra k K) T := by
    simpa [smul_eq_mul, div_mul_cancel₀ x hf0] using h
  exact h2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.top_mem_variety (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) : (⊤ : Subalgebra k K) ∈ F.X := L.var.top F.var

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.one_mem_boundaryIdeal_top (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) : (1 : K) ∈ F.π ⊤ :=
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.mem_top_of_isCoherentIdeal L F.var F.idl (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.top_mem_variety L F) 1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.mem_tube_of_ring_eq_top (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {w : Desingularization.LogRegularModels.SeminormPoint k K} {R} (h : w.R = ⊤) (c : w.HasCenter R) :
    w ∈ F.tube {R} :=
  ⟨by rw [h]; exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.top_mem_variety L F, by rw [h]; exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.one_mem_boundaryIdeal_top L F, R, rfl, c⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isLogRegular_boundaryIdeal_top (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) ⊤ := by
  show Nonempty (Desingularization.LogRegularModels.LogCoordinates ⊤ (Desingularization.LogRegularModels.pullback F.X F.π ⊤))
  rw [L.idls.pull_self F.var F.idl (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.top_mem_variety L F)]
  exact F.reg ⊤ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.top_mem_variety L F) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.one_mem_boundaryIdeal_top L F)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isOpenSubspace_setOf_isPrincipalAt (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (G : Desingularization.LogRegularModels.TorusGrading k K j) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hv : Desingularization.LogRegularModels.IsNormalVariety W)
    (hG : G.IsCoveredByInvariantCharts W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (hJG : G.IsInvariantIdeal W J) :
    Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | IsPrincipalAt J R} W ∧ G.IsCoveredByInvariantCharts {R ∈ W | IsPrincipalAt J R} ∧
      (⊤ : Subalgebra k K) ∈ {R ∈ W | IsPrincipalAt J R} := by
  have e : {R ∈ W | IsPrincipalAt J R} = W ∩ Desingularization.LogRegularModels.normalizedBlowup W J := by
    ext R
    constructor
    · rintro ⟨hR, hp⟩; exact ⟨hR, (L.normalizedBlowupChartDescription.of_princ hv hJ hR).2 hp⟩
    · rintro ⟨hR, hp⟩; exact ⟨hR, (L.normalizedBlowupChartDescription.of_princ hv hJ hR).1 hp⟩
  have hn := L.normalizedBlowupChartDescription.var hv hJ
  refine ⟨(L.idls.unit_open (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isOpenSubspace_self L hv) hJ).2.1, ?_, ?_⟩
  · rw [e]; exact L.resolutionHypotheses_of_logRegularChartProperties.ii K j G W _ hG (hn.2.2.2 G hG hJG)
  · have ht := L.var.top hv
    exact ⟨ht, (L.normalizedBlowupChartDescription.of_princ hv hJ ht).1 (L.var.top hn.1)⟩

section
variable {w : Desingularization.LogRegularModels.SeminormPoint k K} (h : w.R = ⊤)
include h

end
end Desingularization.SemistableReduction.Cubes.NormalizedBlowup
