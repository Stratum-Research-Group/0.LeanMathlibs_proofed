import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OpenFrame
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem point_mem_of_isCentredAt_of_isOpenSubspace (hb : ChartAxioms k) (hv : VarietyProperties k) {W V : PointSpace k K} (hWv : IsNormalVariety W) (hVW : IsOpenSubspace V W)
    {w : LocalSeminorm k K} {R} (hRV : R ∈ V) (hc : w.IsCentredAt R) (hwW : w.R ∈ W) : w.R ∈ V := by
  have hs : w.R ∈ spec R := (hv.gen hWv (hVW.1 hRV)).2 ⟨hwW, hc.1⟩
  obtain ⟨A, -, hRA, hAV⟩ := hVW.2 R hRV
  exact hAV (hb.trans hRA hs)

theorem tube_mono {j} (F : EquivariantBoundaryVariety k K j) {V W : PointSpace k K} (h : V ⊆ W) : F.tube V ⊆ F.tube W := by
  rintro w ⟨h1, h2, R, hR, hc⟩
  exact ⟨h1, h2, R, h hR, hc⟩

theorem frameOfOpenTubeEq_of_valuativePointProperties (hb : ChartAxioms k) (hv : VarietyProperties k) (hm : ModelProperties k) (hp : ValuativePointProperties k) : FrameOfOpenTubeEq k := by
  intro K _ _ _ j j' F F' W V hW hVW hX hπ
  obtain ⟨hWv, -, hmod, -, htube, hunit⟩ := hm.var hW
  have ht : F'.tube V = F.tube V := by
    ext w
    simp only [EquivariantBoundaryVariety.tube, hX, hπ, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hwV, h1, hc⟩
      exact ⟨((hunit w.R).1 ⟨hVW.1 hwV, h1⟩).1, ((hunit w.R).1 ⟨hVW.1 hwV, h1⟩).2, hc⟩
    · rintro ⟨hwX, h1, R, hRV, hc⟩
      obtain ⟨hwW, h1p⟩ := (hunit w.R).2 ⟨hwX, h1⟩
      exact ⟨point_mem_of_isCentredAt_of_isOpenSubspace hb hv hWv hVW hRV hc hwW, h1p, R, hRV, hc⟩
  refine ⟨ht, ?_⟩
  ext w
  simp only [EquivariantBoundaryVariety.normSphere, Set.mem_ofPred_eq, Set.mem_inter_iff, hX, hπ, ht]
  constructor
  · rintro ⟨hwt, hn⟩
    obtain ⟨-, -, R, hRV, hc⟩ := id hwt
    have hwX : w ∈ F.tube F.X := htube ▸ tube_mono F hVW.1 hwt
    refine ⟨⟨hwX, ?_⟩, hwt⟩
    rw [← hn, hp.norm_res hWv hVW.1 ⟨R, hRV, hc⟩, hp.norm_pull F.var hWv hmod.1 F.idl ⟨R, hVW.1 hRV, hc⟩]
  · rintro ⟨⟨-, hn⟩, hwt⟩
    refine ⟨hwt, ?_⟩
    obtain ⟨-, -, R, hRV, hc⟩ := id hwt
    rw [← hn, hp.norm_res hWv hVW.1 ⟨R, hRV, hc⟩, hp.norm_pull F.var hWv hmod.1 F.idl ⟨R, hVW.1 hRV, hc⟩]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OpenFrame

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
theorem frameOfHomogeneousOpen_of_gradingProperties {k : Type u} [CommRing k] (hb : ChartAxioms k) (hv : VarietyProperties k) (hg : GradingProperties k) (hi : IdealSheafProperties k)
    (hm : ModelProperties k) : FrameOfHomogeneousOpen k := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OpenFrame.frameOfHomogeneousOpen_of_gradingProperties hb hv hg hi hm
theorem frameOfOpenTrivialGrading_of_modelProperties {k : Type u} [CommRing k] (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hm : ModelProperties k) : FrameOfOpenTrivialGrading k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OpenFrame.frameOfOpenTrivialGrading_of_modelProperties hv hi hm
theorem frameOfOpenTubeEq_of_valuativePointProperties {k : Type u} [CommRing k] (hb : ChartAxioms k) (hv : VarietyProperties k) (hm : ModelProperties k) (hp : ValuativePointProperties k) :
    FrameOfOpenTubeEq k := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OpenFrame.frameOfOpenTubeEq_of_valuativePointProperties hb hv hm hp
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
