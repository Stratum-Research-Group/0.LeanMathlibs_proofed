import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BumpFunctions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

theorem isCompact_saturation {α ι : Type*} [TopologicalSpace α] {L : Set α} (hL : IsCompact L) (φ : ι → α → ℝ)
    (hφ : ∀ i, ContinuousOn (φ i) L) {C : Set α} (hC : IsCompact C) (hCL : C ⊆ L) :
    IsCompact {x | x ∈ L ∧ ∃ w ∈ C, ∀ i, φ i x = φ i w} := by
  let f : L → ι → ℝ := fun x i => φ i x
  have hf : Continuous f := continuous_pi fun i => (hφ i).domRestrict
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have hs : IsCompact (Subtype.val ⁻¹' C : Set L) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hCL]
    exact hC
  have hK : IsCompact (f ⁻¹' (f '' (Subtype.val ⁻¹' C))) :=
    ((hs.image hf).isClosed.preimage hf).isCompact
  convert hK.image continuous_subtype_val using 1
  ext x
  constructor
  · rintro ⟨hxL, w, hwC, hw⟩
    exact ⟨⟨x, hxL⟩, ⟨⟨w, hCL hwC⟩, hwC, funext fun i => (hw i).symm⟩, rfl⟩
  · rintro ⟨⟨x, hxL⟩, ⟨⟨w, hwL⟩, hwC, he⟩, rfl⟩
    exact ⟨hxL, w, hwC, fun i => (congrFun he i).symm⟩

theorem mem_boundaryTube_of_mem_normSphere {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {x : LocalSeminorm k K}
    (hx : x ∈ F.normSphere) : x ∈ boundaryTube F F.X :=
  ⟨hx.1, by rw [hx.2]; exact Real.exp_lt_one_iff.mpr (by norm_num)⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction
