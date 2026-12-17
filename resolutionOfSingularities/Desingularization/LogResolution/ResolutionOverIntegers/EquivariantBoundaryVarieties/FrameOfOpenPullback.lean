import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OpenFrame
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isCoherentIdeal_mono {V W : PointSpace k K} {J : IdealSheaf k K} (h : IsCoherentIdeal W J) (hVW : V ⊆ W) : IsCoherentIdeal V J :=
  fun A hA hAV => h A hA (hAV.trans hVW)

theorem isHomogeneousIdeal_mono {j} {G : TorusGrading k K j} {V W : PointSpace k K} {J : IdealSheaf k K} (h : G.IsHomogeneousIdeal W J) (hVW : V ⊆ W) :
    G.IsHomogeneousIdeal V J :=
  fun A hA hAi hAV => h A hA hAi (hAV.trans hVW)

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (hle : R ≤ R') (S : Set K) :
    spanIn R' (spanIn R S) = spanIn R' S := by
  unfold spanIn
  apply le_antisymm
  · intro x hx
    have hsub : ((Submodule.span R S : Submodule R K) : Set K) ⊆ (Submodule.span R' S : Submodule R' K) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span hy
      | zero => exact Submodule.zero_mem _
      | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul r a _ ha =>
        have := Submodule.smul_mem (Submodule.span R' S) (⟨(r : K), hle r.2⟩ : R') ha
        simpa [Subalgebra.smul_def] using this
    have := (Submodule.span_le (p := Submodule.span R' S)).mpr hsub
    exact this hx
  · exact Submodule.span_mono (Submodule.subset_span)

theorem isLogRegular_pullback_of_one_mem {j} (F : EquivariantBoundaryVariety k K j) (hi : IdealSheafProperties k) {R} (hR : R ∈ F.X) (h1 : (1 : K) ∈ F.π R) :
    IsLogRegular (pullback F.X F.π) R := by
  unfold IsLogRegular
  rw [hi.pull_self F.var F.idl hR]
  exact F.reg R hR h1

theorem residueChar_mem_pullback {j} (F : EquivariantBoundaryVariety k K j) {W : PointSpace k K} (hov : LiesOver W F.X) {R} (hR : R ∈ W) :
    ((F.p : ℕ) : K) ∈ pullback F.X F.π R := by
  obtain ⟨R0, hR0, hdom⟩ := hov R hR
  exact Submodule.subset_span ⟨R0, hR0, hdom, F.pπ R0 hR0⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OpenFrame
