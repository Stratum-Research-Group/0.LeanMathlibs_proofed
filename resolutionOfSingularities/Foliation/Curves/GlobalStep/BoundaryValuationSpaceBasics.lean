import Foliation.Curves.GlobalStep.FrameTubeStatements
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField
import Foliation.Curves.GlobalStep.DivisorialOrdersAndGenerators

namespace Foliation.Curves.GlobalStep.FrameOfVariety
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem centre_of_dominates {w : SeminormPoint k K} {R' R : Subalgebra k K} (h : w.HasCenter R') (hd : Dominates R' R) :
    w.HasCenter R := by
  refine ⟨le_trans hd.1 h.1, fun f hf => ⟨(h.2 f (hd.1 hf)).1, ?_, ?_⟩⟩
  · intro hlt hu
    exact ((h.2 f (hd.1 hf)).2.1 hlt) ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hnu
    exact (h.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hnu⟩).2

theorem isOpenIn_self {W : Model k K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => (ChartProperties.normalVarietyProperties k).pt hW hR⟩

theorem isLocalSubalgebra_of_mem_isVariety {W : Model k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, hA, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hW hR
  exact ((ChartProperties.subalgebraSpectrumProperties k).pt ⟨A, hA, hRA⟩).1

theorem isPoint_of_mem_isVariety {W : Model k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hW hR
  exact ⟨A, hA, hRA⟩

theorem over_trans {W₁ W₂ W₃ : Model k K} (h1 : LiesOver W₁ W₂) (h2 : LiesOver W₂ W₃) : LiesOver W₁ W₃ := by
  intro R hR
  obtain ⟨R₂, hR₂, hd⟩ := h1 R hR
  obtain ⟨R₃, hR₃, hd'⟩ := h2 R₂ hR₂
  exact ⟨R₃, hR₃, dominates_trans' hd hd'⟩

theorem isCoherentIdeal_subset {W : Model k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R :=
  ((ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hW) hJ hR).1

theorem isCosupportedIn_trans {W : Model k K} (hW : IsNormalVariety W) {I J π : IdealSheaf k K} (hI : IsCoherentIdeal W I) (hJ : IsCoherentIdeal W J)
    (hπ : IsCoherentIdeal W π) (hJI : IsCosupportedIn W J I) (hIπ : IsCosupportedIn W I π) : IsCosupportedIn W J π := by
  obtain ⟨M₀, hM₀⟩ := (ChartProperties.idealSheafAxioms k).pow_le hW hJ hI hJI
  obtain ⟨M₁, hM₁⟩ := (ChartProperties.idealSheafAxioms k).pow_le hW hI hπ hIπ
  intro R hR f hf
  have hfR : f ∈ R := isCoherentIdeal_subset hW hπ hR hf
  have h1 : f ^ M₁ ∈ I R := hM₁ M₁ le_rfl R hR
    (Submodule.pow_mem_pow _ (Submodule.subset_span hf) M₁)
  have h2 : (f ^ M₁) ^ M₀ ∈ J R := hM₀ M₀ le_rfl R hR
    (Submodule.pow_mem_pow _ (Submodule.subset_span h1) M₀)
  exact ⟨hfR, M₁ * M₀, by rw [pow_mul]; exact Submodule.subset_span h2⟩

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R' (spanIn R S) = spanIn R' S := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      have : r • x = (⟨(r : K), h r.2⟩ : R') • x := rfl
      rw [this]; exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono Submodule.subset_span

theorem mulIdeal_eq_spanIn_mul {I J : IdealSheaf k K} {R : Subalgebra k K} {a b : K} (hI : I R = spanIn R {a})
    (hJ : J R = spanIn R {b}) : mulIdeal I J R = spanIn R {a * b} := by
  unfold mulIdeal
  rw [hI, hJ]
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨x, hx, y, hy, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have : r • a * s • b = (r * s) • (a * b) := by
      simp only [Algebra.smul_def]; rw [map_mul]; ring
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le]
    rintro f rfl
    exact Submodule.subset_span ⟨a, Submodule.subset_span rfl, b, Submodule.subset_span rfl, rfl⟩

section frame
variable {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β)

include hW hβ in
theorem isCosupportedIn_iff_pull {V : Model k K} (hV : V ⊆ W) {J : IdealSheaf k K} :
    IsCosupportedIn V J β ↔ IsCosupportedIn V J (pullback W β) := by
  unfold IsCosupportedIn
  constructor
  · intro h R hR; rw [(ChartProperties.idealSheafAxioms k).pull_self hW hβ (hV hR)]; exact h R hR
  · intro h R hR; rw [← (ChartProperties.idealSheafAxioms k).pull_self hW hβ (hV hR)]; exact h R hR

include hβ in
theorem isModel_ofVariety_self : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W := ((modelProperties k).isModel_self _).1

include hβ in
theorem isModel_of_isFrameBlowupModel {W' : Model k K} (h : IsFrameBlowupModel W β W') : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W' := by
  obtain ⟨J, hJ, rfl⟩ := h
  exact ⟨J, ⟨hJ.1, trivialGrading_isInvariantIdeal hJ.1, (isCosupportedIn_iff_pull hW hβ subset_rfl).1 hJ.2⟩, rfl⟩

include hβ in
theorem isModel_nbl {J : IdealSheaf k K} (h : IsFrameSupportedIdeal W β J) : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel (normalizedBlowup W J) :=
  isModel_of_isFrameBlowupModel hW hβ ⟨J, h, rfl⟩

theorem pt_mem_tube (w : AnalyticFrameLocus W β) : w.pt ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).tube (GradedVarietyWithBoundary.ofVariety W hW β hβ).space := w.2.1

theorem pt_mem_analyticFrameSet (w : AnalyticFrameLocus W β) : w.pt ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints := w.2

theorem exists_centre_on_model {W' : Model k K} (hW' : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W') (w : AnalyticFrameLocus W β) :
    ∃ R ∈ W', w.pt.HasCenter R := by
  obtain ⟨R, ⟨hR, hc⟩, -⟩ := (modelProperties k).existsUnique_center hW' (pt_mem_tube hW hβ w)
  exact ⟨R, hR, hc⟩

theorem pt_mem_tube_model {W' : Model k K} (hW' : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W') (w : AnalyticFrameLocus W β) :
    w.pt ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).tube W' := by
  obtain ⟨R, hR, hc⟩ := exists_centre_on_model hW hβ hW' w
  exact ⟨w.2.1.1, w.2.1.2.1, R, hR, hc⟩

theorem continuous_inorm {W' : Model k K} (hW' : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W') {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal W' J) : Continuous (fun w : AnalyticFrameLocus W β => idealNorm W' J w.pt) := by
  have h := (normTopologyProperties k).continuousOn_idealNorm (F := GradedVarietyWithBoundary.ofVariety W hW β hβ) hW' hJ
  rw [@continuousOn_iff_continuous_restrict] at h
  exact h

theorem isVariety_of_isModel {W' : Model k K} (hW' : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W') : IsNormalVariety W' :=
  ((modelProperties k).isVariety_and_modif_of_isModel hW').1

theorem inorm_pos_of_isCosupportedIn {W' : Model k K} (hW' : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W') {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal W' J) (hc : IsCosupportedIn W' J (pullback W β)) (w : AnalyticFrameLocus W β) : 0 < idealNorm W' J w.pt :=
  (modelProperties k).idealNorm_pos hW' (isOpenIn_self (isVariety_of_isModel hW hβ hW')) hJ hc (pt_mem_tube_model hW hβ hW' w)

end frame

end

end Foliation.Curves.GlobalStep.FrameOfVariety
