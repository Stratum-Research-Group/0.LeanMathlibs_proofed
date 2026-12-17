import Foliation.Curves.GlobalStep.GradedVarietyWithBoundaryDefs
import Foliation.Curves.GlobalStep.InvariantSpaceIdeals
import Foliation.Curves.GlobalStep.NormalizedBlowupVariety
import Foliation.Compat.Patching.NormalizedBlowupIntegrallyClosed

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Submodule GlobalStep
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isOpenIn_self_of_isVariety' {W : Model k K} (hW : IsNormalVariety W) : IsOpenSubspace W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  have hR' := hR
  rw [e] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  exact ⟨A, hc A hA, hRA, fun x hx => by rw [e]; exact Set.mem_iUnion₂.2 ⟨A, hA, hx⟩⟩

theorem isCoherentIdeal_finite_spanIn_of_isOpenIn {W : Model k K} (hW : IsOpenSubspace W W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = spanIn R T := by
  obtain ⟨A, a, b, c⟩ := hW.2 R hR
  obtain ⟨T, t1, t2, t3, t4⟩ := hJ A a c
  refine ⟨T, t1, t2.trans ?_, t3, t4 R b⟩
  obtain ⟨p, -, rfl⟩ := b
  exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A p
theorem isCoherentIdeal_subset_of_isOpenIn {W : Model k K} (hW : IsOpenSubspace W W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨T, -, a, -, e⟩ := isCoherentIdeal_finite_spanIn_of_isOpenIn hW hJ hR
  rw [e]; exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_of_mem_span_of_subset a
theorem isCoherentIdeal_spanIn_eq_of_isOpenIn {W : Model k K} (hW : IsOpenSubspace W W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    spanIn R (J R) = J R := by
  obtain ⟨T, -, a, -, e⟩ := isCoherentIdeal_finite_spanIn_of_isOpenIn hW hJ hR
  rw [e]; unfold spanIn; rw [span_span]

theorem one_mem_of_one_mem_rad {R : Subalgebra k K} {I : Set K} (hs : spanIn R I = I) (h : (1 : K) ∈ radical R I) : (1 : K) ∈ I := by
  obtain ⟨-, n, hn⟩ := h
  rw [one_pow] at hn; rw [← hs]; exact hn

theorem one_mem_of_isUnitIn_mem {R : Subalgebra k K} {I : Set K} (hs : spanIn R I = I) {f : K} (hf : f ∈ I) (u : IsUnitIn R f) :
    (1 : K) ∈ I := by
  rw [← hs]
  have := smul_mem (span R I) (⟨f⁻¹, u.2.2⟩ : R) (subset_span hf)
  have e : ((⟨f⁻¹, u.2.2⟩ : R) • f : K) = 1 := by show f⁻¹ * f = 1; exact inv_mul_cancel₀ u.2.1
  rw [e] at this; exact this

theorem isAdmissibleIdeal_of_subset {j} {F : GradedVarietyWithBoundary k K j} {V W : Model k K} {J : IdealSheaf k K} (h : F.IsAdmissibleIdeal W J) (s : V ⊆ W) :
    F.IsAdmissibleIdeal V J :=
  ⟨fun A a b => h.1 A a (b.trans s), fun A a g b => h.2.1 A a g (b.trans s), fun R hR => h.2.2 R (s hR)⟩

theorem isLocalSubalgebra_of_mem_isVariety (hB : SubalgebraSpectrumProperties k) {W : Model k K} (hW : IsNormalVariety W) {R} (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, b, -⟩ := (isOpenIn_self_of_isVariety' hW).2 R hR
  exact (hB.spec_iff.1 b).1

theorem isPoint_of_mem_isVariety {W : Model k K} (hW : IsNormalVariety W) {R} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, a, b, -⟩ := (isOpenIn_self_of_isVariety' hW).2 R hR
  exact ⟨A, a, b⟩

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem one_mem_isCoherentIdeal_top (hV : NormalVarietyProperties k) {W : Model k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) :
    (1 : K) ∈ J ⊤ := by
  obtain ⟨T, -, -, ⟨f, hf, f0⟩, e⟩ := isCoherentIdeal_finite_spanIn_of_isOpenIn (isOpenIn_self_of_isVariety' hW) hJ (hV.top hW)
  rw [e]
  have := smul_mem (span (⊤ : Subalgebra k K) T) (⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) (subset_span hf)
  have e : ((⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) • f : K) = 1 := by
    show f⁻¹ * f = 1; exact inv_mul_cancel₀ f0
  rw [e] at this; exact this

theorem isCosupportedIn_self_of_isOpenIn {W : Model k K} (hW : IsOpenSubspace W W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) : IsCosupportedIn W J J :=
  fun R hR f hf => ⟨isCoherentIdeal_subset_of_isOpenIn hW hJ hR hf, 1, by rw [_root_.pow_one]; exact subset_span hf⟩

variable {j : ℕ} {F : GradedVarietyWithBoundary k K j}

theorem one_mem_pull_of_one_mem {R : Subalgebra k K} (hR : R ∈ F.space) (h : (1 : K) ∈ F.π R) : (1 : K) ∈ pullback F.space F.π R :=
  subset_span ⟨R, hR, dominates_refl R, h⟩

theorem isAdmissibleIdeal_one_mem_of_one_mem_frameIdeal {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.space J) {R} (hR : R ∈ F.space) (h : (1 : K) ∈ F.π R) : (1 : K) ∈ J R :=
  one_mem_of_one_mem_rad (isCoherentIdeal_spanIn_eq_of_isOpenIn (isOpenIn_self_of_isVariety' F.isVariety) hJ.1 hR) (hJ.2.2 R hR (one_mem_pull_of_one_mem hR h))

end Foliation.Curves.GlobalStep
