import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isOpenSubspace_self {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  have hR' := hR
  rw [e] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  exact ⟨A, hc A hA, hRA, fun x hx => by rw [e]; exact Set.mem_iUnion₂.2 ⟨A, hA, hx⟩⟩

theorem exists_finite_spanIn_eq {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsOpenSubspace W W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = Desingularization.LogRegularModels.spanIn R T := by
  obtain ⟨A, a, b, c⟩ := hW.2 R hR
  obtain ⟨T, t1, t2, t3, t4⟩ := hJ A a c
  refine ⟨T, t1, t2.trans ?_, t3, t4 R b⟩
  obtain ⟨p, -, rfl⟩ := b
  exact le_localizationAt A p

theorem subset_of_isIdealSheaf {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsOpenSubspace W W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R} (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_spanIn_eq hW hJ hR
  rw [e]; exact mem_of_mem_span_of_subset a

theorem spanIn_eq_self_of_isIdealSheaf {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsOpenSubspace W W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    Desingularization.LogRegularModels.spanIn R (J R) = J R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_spanIn_eq hW hJ hR
  rw [e]; unfold Desingularization.LogRegularModels.spanIn; rw [span_span]

theorem one_mem_of_one_mem_rad {R : Subalgebra k K} {I : Set K} (hs : Desingularization.LogRegularModels.spanIn R I = I) (h : (1 : K) ∈ Desingularization.LogRegularModels.radical R I) : (1 : K) ∈ I := by
  obtain ⟨-, n, hn⟩ := h
  rw [one_pow, hs] at hn; exact hn

theorem one_mem_of_mem_of_isUnitIn {R : Subalgebra k K} {I : Set K} (hs : Desingularization.LogRegularModels.spanIn R I = I) {f : K} (hf : f ∈ I) (u : Desingularization.LogRegularModels.IsUnitIn R f) :
    (1 : K) ∈ I := by
  rw [← hs]
  have := smul_mem (span R I) (⟨f⁻¹, u.2.2⟩ : R) (subset_span hf)
  have e : ((⟨f⁻¹, u.2.2⟩ : R) • f : K) = 1 := by show f⁻¹ * f = 1; exact inv_mul_cancel₀ u.2.1
  rw [e] at this; exact this

theorem isQuasiCoherent_of_subset {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (h : F.IsAdmissibleIdeal W J) (s : V ⊆ W) :
    F.IsAdmissibleIdeal V J :=
  ⟨fun A a b => h.1 A a (b.trans s), fun A a g b => h.2.1 A a g (b.trans s), fun R hR => h.2.2 R (s hR)⟩

theorem isLocalSubalgebra_of_mem_variety (hB : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R} (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, b, -⟩ := (isOpenSubspace_self hW).2 R hR
  exact (hB.spec_iff.1 b).1

theorem isPoint_of_mem_variety {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, a, b, -⟩ := (isOpenSubspace_self hW).2 R hR
  exact ⟨A, a, b⟩

theorem dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem one_mem_apply_top (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) :
    (1 : K) ∈ J ⊤ := by
  obtain ⟨T, -, -, ⟨f, hf, f0⟩, e⟩ := exists_finite_spanIn_eq (isOpenSubspace_self hW) hJ (hV.top hW)
  rw [e]
  have := smul_mem (span (⊤ : Subalgebra k K) T) (⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) (subset_span hf)
  have e : ((⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) • f : K) = 1 := by
    show f⁻¹ * f = 1; exact inv_mul_cancel₀ f0
  rw [e] at this; exact this

theorem isCosupportedIn_self {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsOpenSubspace W W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) : Desingularization.LogRegularModels.IsCosupportedIn W J J :=
  fun R hR f hf => ⟨subset_of_isIdealSheaf hW hJ hR hf, 1, by rw [pow_one]; exact subset_span hf⟩

variable {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem one_mem_pull_of_one_mem {R : Subalgebra k K} (hR : R ∈ F.X) (h : (1 : K) ∈ F.π R) : (1 : K) ∈ Desingularization.LogRegularModels.pullback F.X F.π R :=
  subset_span ⟨R, hR, dominates_refl R, h⟩

theorem one_mem_of_isQuasiCoherent_of_one_mem_pi {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {R} (hR : R ∈ F.X) (h : (1 : K) ∈ F.π R) : (1 : K) ∈ J R :=
  one_mem_of_one_mem_rad (spanIn_eq_self_of_isIdealSheaf (isOpenSubspace_self F.var) hJ.1 hR) (hJ.2.2 R hR (one_mem_pull_of_one_mem hR h))

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties
