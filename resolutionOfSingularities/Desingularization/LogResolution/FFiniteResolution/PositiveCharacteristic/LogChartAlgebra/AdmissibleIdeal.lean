import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isOpenIn_self {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  have hR' := hR
  rw [e] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  exact ⟨A, hc A hA, hRA, fun x hx => by rw [e]; exact Set.mem_iUnion₂.2 ⟨A, hA, hx⟩⟩

theorem exists_finite_eq_spanIn {W : BirationalSpace k K} (hW : IsOpenIn W W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = spanIn R T := by
  obtain ⟨A, a, b, c⟩ := hW.2 R hR
  obtain ⟨T, t1, t2, t3, t4⟩ := hJ A a c
  refine ⟨T, t1, t2.trans ?_, t3, t4 R b⟩
  obtain ⟨p, -, rfl⟩ := b
  exact le_localizationAt A p

theorem apply_subset_of_mem {W : BirationalSpace k K} (hW : IsOpenIn W W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_eq_spanIn hW hJ hR
  rw [e]; exact mem_of_mem_span_of_subset a

theorem spanIn_eq_self {W : BirationalSpace k K} (hW : IsOpenIn W W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    spanIn R (J R) = J R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_eq_spanIn hW hJ hR
  rw [e]; unfold spanIn; rw [span_span]

theorem one_mem_of_one_mem_radicalIn {R : Subalgebra k K} {I : Set K} (hs : spanIn R I = I) (h : (1 : K) ∈ radicalIn R I) : (1 : K) ∈ I := by
  obtain ⟨-, n, hn⟩ := h
  rw [one_pow, hs] at hn; exact hn

theorem one_mem_of_isUnitIn_mem {R : Subalgebra k K} {I : Set K} (hs : spanIn R I = I) {f : K} (hf : f ∈ I) (u : IsUnitIn R f) :
    (1 : K) ∈ I := by
  rw [← hs]
  have := smul_mem (span R I) (⟨f⁻¹, u.2.2⟩ : R) (subset_span hf)
  have e : ((⟨f⁻¹, u.2.2⟩ : R) • f : K) = 1 := by show f⁻¹ * f = 1; exact inv_mul_cancel₀ u.2.1
  rw [e] at this; exact this

theorem isAdmissibleIdeal_mono {j} {F : TorusVarietyWithBoundary k K j} {V W : BirationalSpace k K} {J : IdealSheaf k K} (h : F.IsAdmissibleIdeal W J) (s : V ⊆ W) :
    F.IsAdmissibleIdeal V J :=
  ⟨fun A a b => h.1 A a (b.trans s), fun A a g b => h.2.1 A a g (b.trans s), fun R hR => h.2.2 R (s hR)⟩

theorem isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R} (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, b, -⟩ := (isOpenIn_self hW).2 R hR
  exact (hB.spec_iff.1 b).1

theorem isPoint_of_mem {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, a, b, -⟩ := (isOpenIn_self hW).2 R hR
  exact ⟨A, a, b⟩

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem one_mem_apply_top (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) :
    (1 : K) ∈ J ⊤ := by
  obtain ⟨T, -, -, ⟨f, hf, f0⟩, e⟩ := exists_finite_eq_spanIn (isOpenIn_self hW) hJ (hV.top hW)
  rw [e]
  have := smul_mem (span (⊤ : Subalgebra k K) T) (⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) (subset_span hf)
  have e : ((⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) • f : K) = 1 := by
    show f⁻¹ * f = 1; exact inv_mul_cancel₀ f0
  rw [e] at this; exact this

theorem isCosupportedIn_self {W : BirationalSpace k K} (hW : IsOpenIn W W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) : IsCosupportedIn W J J :=
  fun R hR f hf => ⟨apply_subset_of_mem hW hJ hR hf, 1, by rw [pow_one]; exact subset_span hf⟩

variable {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem one_mem_pullback_of_one_mem_boundaryIdeal {R : Subalgebra k K} (hR : R ∈ F.X) (h : (1 : K) ∈ F.π R) : (1 : K) ∈ pullback F.X F.π R :=
  subset_span ⟨R, hR, dominates_refl R, h⟩

theorem one_mem_of_one_mem_boundaryIdeal {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {R} (hR : R ∈ F.X) (h : (1 : K) ∈ F.π R) : (1 : K) ∈ J R :=
  one_mem_of_one_mem_radicalIn (spanIn_eq_self (isOpenIn_self F.var) hJ.1 hR) (hJ.2.2 R hR (one_mem_pullback_of_one_mem_boundaryIdeal hR h))

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties
