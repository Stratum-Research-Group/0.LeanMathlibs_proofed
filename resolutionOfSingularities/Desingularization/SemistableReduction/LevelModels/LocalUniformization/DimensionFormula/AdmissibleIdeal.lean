import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isOpenSubspace_self_of_isSeparatedVariety {W : ModelSpace vk K} (hW : IsSeparatedVariety W) : IsOpenSubspace W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  have hR' := hR
  rw [e] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  exact ⟨A, hc A hA, hRA, fun x hx => by rw [e]; exact Set.mem_iUnion₂.2 ⟨A, hA, hx⟩⟩

theorem exists_finite_span_eq {W : ModelSpace vk K} (hW : IsOpenSubspace W W) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) {R} (hR : R ∈ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T := by
  obtain ⟨A, a, b, c⟩ := hW.2 R hR
  obtain ⟨T, t1, t2, t3, t4⟩ := hJ A a c
  refine ⟨T, t1, t2.trans ?_, t3, t4 R b⟩
  obtain ⟨p, -, rfl⟩ := b
  exact le_localizationAt A p

theorem apply_subset {W : ModelSpace vk K} (hW : IsOpenSubspace W W) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) {R} (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_span_eq hW hJ hR
  rw [e]; exact mem_of_mem_span_of_subset a

theorem span_apply_eq {W : ModelSpace vk K} (hW : IsOpenSubspace W W) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) {R} (hR : R ∈ W) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (J R) = J R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_span_eq hW hJ hR
  rw [e]; unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [span_span]

theorem one_mem_of_one_mem_radical {R : Subalgebra vk.integer K} {I : Set K} (hs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I = I) (h : (1 : K) ∈ radical R I) : (1 : K) ∈ I := by
  obtain ⟨-, n, hn⟩ := h
  rw [one_pow, hs] at hn; exact hn

theorem one_mem_of_isUnitIn_mem {R : Subalgebra vk.integer K} {I : Set K} (hs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I = I) {f : K} (hf : f ∈ I) (u : IsUnitIn R f) :
    (1 : K) ∈ I := by
  rw [← hs]
  have := smul_mem (Submodule.span R I) (⟨f⁻¹, u.2.2⟩ : R) (subset_span hf)
  have e : ((⟨f⁻¹, u.2.2⟩ : R) • f : K) = 1 := by show f⁻¹ * f = 1; exact inv_mul_cancel₀ u.2.1
  rw [e] at this; exact this

theorem isAdmissibleIdeal_of_subset {j} {F : EquivariantVarietyWithBoundary vk K j} {V W : ModelSpace vk K} {J : IdealSheaf vk K} (h : F.IsAdmissibleIdeal W J) (s : V ⊆ W) :
    F.IsAdmissibleIdeal V J :=
  ⟨fun A a b => h.1 A a (b.trans s), fun A a g b => h.2.1 A a g (b.trans s), fun R hR => h.2.2 R (s hR)⟩

theorem isLocalSubalgebra_of_isSeparatedVariety (hB : SpecLocalizationProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R} (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, b, -⟩ := (isOpenSubspace_self_of_isSeparatedVariety hW).2 R hR
  exact (hB.spec_iff.1 b).1

theorem isPoint_of_isSeparatedVariety {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, a, b, -⟩ := (isOpenSubspace_self_of_isSeparatedVariety hW).2 R hR
  exact ⟨A, a, b⟩

theorem dominates_refl (R : Subalgebra vk.integer K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem one_mem_apply_top (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) :
    (1 : K) ∈ J ⊤ := by
  obtain ⟨T, -, -, ⟨f, hf, f0⟩, e⟩ := exists_finite_span_eq (isOpenSubspace_self_of_isSeparatedVariety hW) hJ (hV.top hW)
  rw [e]
  have := smul_mem (Submodule.span (⊤ : Subalgebra vk.integer K) T) (⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra vk.integer K)) (subset_span hf)
  have e : ((⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra vk.integer K)) • f : K) = 1 := by
    show f⁻¹ * f = 1; exact inv_mul_cancel₀ f0
  rw [e] at this; exact this

theorem isCosupportedIn_self {W : ModelSpace vk K} (hW : IsOpenSubspace W W) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) : IsCosupportedIn W J J :=
  fun R hR f hf => ⟨apply_subset hW hJ hR hf, 1, by rw [pow_one]; exact subset_span hf⟩

variable {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem one_mem_pullback_of_one_mem_boundaryIdeal {R : Subalgebra vk.integer K} (hR : R ∈ F.X) (h : (1 : K) ∈ F.π R) : (1 : K) ∈ pullback F.X F.π R :=
  subset_span ⟨R, hR, dominates_refl R, h⟩

theorem one_mem_of_one_mem_boundaryIdeal {J : IdealSheaf vk K} (hJ : F.IsAdmissibleIdeal F.X J) {R} (hR : R ∈ F.X) (h : (1 : K) ∈ F.π R) : (1 : K) ∈ J R :=
  one_mem_of_one_mem_radical (span_apply_eq (isOpenSubspace_self_of_isSeparatedVariety F.var) hJ.1 hR) (hJ.2.2 R hR (one_mem_pullback_of_one_mem_boundaryIdeal hR h))

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties
