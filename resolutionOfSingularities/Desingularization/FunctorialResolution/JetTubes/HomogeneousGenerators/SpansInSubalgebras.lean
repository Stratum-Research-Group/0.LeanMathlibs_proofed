import Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.CombinationSteps
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.HomogeneousGenerators

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_of_mem {R : Subalgebra k K} {T : Set K} {x : K} (hx : x ∈ T) : x ∈ _root_.Desingularization.LogRegularModels.spanIn R T := by
  rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1]
  exact Submodule.subset_span hx

theorem spanIn_mono_left {B R : Subalgebra k K} (h : B ≤ R) {T : Set K} {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn B T) :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R T := by
  rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul b y _ hy =>
    have hb := Submodule.smul_mem _ (⟨(b : K), h b.2⟩ : R) hy
    rw [Subalgebra.smul_def, smul_eq_mul] at hb ⊢
    exact hb

theorem spanIn_subset_of_subset {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ _root_.Desingularization.LogRegularModels.spanIn R T') :
    _root_.Desingularization.LogRegularModels.spanIn R T ⊆ _root_.Desingularization.LogRegularModels.spanIn R T' := by
  rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1] at h ⊢
  exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr h)

theorem spanIn_eq_of_le {B R : Subalgebra k K} (h : B ≤ R) {G S' : Set K} (e : _root_.Desingularization.LogRegularModels.spanIn B G = _root_.Desingularization.LogRegularModels.spanIn B S') :
    _root_.Desingularization.LogRegularModels.spanIn R G = _root_.Desingularization.LogRegularModels.spanIn R S' := by
  have key : ∀ {U V : Set K}, _root_.Desingularization.LogRegularModels.spanIn B U = _root_.Desingularization.LogRegularModels.spanIn B V →
      _root_.Desingularization.LogRegularModels.spanIn R U ⊆ _root_.Desingularization.LogRegularModels.spanIn R V := by
    intro U V hUV
    apply spanIn_subset_of_subset
    intro x hx
    apply spanIn_mono_left h
    rw [← hUV]
    exact mem_spanIn_of_mem hx
  exact Set.Subset.antisymm (key e) (key e.symm)

theorem spanIn_union_of_subset {R : Subalgebra k K} {E C : Set K} (h : E ⊆ _root_.Desingularization.LogRegularModels.spanIn R C) :
    _root_.Desingularization.LogRegularModels.spanIn R (E ∪ C) = _root_.Desingularization.LogRegularModels.spanIn R C := by
  rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1] at h
  rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1, _root_.Desingularization.LogRegularModels.spanIn.eq_1, Submodule.span_union, sup_eq_right.mpr (Submodule.span_le.mpr h)]

theorem spanIn_diff_zero {R : Subalgebra k K} (G : Set K) : _root_.Desingularization.LogRegularModels.spanIn R (G \ {0}) = _root_.Desingularization.LogRegularModels.spanIn R G := by
  rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1, _root_.Desingularization.LogRegularModels.spanIn.eq_1, Submodule.span_sdiff_singleton_zero]

theorem eq_zero_of_mem_spanIn_empty {R : Subalgebra k K} {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R (∅ : Set K)) : x = 0 := by
  rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1, Submodule.span_empty, Submodule.bot_coe, Set.mem_singleton_iff] at hx
  exact hx

theorem adjoin_div_le_of_subset {A : Subalgebra k K} {S S' : Set K} (s : K) (h : S' ⊆ _root_.Desingularization.LogRegularModels.spanIn A S) :
    Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S') ≤ Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S) := by
  apply Algebra.adjoin_le
  rintro x (hx | ⟨f, hf, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · have hf' := h hf
    clear hf
    rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1, SetLike.mem_coe] at hf'
    show f / s ∈ Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S)
    induction hf' using Submodule.span_induction with
    | mem y hy => exact Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
    | zero => rw [zero_div]; exact Subalgebra.zero_mem _
    | add y z _ _ hy hz => rw [add_div]; exact Subalgebra.add_mem _ hy hz
    | smul a y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2)) hy

theorem blowupChart_congr {A : Subalgebra k K} {S S' : Set K} (s : K) (e : _root_.Desingularization.LogRegularModels.spanIn A S = _root_.Desingularization.LogRegularModels.spanIn A S') :
    Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s = Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S' s := by
  rw [Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart.eq_1,
    Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart.eq_1]
  congr 1
  apply le_antisymm
  · apply adjoin_div_le_of_subset
    intro x hx
    rw [← e]
    exact mem_spanIn_of_mem hx
  · apply adjoin_div_le_of_subset
    intro x hx
    rw [e]
    exact mem_spanIn_of_mem hx

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R := by
  rw [_root_.Desingularization.LogRegularModels.spec.eq_1] at h
  obtain ⟨p, -, rfl⟩ := h
  rw [_root_.Desingularization.LogRegularModels.localizationAt.eq_1]
  intro a ha
  exact Algebra.subset_adjoin (Or.inl ha)

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

theorem comb_iff_mem_span {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {T : Set K} {z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} :
    IsCombinationOf R T z ↔ z ∈ Submodule.span R (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) '' T) := by
  rw [IsCombinationOf.eq_1]
  constructor
  · rintro ⟨E, _, y, d, hy, hd, rfl⟩
    refine Submodule.sum_mem _ (fun e _ => ?_)
    have he := Submodule.smul_mem (Submodule.span R (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) '' T)) (⟨d e, hd e⟩ : R)
      (Submodule.subset_span ⟨y e, hy e, rfl⟩)
    rw [Subalgebra.smul_def, smul_eq_mul] at he
    exact he
  · intro hz
    obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.mp hz
    refine ⟨Fin n, inferInstance, fun i => (g i).2.choose, fun i => f i, fun i => (g i).2.choose_spec.1,
      fun i => (f i).2, Finset.sum_congr rfl (fun i _ => ?_)⟩
    rw [Subalgebra.smul_def, smul_eq_mul, (g i).2.choose_spec.2]

theorem map_mem_span_of_mem_spanIn {B : Subalgebra k K} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {F : Type*} [FunLike F K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)]
    [RingHomClass F K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)] (φ : F) (hB : ∀ b ∈ B, φ b ∈ R) {T : Set K} {s : K} (hs : s ∈ _root_.Desingularization.LogRegularModels.spanIn B T) :
    φ s ∈ Submodule.span R (φ '' T) := by
  rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1, SetLike.mem_coe] at hs
  induction hs using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul b y _ hy =>
    have hb := Submodule.smul_mem _ (⟨φ b, hB b b.2⟩ : R) hy
    rw [Subalgebra.smul_def, smul_eq_mul] at hb
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact hb

theorem span_image_le_of_subset_spanIn {B : Subalgebra k K} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {F : Type*} [FunLike F K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)]
    [RingHomClass F K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)] (φ : F) (hB : ∀ b ∈ B, φ b ∈ R) {T T' : Set K} (h : T ⊆ _root_.Desingularization.LogRegularModels.spanIn B T') :
    Submodule.span R (φ '' T) ≤ Submodule.span R (φ '' T') := by
  rw [Submodule.span_le]
  rintro _ ⟨t, ht, rfl⟩
  exact map_mem_span_of_mem_spanIn φ hB (h ht)

theorem mem_span_range_iff {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {n : ℕ} (v : Fin n → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) {z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} :
    z ∈ Submodule.span R (Set.range v) ↔ ∃ d : Fin n → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K, (∀ j, d j ∈ R) ∧ z = ∑ j, d j * v j := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun j => c j, fun j => (c j).2, Finset.sum_congr rfl (fun j _ => ?_)⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨fun j => ⟨d j, hd j⟩, Finset.sum_congr rfl (fun j _ => ?_)⟩
    rw [Subalgebra.smul_def, smul_eq_mul]

end

end

end Desingularization.FunctorialResolution.JetTubes.HomogeneousGenerators
