import Foliation.AllRanks.Global.LocalGoodness.NormalizedBlowupChartReduction

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem awayE_one (C : Subalgebra k E) : InvariantIdeals.awayIn C 1 = C := by
  apply le_antisymm
  · refine Algebra.adjoin_le (Set.union_subset (fun x hx ↦ hx) ?_)
    rintro x rfl
    simp only [inv_one, SetLike.mem_coe]
    exact C.one_mem
  · exact fun x hx ↦ Algebra.subset_adjoin (Or.inl hx)

theorem isIntegral_of_mem_normalize {K : Type u} [Field K] [Algebra k K] {B : Subalgebra k K} {x : K}
    (hx : x ∈ normalization B) : IsIntegral B x := by
  have hle : normalization B ≤ (integralClosure B K).restrictScalars k :=
    Algebra.adjoin_le fun y hy ↦ hy
  exact hle hx

theorem mem_normalize_of_mem {K : Type u} [Field K] [Algebra k K] {B : Subalgebra k K} {x : K} (hx : x ∈ B) :
    x ∈ normalization B :=
  Algebra.subset_adjoin (isIntegral_algebraMap (R := B) (A := K) (x := ⟨x, hx⟩))

theorem isIntegral_toE {K : IntermediateField k E} {B : Subalgebra k K} {x : K} (h : IsIntegral B x) :
    IsIntegral (Statement.mapToExtension K B) ((x : K) : E) := by
  let e : B →+* Statement.mapToExtension K B := (Subalgebra.equivMapOfInjective B K.val Subtype.val_injective).toRingEquiv.toRingHom
  let ψ : K →+* E := K.val.toRingHom
  have hc : (algebraMap (Statement.mapToExtension K B) E).comp e = ψ.comp (algebraMap B K) := by
    ext b; rfl
  exact IsIntegral.map_of_comp_eq e ψ hc h

theorem mem_fracE_toE {K : IntermediateField k E} {A : Subalgebra k K} (hA : IsAffineChart A) {x : E} (hx : x ∈ K) :
    x ∈ InvariantIdeals.fractionFieldIn (Statement.mapToExtension K A) := by
  obtain ⟨a, ha, b, hb, -, hab⟩ := hA.2.1 ⟨x, hx⟩
  have : x = ((a : K) : E) / ((b : K) : E) := by
    rw [← IntermediateField.coe_div, ← hab]
  rw [this]
  exact div_mem (IntermediateField.subset_adjoin _ _ (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))
    (IntermediateField.subset_adjoin _ _ (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩))

theorem quotient_mem_adjoin_quotients_of_mem_span {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K} {s f : K}
    (hf : f ∈ Submodule.span A S) : f / s ∈ Algebra.adjoin k ((A : Set K) ∪ (fun g ↦ g / s) '' S) := by
  refine Submodule.span_induction (p := fun y _ ↦ y / s ∈ Algebra.adjoin k ((A : Set K) ∪ (fun g ↦ g / s) '' S))
    (fun y hy ↦ Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)) ?_ ?_ ?_ hf
  · simp
  · intro y z _ _ hy hz
    rw [add_div]; exact add_mem hy hz
  · intro a y _ hy
    simp only [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact mul_mem (Algebra.subset_adjoin (Or.inl a.2)) hy

section Chart

variable {K : IntermediateField k E} [Desingularization.PerfectBaseField k]

theorem blc_le_normalizedBlowupChart_and_isIntegral {A : Subalgebra k K} (hA : IsAffineChart A) {c : IdealSheaf k K} {S : Set K}
    (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn A c S) {s : K} (hs : s ∈ S) :
    Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) ≤ InvariantIdeals.normalizedBlowupChart (Statement.mapToExtension K A) (InvariantIdeals.sectionsOnPiece K c A) ((s : K) : E) ∧
    ∀ y ∈ InvariantIdeals.normalizedBlowupChart (Statement.mapToExtension K A) (InvariantIdeals.sectionsOnPiece K c A) ((s : K) : E), IsIntegral (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s)) y := by
  set B := Algebra.adjoin k ((A : Set K) ∪ (fun g ↦ g / s) '' S) with hBdef
  have hSon : ∀ g ∈ S, ((g : K) : E) ∈ InvariantIdeals.sectionsOnPiece K c A := fun g hg ↦
    ⟨g, hS.1 hg, fun R hR ↦ by rw [hS.2 R hR]; exact Submodule.subset_span hg, rfl⟩
  have hBle : Statement.mapToExtension K B ≤ InvariantIdeals.blowupChart (Statement.mapToExtension K A) (InvariantIdeals.sectionsOnPiece K c A) ((s : K) : E) := by
    rw [show Statement.mapToExtension K B = Algebra.adjoin k (K.val '' ((A : Set K) ∪ (fun g ↦ g / s) '' S)) from AlgHom.map_adjoin _ _]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨x, hx | ⟨g, hg, rfl⟩, rfl⟩
    · exact Or.inl (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)
    · refine Or.inr ⟨((g : K) : E), hSon g hg, ?_⟩
      simp
  have hblE : InvariantIdeals.blowupChart (Statement.mapToExtension K A) (InvariantIdeals.sectionsOnPiece K c A) ((s : K) : E) ≤ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact Subalgebra.mem_map.2 ⟨x, mem_normalize_of_mem (Algebra.subset_adjoin (Or.inl hx)), rfl⟩
    · rintro _ ⟨_, ⟨f, hfA, hfc, rfl⟩, rfl⟩
      have hfS : f ∈ Submodule.span A S := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).span_local.2 fun R hR ↦ by
        rw [← hS.2 R hR]; exact hfc R hR
      refine Subalgebra.mem_map.2 ⟨f / s, mem_normalize_of_mem (quotient_mem_adjoin_quotients_of_mem_span hfS), ?_⟩
      simp
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · show ((x : K) : E) ∈ integralClosure _ E
      exact KummerCharts.isIntegral_mono_subalgebra hBle (isIntegral_toE (isIntegral_of_mem_normalize hx))
    · exact mem_fracE_toE hA x.2
  · exact KummerCharts.isIntegral_mono_subalgebra hblE hy.1

end Chart

end Foliation.AllRanks.Global.LocalGoodness
