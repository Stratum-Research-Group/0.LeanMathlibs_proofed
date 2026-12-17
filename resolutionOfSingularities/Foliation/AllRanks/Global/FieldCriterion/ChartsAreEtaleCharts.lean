import Foliation.AllRanks.Global.FieldCriterion.Statements

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem awayE_one (B : Subalgebra k E) : Stages.awayE B 1 = B := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    rcases hx with hx | hx
    · exact hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx, inv_one]
      exact B.one_mem
  · intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)

theorem isEtaleOver_refl (B : Subalgebra k E) : Stages.IsEtaleOver B B := by
  refine ⟨le_refl B, ?_⟩
  have h : (Subalgebra.inclusion (le_refl B)).toRingHom.toAlgebra = Algebra.id B :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  rw [h]
  infer_instance

theorem one_not_mem_idealSet {B : Subalgebra k E} (Q : Ideal B) (hQ : Q.IsPrime) : (1 : E) ∉ Stages.idealSet Q := by
  rintro ⟨y, hy, hy1⟩
  have : y = 1 := Subtype.ext hy1
  rw [this] at hy
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 hy)

theorem isEtaleOverAt_idealSet_refl {B : Subalgebra k E} (Q : Ideal B) (hQ : Q.IsPrime) : Stages.IsEtaleOverAt B B (Stages.idealSet Q) := by
  refine ⟨le_refl B, 1, B.one_mem, one_not_mem_idealSet Q hQ, ?_⟩
  rw [awayE_one]
  exact isEtaleOver_refl B

theorem autImage_refl (K : IntermediateField k E) (B : Subalgebra k E) : Stages.autImage K (AlgEquiv.refl) B = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem idealSet_inter_subalgebra {B : Subalgebra k E} (Q : Ideal B) : Stages.idealSet Q ∩ (B : Set E) = Stages.idealSet Q := by
  apply Set.inter_eq_left.2
  rintro _ ⟨y, -, rfl⟩
  exact y.2

theorem isEtaleChart_of_isNormalDomE (K : IntermediateField k E) (CS : Stages.ChartFamily k E) (c : CS.ι)
    (hN : Stages.IsNormalDomE (CS.chart c)) (hK : ∀ a : K, (a : E) ∈ Stages.fracE (CS.chart c)) :
    Stages.IsEtaleChart K CS (CS.chart c) := by
  refine ⟨hN, hK, fun Q hQ => ⟨c, AlgEquiv.refl, CS.chart c, Q, hQ, le_refl _, ?_, hN, idealSet_inter_subalgebra Q, isEtaleOverAt_idealSet_refl Q hQ, ?_⟩⟩
  · rw [autImage_refl]
  · rw [autImage_refl]
    exact isEtaleOverAt_idealSet_refl Q hQ

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem fracE_of_isCoveredPair {Good : Stages.CoverGoodness k E} {V Y : Model k K} {CS : Stages.ChartSystem k E K}
    (hCP : Stages.IsCoveredPair K Good F X π V Y CS) (c : CS.ι) (a : K) : (a : E) ∈ Stages.fracE (CS.chart c) := by
  obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := hCP
  obtain ⟨hch, -, hadm, -, -, hAB, -, -⟩ := hc c
  obtain ⟨x, hx, y, hy, hy0, hxy⟩ := hch.2.1 a
  have hle : Statement.mapToExtension K (CS.base c) ≤ CS.chart c := hadm.1.trans hAB
  refine ⟨(x : E), hle ⟨x, hx, rfl⟩, (y : E), hle ⟨y, hy, rfl⟩, ?_, ?_⟩
  · intro h
    exact hy0 (Subtype.ext h)
  · rw [hxy]
    simp

theorem isEtaleChart_of_isCoveredPair {Good : Stages.CoverGoodness k E} {V Y : Model k K} {CS : Stages.ChartSystem k E K}
    (hCP : Stages.IsCoveredPair K Good F X π V Y CS) (c : CS.ι) : Stages.IsEtaleChart K CS.toChartFamily (CS.chart c) := by
  have hN : Stages.IsNormalDomE (CS.chart c) := by
    obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := hCP
    exact (hc c).2.2.2.2.2.2.1
  exact isEtaleChart_of_isNormalDomE K CS.toChartFamily c hN (fracE_of_isCoveredPair K F X π hCP c)

theorem isEtaleChart_and_derivation_preserves_of_isResolutionOutput {V Y : Model k K} {CS : Stages.ChartSystem k E K} {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V Y CS) (hS : IsResolutionOutput K F X π Y CS S) :
    KummerChartDerivationsPreserveTower K F X π CS S := by
  obtain ⟨-, h0, -, -, -, -, -, h4, -⟩ := hS
  intro c
  have hEt : Stages.IsEtaleChart K (S.charts 0) (CS.chart c) := by
    rw [h0]
    exact isEtaleChart_of_isCoveredPair K F X π hCP c
  exact ⟨hEt, fun θ hθ i hi Bi hBi hle => h4 (CS.chart c) hEt θ hθ i hi Bi hBi hle⟩

end Foliation.AllRanks.Global.FieldCriterion
