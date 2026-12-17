import Desingularization.SemistableReduction.StableCharts.GaussShiftContraction
import Desingularization.SemistableReduction.StableCharts.ThetaPushOnChartHenselization
import Desingularization.SemistableReduction.StableCharts.GaussTupleIsometry
import Desingularization.SemistableReduction.StableCharts.AppendExponents
import Desingularization.SemistableReduction.StableCharts.ExtraVariablesGaussTuple
import Desingularization.SemistableReduction.StableCharts.AdjoinTupleTranscendenceDegree
import Desingularization.SemistableReduction.StableCharts.TorusFamilies
import Desingularization.SemistableReduction.StableCharts.AppendSlope
import Desingularization.SemistableReduction.StableCharts.FieldRangeOfGaussTuple
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem fg_of_monomialChart (C : MonomialChart (normValuation Ω) K) : K.FG := by
  obtain ⟨B, ⟨⟨s, hs⟩, -, hK⟩, -⟩ := C.aff
  refine ⟨s, le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    have hxB : x ∈ B := hs ▸ Algebra.subset_adjoin hx
    exact (hK x).2 ⟨x, hxB, 1, B.one_mem, (div_one x).symm⟩
  · intro f hf
    obtain ⟨g, hg, h, hh, rfl⟩ := (hK f).1 hf
    rw [← hs] at hg hh
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin k _ hg)
      (IntermediateField.algebra_adjoin_le_adjoin k _ hh)

theorem trdeg_adjoinTuple_sup_fieldRange_finite (Y : PushedEmbedding X) :
    Algebra.trdeg k ↥(adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange :
      IntermediateField k Ω) < Cardinal.aleph0 := by
  have hL : Algebra.trdeg k Y.Q.fieldRange < Cardinal.aleph0 := by
    rw [JacobianBound.trdeg_fieldRange]; exact ChartCast.trdeg_adjoinTuple_lt_alephZero (PushedEmbedding.finite_trdeg X) _
  have hG : (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c))).FG :=
    fg_sup (fg_sup (fg_of_monomialChart X.C₁) (fg_adjoin_of_finite (finite_range a)))
      (fg_adjoin_of_finite (finite_range _))
  rw [sup_comm]
  exact PushedEmbedding.trdeg_sup_finite_of_fg _ _ hL hG

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
