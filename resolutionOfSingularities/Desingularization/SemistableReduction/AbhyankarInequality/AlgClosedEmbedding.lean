import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties
import Desingularization.SemistableReduction.AbhyankarInequality.SpectralValuation
import Desingularization.SemistableReduction.AbhyankarInequality.ValuationEquivTransfer
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions
open Desingularization.SemistableReduction.LocalMonomialization

theorem algClosedEmbeddingTransfer {k : Type u} [Field k] : LocalMonomialization.AlgClosedEmbeddingTransfer k := by
  intro K _ _ v hv
  obtain ⟨Ω, _, _, w, ι, hι⟩ := AlgClosedValuationExtension.exists_isAlgClosed_valuation_extension v hv.2.2
  let _ : Algebra k Ω := (ι.comp (algebraMap k K)).toAlgebra
  let ιa : K →ₐ[k] Ω := { ι with commutes' := fun c => rfl }
  let e := ιa.equivFieldRange
  have he : ∀ x, Desingularization.restrict w ιa.fieldRange (e x) = v x := fun x => hι x
  exact ⟨Ω, inferInstance, inferInstance, inferInstance, w, ιa.fieldRange,
    AlgClosedValuationExtension.isRankOneFunctionFieldValuation_map e he hv, e.trdeg_eq.symm, AlgClosedValuationExtension.monomialChartUniformization_map e.symm (AlgClosedValuationExtension.valuation_symm_apply e he)⟩

end Desingularization.SemistableReduction.ImmediateExtensions
