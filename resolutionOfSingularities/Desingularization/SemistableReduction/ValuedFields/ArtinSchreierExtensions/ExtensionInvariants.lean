import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.CompositumNorm
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationTransport
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.TransportAlongEquiv
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

theorem exists_valuation_extension_invariants {k : Type u} [Field k] : LocalUniformization.ambient k := by
  intro K _ _ v hv
  obtain ⟨Ω, _, _, w, ι, hι⟩ := AmbientCompletion.exists_extension v hv.2.2
  let _ : Algebra k Ω := (ι.comp (algebraMap k K)).toAlgebra
  let ιa : K →ₐ[k] Ω := { ι with commutes' := fun c => rfl }
  let e := ιa.equivFieldRange
  have he : ∀ x, restrict w ιa.fieldRange (e x) = v x := fun x => hι x
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, w, ιa.fieldRange,
    AmbientCompletion.isFunctionField_map e he hv, e.trdeg_eq.symm, fun h => ?_⟩
  have hc : w.comap (algebraMap k Ω) = v.comap (algebraMap k K) :=
    Valuation.ext fun c => hι (algebraMap k K c)
  rw [hc] at h
  exact Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.Transport.hasLocalUniformizationMonomialDenominators_map e.symm (AmbientCompletion.symm e he) h

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
