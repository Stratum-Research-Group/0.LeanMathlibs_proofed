import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TensorSpectrumDenseRange
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {C M : Type u} [NormedField C] [NormedField M] [IsUltrametricDist M] [NormedAlgebra C M]

@[instance_reducible] noncomputable def normedAlgebraIntermediateField (C₁ : IntermediateField C M) : NormedAlgebra C₁ M where
  norm_smul_le c m := by rw [Algebra.smul_def, norm_mul]; rfl

attribute [local instance] normedAlgebraIntermediateField in
@[instance_reducible] noncomputable def normedAlgebraOfIntermediateFieldTower (C₁ : IntermediateField C M) (E : IntermediateField C₁ M) :
    NormedAlgebra C E :=
  { norm_smul_le := fun c m => by
      show ‖((c • m : E) : M)‖ ≤ ‖c‖ * ‖(m : M)‖
      rw [IntermediateField.coe_smul]; exact norm_smul_le c (m : M) }

theorem isConnectedTensorSpectrum_of_le (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) {K K' : IntermediateField C M} (h : K ≤ K')
    (hK' : IsConnectedTensorSpectrum C K') : IsConnectedTensorSpectrum C K :=
  isConnected_tensorSpectrum_of_isometry hAm (IntermediateField.inclusion h) (fun _ => rfl) hK'

variable (C M) in
def relativeAlgebraicClosure (S : Set M) : IntermediateField C M :=
  (algebraicClosure (IntermediateField.adjoin C S) M).restrictScalars C

theorem mem_relativeAlgebraicClosure_iff {S : Set M} {x : M} : x ∈ relativeAlgebraicClosure C M S ↔ IsAlgebraic (IntermediateField.adjoin C S) x :=
  mem_algebraicClosure_iff

set_option synthInstance.maxHeartbeats 400000 in
theorem isAlgClosed_relativeAlgebraicClosure [IsAlgClosed M] (S : Set M) : IsAlgClosed (relativeAlgebraicClosure C M S) :=
  (inferInstance : IsAlgClosure (IntermediateField.adjoin C S)
    (algebraicClosure (IntermediateField.adjoin C S) M)).isAlgClosed

theorem isAlgebraic_of_subfield_le {S T : Subfield M} (h : S ≤ T) {x : M} (hx : IsAlgebraic S x) :
    IsAlgebraic T x := by
  obtain ⟨q, hq, h0⟩ := hx
  refine ⟨q.map (Subfield.inclusion h), ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hq
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map] at *
    exact h0

theorem isAlgebraic_intermediateField_iff_toSubfield {K : IntermediateField C M} {x : M} :
    IsAlgebraic K x ↔ IsAlgebraic K.toSubfield x := Iff.rfl

variable (C) in
def intermediateFieldClosure (L : IntermediateField C M) : IntermediateField C M :=
  L.toSubfield.topologicalClosure.toIntermediateField
    (fun x => Subfield.le_topologicalClosure _ (L.algebraMap_mem x))

theorem coe_intermediateFieldClosure (L : IntermediateField C M) : (intermediateFieldClosure C L : Set M) = closure (L : Set M) := rfl

theorem le_intermediateFieldClosure (L : IntermediateField C M) : L ≤ intermediateFieldClosure C L := fun _ hx => subset_closure hx

theorem isCompleteAlgClosedBase_intermediateFieldClosure {p : ℕ} (hCl : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u}) [CompleteSpace M] [IsAlgClosed M]
    (hC : IsCompleteAlgClosedBase p C) (L : IntermediateField C M) (hL : IsAlgClosed L) : IsCompleteAlgClosedBase p (intermediateFieldClosure C L) where
  cpl := (isClosed_closure (s := (L : Set M))).completeSpace_coe
  um := inferInstance
  ac := by
    have := hCl M L.toSubfield (intermediateFieldClosure C L).toSubfield hL rfl
    exact this
  chr := by
    have := hC.chr
    exact charP_of_injective_algebraMap (algebraMap C (intermediateFieldClosure C L)).injective p
  onto r hr := by
    obtain ⟨c, hc⟩ := hC.onto r hr
    exact ⟨algebraMap C (intermediateFieldClosure C L) c, by rw [norm_algebraMap', hc]⟩

theorem isConnectedTensorSpectrum_intermediateFieldClosure (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (L : IntermediateField C M) (h : IsConnectedTensorSpectrum C L) :
    IsConnectedTensorSpectrum C (intermediateFieldClosure C L) := by
  refine isConnectedTensorSpectrum_of_denseRange hAm (IntermediateField.inclusion (le_intermediateFieldClosure L)) (fun _ => rfl) ?_ h
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hy : (y : M) ∈ closure (L : Set M) := y.2
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy ε hε
  exact ⟨IntermediateField.inclusion (le_intermediateFieldClosure L) ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, hd⟩

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
