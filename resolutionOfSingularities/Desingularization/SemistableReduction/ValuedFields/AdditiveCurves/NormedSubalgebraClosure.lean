import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DenseSubalgebraConnectedness
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {C M : Type u} [NormedField C] [NormedField M] [IsUltrametricDist M] [NormedAlgebra C M]

@[instance_reducible] noncomputable def normedSubalgebra (C₁ : IntermediateField C M) : NormedAlgebra C₁ M where
  norm_smul_le c m := by rw [Algebra.smul_def, norm_mul]; rfl

attribute [local instance] normedSubalgebra in
@[instance_reducible] noncomputable def normedSubalgebraClosure (C₁ : IntermediateField C M) (E : IntermediateField C₁ M) :
    NormedAlgebra C E :=
  { norm_smul_le := fun c m => by
      show ‖((c • m : E) : M)‖ ≤ ‖c‖ * ‖(m : M)‖
      rw [IntermediateField.coe_smul]; exact norm_smul_le c (m : M) }

theorem isConnectedAt_mono (hAm : amalgamation.{u}) {K K' : IntermediateField C M} (h : K ≤ K')
    (hK' : IsConnectedAt C K') : IsConnectedAt C K :=
  isConnectedAt_of_le hAm (IntermediateField.inclusion h) (fun _ => rfl) hK'

variable (C M) in
def analyticRing (S : Set M) : IntermediateField C M :=
  (_root_.algebraicClosure (IntermediateField.adjoin C S) M).restrictScalars C

theorem mem_algClosureIn {S : Set M} {x : M} : x ∈ analyticRing C M S ↔ IsAlgebraic (IntermediateField.adjoin C S) x :=
  mem_algebraicClosure_iff

set_option synthInstance.maxHeartbeats 400000 in
theorem isAlgClosed_algClosureIn [IsAlgClosed M] (S : Set M) : IsAlgClosed (analyticRing C M S) :=
  (inferInstance : IsAlgClosure (IntermediateField.adjoin C S)
    (_root_.algebraicClosure (IntermediateField.adjoin C S) M)).isAlgClosed

theorem isAlgebraic_subfield_mono {S T : Subfield M} (h : S ≤ T) {x : M} (hx : IsAlgebraic S x) :
    IsAlgebraic T x := by
  obtain ⟨q, hq, h0⟩ := hx
  refine ⟨q.map (Subfield.inclusion h), ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hq
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map] at *
    exact h0

theorem isAlgebraic_toSubfield {K : IntermediateField C M} {x : M} :
    IsAlgebraic K x ↔ IsAlgebraic K.toSubfield x := Iff.rfl

variable (C) in
def closure (L : IntermediateField C M) : IntermediateField C M :=
  L.toSubfield.topologicalClosure.toIntermediateField
    (fun x => Subfield.le_topologicalClosure _ (L.algebraMap_mem x))

theorem coe_closure (L : IntermediateField C M) : (closure C L : Set M) = _root_.closure (L : Set M) := rfl

theorem le_closure (L : IntermediateField C M) : L ≤ closure C L := fun _ hx => subset_closure hx

theorem baseChange_closure {p : ℕ} (hCl : algebraicClosure.{u}) [CompleteSpace M] [IsAlgClosed M]
    (hC : BaseData p C) (L : IntermediateField C M) (hL : IsAlgClosed L) : BaseData p (closure C L) where
  cpl := (isClosed_closure (s := (L : Set M))).completeSpace_coe
  um := inferInstance
  ac := by
    have := hCl M L.toSubfield (closure C L).toSubfield hL rfl
    exact this
  chr := by
    have := hC.chr
    exact charP_of_injective_algebraMap (algebraMap C (closure C L)).injective p
  onto r hr := by
    obtain ⟨c, hc⟩ := hC.onto r hr
    exact ⟨algebraMap C (closure C L) c, by rw [norm_algebraMap', hc]⟩

theorem isConnectedAt_closure (hAm : amalgamation.{u}) (L : IntermediateField C M) (h : IsConnectedAt C L) :
    IsConnectedAt C (closure C L) := by
  refine isConnectedAt_of_dense hAm (IntermediateField.inclusion (le_closure L)) (fun _ => rfl) ?_ h
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hy : (y : M) ∈ _root_.closure (L : Set M) := y.2
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy ε hε
  exact ⟨IntermediateField.inclusion (le_closure L) ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, hd⟩

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
