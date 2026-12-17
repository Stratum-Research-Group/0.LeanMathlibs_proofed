import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.UnitMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.TwistOfGenerators
open scoped BigOperators
section
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.spanIn_eq_of_subset_of_subset {R : Subalgebra k K} {T T' : Set K} (h1 : T ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T') (h2 : T' ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T' := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  congr 1
  exact le_antisymm (Submodule.span_le.mpr h1) (Submodule.span_le.mpr h2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.mul_mem_spanIn {R : Subalgebra k K} {T : Set K} {x c : K} (hc : c ∈ R) (hx : x ∈ T) : c * x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T := by
  have e : c * x = (⟨c, hc⟩ : R) • x := rfl
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

section
variable {R : Subalgebra k K} {πR : Set K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.spanIn_twist_generators_eq (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates R πR) (v : Fin C.r → Kˣ) (hv : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (v i : K)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (v * C.e) a} ∪ Set.range C.y) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e a} ∪ Set.range C.y) := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.spanIn_eq_of_subset_of_subset
  · rintro f (⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩)
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_mul]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.mul_mem_spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_unitMonomial v hv a).1 (Or.inl ⟨a, ha, ha0, rfl⟩)
    · exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  · rintro f (⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩)
    · have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e a = (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v a)⁻¹ * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (v * C.e) a := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_mul, ← mul_assoc, inv_mul_cancel₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_ne_zero v a), one_mul]
      rw [e]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.mul_mem_spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_unitMonomial v hv a).2.2 (Or.inl ⟨a, ha, ha0, rfl⟩)
    · exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.nonUnitMonomialIdeal_twist (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates R πR) (v : Fin C.r → Kˣ) (hv : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (v i : K)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitMonomialIdeal R (v * C.e) C.Q = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitMonomialIdeal R C.e C.Q := by
  apply le_antisymm
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitMonomialIdeal, Ideal.span_le]
    rintro x ⟨a, ha, ha0, hx⟩
    have hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e a ∈ R := C.mem a ha
    have e : x = (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v a, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_unitMonomial v hv a).1⟩ : R) * ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e a, hm⟩ := by
      apply Subtype.ext
      show (x : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e a
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_mul]
      exact hx
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, ha, ha0, rfl⟩)
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitMonomialIdeal, Ideal.span_le]
    rintro x ⟨a, ha, ha0, hx⟩
    have hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (v * C.e) a ∈ R := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_mul]
      exact R.mul_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_unitMonomial v hv a).1 (C.mem a ha)
    have e : x = (⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v a)⁻¹, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_unitMonomial v hv a).2.2⟩ : R) * ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (v * C.e) a, hm⟩ := by
      apply Subtype.ext
      show (x : K) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v a)⁻¹ * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (v * C.e) a
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_mul, ← mul_assoc, inv_mul_cancel₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_ne_zero v a), one_mul]
      exact hx
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, ha, ha0, rfl⟩)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.twist (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates R πR) (v : Fin C.r → Kˣ) (hv : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (v i : K)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates R πR where
  r := C.r
  c := C.c
  e := v * C.e
  Q := C.Q
  y := C.y
  fg := C.fg
  sat := C.sat
  gen := C.gen
  mem := fun a ha => by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (v * C.e) a ∈ R
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_mul]; exact R.mul_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_unitMonomial v hv a).1 (C.mem a ha)
  yR := C.yR
  maxl := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (v * C.e) a} ∪ Set.range C.y)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.spanIn_twist_generators_eq C v hv]; exact C.maxl
  dimq := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.nonUnitMonomialIdeal_twist C v hv]; exact C.dimq
  dim := C.dim
  mono := fun m hm hm0 hπ => by
    obtain ⟨a, ha, u, hu, rfl⟩ := C.mono m hm hm0 hπ
    refine ⟨a, ha, u * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v a)⁻¹, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_mul hu (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_inv (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_unitMonomial v hv a)), ?_⟩
    show u * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e a = u * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v a)⁻¹ * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (v * C.e) a
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_mul, mul_assoc u, ← mul_assoc (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v a)⁻¹, inv_mul_cancel₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_ne_zero v a), one_mul]
  inj := fun a ha b hb u hu h => by
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (v * C.e) a = u * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (v * C.e) b at h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_mul] at h
    refine C.inj a ha b hb (u * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v b * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v a)⁻¹)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_mul hu (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_unitMonomial v hv b)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_inv (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_unitMonomial v hv a))) ?_
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e a = u * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v b * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v a)⁻¹ * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e b
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e a = (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v a)⁻¹ * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e a) := by
      rw [← mul_assoc, inv_mul_cancel₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_ne_zero v a), one_mul]
    rw [h2, h]; ring
  bdry := by
    obtain ⟨a₀, ha₀, hint, hrad⟩ := C.bdry
    refine ⟨a₀, ha₀, hint, ?_⟩
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R πR = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (v * C.e) a₀}
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.radicalIn_singleton_mul_of_isUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_unitMonomial v hv a₀)]; exact hrad

@[simp] theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.twist_units (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates R πR) (v : Fin C.r → Kˣ) (hv : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (v i : K)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.twist C v hv).e = v * C.e := rfl
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.TwistOfGenerators
