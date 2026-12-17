import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.IntermediateFieldData
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem eval_mem_sup (H : Subfield K) {F : K[X]} (hF : MemInverseSet H F) (t : K) :
    F.eval t ∈ H ⊔ Subfield.closure {t} := by
  have hH : H ≤ H ⊔ Subfield.closure {t} := le_sup_left
  have ht : t ∈ H ⊔ Subfield.closure {t} :=
    le_sup_right (a := H) (Subfield.subset_closure (Set.mem_singleton t))
  rw [eval_eq_sum_range]
  exact Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (hH (hF i)) (Subfield.pow_mem _ ht _)

theorem isUnit_factors {g μ ν : K[X]} (h : g = μ * ν) (hμ : finiteSum μ 1) (hν : finiteSum ν 1) {θ : K} (hθ : ‖θ‖ ≤ 1)
    (hμ0 : μ.eval θ = 0) (hd : ‖(derivative g).eval θ‖ = 1) :
    ‖ν.eval θ‖ = 1 ∧ ‖(derivative μ).eval θ‖ = 1 := by
  have e : (derivative g).eval θ = (derivative μ).eval θ * ν.eval θ := by
    rw [h, derivative_mul, eval_add, eval_mul, eval_mul, hμ0, zero_mul, add_zero]
  rw [e, norm_mul] at hd
  have h1 := norm_eval_le (seminorm_derivative hμ) hθ
  have h2 := norm_eval_le hν hθ
  constructor <;> nlinarith [norm_nonneg ((derivative μ).eval θ), norm_nonneg (ν.eval θ)]

theorem residue_eval_congr {F : K[X]} (hF : finiteSum F 1) {θ θ' : K} (h1 : ‖θ‖ ≤ 1) (h1' : ‖θ'‖ ≤ 1)
    (hres : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ' = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ) : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (F.eval θ') = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (F.eval θ) := by
  rw [residue_eval hF h1, residue_eval hF h1', hres]

theorem isNear_of_residue {θ θ' : K} (h1 : ‖θ‖ ≤ 1) (h1' : ‖θ'‖ ≤ 1) (hres : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ' = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ) :
    ‖θ' - θ‖ < 1 := (residue_eq_residue_iff h1' h1).1 hres

theorem sup_eq_span (H : Subfield K) {μ1 : K[X]} (hm : μ1.Monic) (hμH : MemInverseSet H μ1) {θ' : K}
    (h0 : μ1.eval θ' = 0) :
    ((H ⊔ Subfield.closure {θ'} : Subfield K) : Set K) =
      {z | ∃ F : K[X], MemInverseSet H F ∧ F.degree < μ1.natDegree ∧ F.eval θ' = z} := by
  ext z
  constructor
  · intro hz
    exact repr_of_root H hm hμH h0 z hz
  · rintro ⟨F, hF, -, rfl⟩
    exact eval_mem_sup H hF θ'

variable [CompleteSpace K]

theorem sup_isClosed (H : Subfield K) (hH : IsClosed (H : Set K)) {μ1 : K[X]} (hm : μ1.Monic)
    (hμH : MemInverseSet H μ1) {θ θ' : K} (hint : IsIntegral (residueSet H) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ))
    (hd : μ1.natDegree = (minpoly (residueSet H) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ)).natDegree) (h0 : μ1.eval θ' = 0)
    (h1' : ‖θ'‖ ≤ 1) (hres : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ' = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ) :
    IsClosed ((H ⊔ Subfield.closure {θ'} : Subfield K) : Set K) := by
  rw [sup_eq_span H hm hμH h0]
  exact isClosed_span H hH θ' _ fun F hF hFd => isOrthogonal H hint h1' hres hF (hd ▸ hFd)

theorem root_mem_span (H : Subfield K) (hH : IsClosed (H : Set K)) {μ0 μ1 : K[X]} {θ θ' : K}
    (hint : IsIntegral (residueSet H) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ)) (hm0 : μ0.Monic) (hH0 : MemInverseSet H μ0) (h10 : finiteSum μ0 1)
    (hr0 : μ0.eval θ = 0) (hd0 : ‖(derivative μ0).eval θ‖ = 1) (hm1 : μ1.Monic) (hH1 : MemInverseSet H μ1)
    (hr1 : μ1.eval θ' = 0) (hd1 : μ1.natDegree = (minpoly (residueSet H) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ)).natDegree)
    (h1 : ‖θ‖ ≤ 1) (h1' : ‖θ'‖ ≤ 1) (hres : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ' = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ) :
    θ ∈ H ⊔ Subfield.closure {θ'} := by
  set W := H ⊔ Subfield.closure {θ'}
  have hW : IsClosed (W : Set K) := sup_isClosed H hH hm1 hH1 hint hd1 hr1 h1' hres
  have hHW' : H ≤ W := le_sup_left
  have hHW : MemInverseSet W μ0 := fun i => hHW' (hH0 i)
  have hθ'W : θ' ∈ W := le_sup_right (a := H) (Subfield.subset_closure (Set.mem_singleton θ'))
  have e0 : ‖μ0.eval θ'‖ < 1 := by
    have := residue_eval_congr h10 h1 h1' hres
    rw [hr0, residue_zero] at this
    exact (residue_eq_zero_iff (norm_eval_le h10 h1')).1 this
  have e1 : ‖(derivative μ0).eval θ'‖ = 1 := by
    have := residue_eval_congr (seminorm_derivative h10) h1 h1' hres
    have hne : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction ((derivative μ0).eval θ) ≠ 0 :=
      (residue_ne_zero_iff (norm_eval_le (seminorm_derivative h10) h1)).2 hd0
    rw [← this] at hne
    exact (residue_ne_zero_iff (norm_eval_le (seminorm_derivative h10) h1')).1 hne
  obtain ⟨r, hrW, hr, hrt⟩ := exists_root_near W hW hm0 hHW h10 hθ'W h1' e0 e1
  have hrθ : ‖r - θ‖ < 1 := by
    have hsplit : r - θ = (r - θ') + (θ' - θ) := by ring
    rw [hsplit]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt hrt (isNear_of_residue h1 h1' hres))
  have hreq := root_unique h10 h1 hr0 hr hd0 hrθ
  rw [← hreq]
  exact hrW

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
