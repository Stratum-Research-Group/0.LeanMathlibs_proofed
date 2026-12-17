import Desingularization.SemistableReduction.WeightedGaussCompletion.SimpleRootSetup
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem eval_mem_sup_closure_singleton (H : Subfield K) {F : K[X]} (hF : CoeffsMem H F) (t : K) :
    F.eval t ∈ H ⊔ Subfield.closure {t} := by
  have hH : H ≤ H ⊔ Subfield.closure {t} := le_sup_left
  have ht : t ∈ H ⊔ Subfield.closure {t} :=
    le_sup_right (a := H) (Subfield.subset_closure (Set.mem_singleton t))
  rw [eval_eq_sum_range]
  exact Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (hH (hF i)) (Subfield.pow_mem _ ht _)

theorem norm_eval_eq_one_and_norm_derivative_eval_eq_one {g μ ν : K[X]} (h : g = μ * ν) (hμ : CoeffNormLe μ 1) (hν : CoeffNormLe ν 1) {θ : K} (hθ : ‖θ‖ ≤ 1)
    (hμ0 : μ.eval θ = 0) (hd : ‖(derivative g).eval θ‖ = 1) :
    ‖ν.eval θ‖ = 1 ∧ ‖(derivative μ).eval θ‖ = 1 := by
  have e : (derivative g).eval θ = (derivative μ).eval θ * ν.eval θ := by
    rw [h, derivative_mul, eval_add, eval_mul, eval_mul, hμ0, zero_mul, add_zero]
  rw [e, norm_mul] at hd
  have h1 := norm_eval_le_one (coeffNormLe_derivative hμ) hθ
  have h2 := norm_eval_le_one hν hθ
  constructor <;> nlinarith [norm_nonneg ((derivative μ).eval θ), norm_nonneg (ν.eval θ)]

theorem residue_eval_eq_of_residue_eq {F : K[X]} (hF : CoeffNormLe F 1) {θ θ' : K} (h1 : ‖θ‖ ≤ 1) (h1' : ‖θ'‖ ≤ 1)
    (hres : residue θ' = residue θ) : residue (F.eval θ') = residue (F.eval θ) := by
  rw [residue_eval hF h1, residue_eval hF h1', hres]

theorem norm_sub_lt_one_of_residue_eq {θ θ' : K} (h1 : ‖θ‖ ≤ 1) (h1' : ‖θ'‖ ≤ 1) (hres : residue θ' = residue θ) :
    ‖θ' - θ‖ < 1 := (residue_eq_residue_iff h1' h1).1 hres

theorem coe_sup_closure_eq_eval_degree_lt (H : Subfield K) {μ1 : K[X]} (hm : μ1.Monic) (hμH : CoeffsMem H μ1) {θ' : K}
    (h0 : μ1.eval θ' = 0) :
    ((H ⊔ Subfield.closure {θ'} : Subfield K) : Set K) =
      {z | ∃ F : K[X], CoeffsMem H F ∧ F.degree < μ1.natDegree ∧ F.eval θ' = z} := by
  ext z
  constructor
  · intro hz
    exact exists_eval_eq_of_mem_adjoin_root H hm hμH h0 z hz
  · rintro ⟨F, hF, -, rfl⟩
    exact eval_mem_sup_closure_singleton H hF θ'

variable [CompleteSpace K]

theorem isClosed_sup_closure_singleton (H : Subfield K) (hH : IsClosed (H : Set K)) {μ1 : K[X]} (hm : μ1.Monic)
    (hμH : CoeffsMem H μ1) {θ θ' : K} (hint : IsIntegral (residueSubfield H) (residue θ))
    (hd : μ1.natDegree = (minpoly (residueSubfield H) (residue θ)).natDegree) (h0 : μ1.eval θ' = 0)
    (h1' : ‖θ'‖ ≤ 1) (hres : residue θ' = residue θ) :
    IsClosed ((H ⊔ Subfield.closure {θ'} : Subfield K) : Set K) := by
  rw [coe_sup_closure_eq_eval_degree_lt H hm hμH h0]
  exact isClosed_setOf_eval_of_norm_coeff_le H hH θ' _ fun F hF hFd => norm_coeff_le_norm_eval H hint h1' hres hF (hd ▸ hFd)

theorem mem_sup_closure_of_residue_eq (H : Subfield K) (hH : IsClosed (H : Set K)) {μ0 μ1 : K[X]} {θ θ' : K}
    (hint : IsIntegral (residueSubfield H) (residue θ)) (hm0 : μ0.Monic) (hH0 : CoeffsMem H μ0) (h10 : CoeffNormLe μ0 1)
    (hr0 : μ0.eval θ = 0) (hd0 : ‖(derivative μ0).eval θ‖ = 1) (hm1 : μ1.Monic) (hH1 : CoeffsMem H μ1)
    (hr1 : μ1.eval θ' = 0) (hd1 : μ1.natDegree = (minpoly (residueSubfield H) (residue θ)).natDegree)
    (h1 : ‖θ‖ ≤ 1) (h1' : ‖θ'‖ ≤ 1) (hres : residue θ' = residue θ) :
    θ ∈ H ⊔ Subfield.closure {θ'} := by
  set W := H ⊔ Subfield.closure {θ'}
  have hW : IsClosed (W : Set K) := isClosed_sup_closure_singleton H hH hm1 hH1 hint hd1 hr1 h1' hres
  have hHW' : H ≤ W := le_sup_left
  have hHW : CoeffsMem W μ0 := fun i => hHW' (hH0 i)
  have hθ'W : θ' ∈ W := le_sup_right (a := H) (Subfield.subset_closure (Set.mem_singleton θ'))
  have e0 : ‖μ0.eval θ'‖ < 1 := by
    have := residue_eval_eq_of_residue_eq h10 h1 h1' hres
    rw [hr0, residue_zero] at this
    exact (residue_eq_zero_iff (norm_eval_le_one h10 h1')).1 this
  have e1 : ‖(derivative μ0).eval θ'‖ = 1 := by
    have := residue_eval_eq_of_residue_eq (coeffNormLe_derivative h10) h1 h1' hres
    have hne : residue ((derivative μ0).eval θ) ≠ 0 :=
      (residue_ne_zero_iff_norm_eq_one (norm_eval_le_one (coeffNormLe_derivative h10) h1)).2 hd0
    rw [← this] at hne
    exact (residue_ne_zero_iff_norm_eq_one (norm_eval_le_one (coeffNormLe_derivative h10) h1')).1 hne
  obtain ⟨r, hrW, hr, hrt⟩ := exists_root_near_of_simple_residue_root W hW hm0 hHW h10 hθ'W h1' e0 e1
  have hrθ : ‖r - θ‖ < 1 := by
    have : r - θ = (r - θ') + (θ' - θ) := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt hrt (norm_sub_lt_one_of_residue_eq h1 h1' hres))
  have := eq_of_simple_root_of_norm_sub_lt_one h10 h1 hr0 hr hd0 hrθ
  rw [← this]
  exact hrW

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
