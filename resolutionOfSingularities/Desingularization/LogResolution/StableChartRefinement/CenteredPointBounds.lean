import Desingularization.LogResolution.StableChartRefinement.PushedEmbedding
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.StableChartRefinement.MovedGround.SharpClosure
import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesExtendToSubrings
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}

omit [CompleteSpace Ω] in
theorem isAdmissible_span_norm_lt_one {B : Subalgebra k Ω} (π₀ : B →+* Ω) (h : ∀ f : B, ‖π₀ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π₀ f‖ < 1)) :
    Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : B | ‖(f : Ω)‖ < 1}) π₀ := by
  refine ⟨fun f => (h f).1, fun f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem x hx => exact (h x).2 hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul x y _ hy =>
    rw [smul_eq_mul, map_mul, norm_mul]
    calc ‖π₀ x‖ * ‖π₀ y‖ ≤ 1 * ‖π₀ y‖ := mul_le_mul_of_nonneg_right (h x).1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

theorem mem_of_isClosed_of_isCentredPoint (hLH : PointsExtendToHenselization k Ω) {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) (hG : C.IsCenterOfFiniteType κg)
    (hF : IsFull (normValuation Ω) K) (S : Subalgebra k Ω)
    (h : C.R ≤ S) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C.R) (π : S →ₐ[k] Ω) (hπ : IsCentredPoint S ![] π)
    (E : Subfield Ω) (hE : IsClosed (E : Set Ω)) (hChartImageMem : ∀ f : C.R, π (Subalgebra.inclusion h f) ∈ E) :
    ∀ z, π z ∈ E := by
  obtain ⟨-, -, h3⟩ := hLH κg K C hG hF S h hS
  intro z
  obtain ⟨F, z₀, -, hF, hFz⟩ := h3 z
  rw [← hFz π hπ]
  exact apply_mem_of_isClosed_subfield hF E hE _ (isAdmissible_span_norm_lt_one _ fun f => hπ.1 (Subalgebra.inclusion h f)) hChartImageMem

theorem mem_henselizationOver_of_isCentredPoint [Desingularization.LogResolution.IsPerfectPrimeField k] (hLH : PointsExtendToHenselization k Ω) {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) (hG : C.IsCenterOfFiniteType κg)
    (hF : IsFull (normValuation Ω) K) (S : Subalgebra k Ω)
    (h : C.R ≤ S) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C.R) (π : S →ₐ[k] Ω) (hπ : IsCentredPoint S ![] π)
    (κ₁ : Subfield Ω) (M : IntermediateField k Ω) (hChartImageMem : ∀ f : C.R, π (Subalgebra.inclusion h f) ∈ M)
    (hκ : ∀ f : C.R, (f : Ω) ∈ κg → π (Subalgebra.inclusion h f) ∈ κ₁) :
    ∀ z, π z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κ₁ (normValuation Ω) M := by
  obtain ⟨-, -, h3⟩ := hLH κg K C hG hF S h hS
  intro z
  obtain ⟨F, z₀, -, hF, hFz⟩ := h3 z
  rw [← hFz π hπ]
  have hg : IsGround (groundSubalgebra κg C.R) := (IsPresentedFunction.isGround_groundSubalgebra_iff (mem_centerRing_of_isCenterOfFiniteType hG)).2 (isFFiniteSubfield_of_isCenterOfFiniteType hG)
  letI : Field (groundSubalgebra κg C.R) := hg.1.toField
  exact PushedHenselization.SharpClosure.apply_mem_sharpClosure ((IsPresentedFunction.iff_overGroundField_of_isGround hg).1 hF) _ (isAdmissible_span_norm_lt_one _ fun f => hπ.1 (Subalgebra.inclusion h f))
    (κ₁ ⊓ M.toSubfield) M.toSubfield (fun c => Subfield.mem_inf.2 ⟨hκ c c.2, hChartImageMem c⟩) hChartImageMem

theorem exists_lt_one_uniform_norm_bound_of_isCentredPoint [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hLH : PointsExtendToHenselization k Ω) {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K)
    (hG : C.IsCenterOfFiniteType κg) (hF : IsFull (normValuation Ω) K) (S : Subalgebra k Ω)
    (h : C.R ≤ S) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C.R) (hS1 : ∀ z ∈ S, ‖z‖ ≤ 1) (π : S →ₐ[k] Ω) (hπ : IsCentredPoint S ![] π) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ z : S, ‖(z : Ω)‖ < 1 → ‖π z‖ ≤ θ := by
  classical
  obtain ⟨-, -, h3⟩ := hLH κg K C hG hF S h hS
  obtain ⟨p, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  haveI := C.isNoetherianRing_centerRing hk
  let π₀ : C.R →+* Ω := ((π.comp (Subalgebra.inclusion h) : C.R →ₐ[k] Ω) : C.R →+* Ω)
  have h₀ : ∀ f : C.R, ‖π₀ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π₀ f‖ < 1) := fun f => hπ.1 (Subalgebra.inclusion h f)
  let θ : ℝ≥0 := Finset.univ.sup fun i => ‖π₀ ⟨C.params i, (C.params_mem_and_valuation_lt_one i).1⟩‖₊
  have hθ : θ < 1 := (Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 one_ne_zero)).2 fun i _ =>
    (h₀ ⟨C.params i, (C.params_mem_and_valuation_lt_one i).1⟩).2 (C.params_mem_and_valuation_lt_one i).2
  have hm : ∀ f : C.R, ‖(f : Ω)‖ < 1 → ‖π₀ f‖ ≤ θ := by
    intro f hf
    obtain ⟨c, hc, e⟩ := C.memIdealSpan_params f.2 hf
    have e' : f = ∑ i, (⟨c i, hc i⟩ : C.R) * ⟨C.params i, (C.params_mem_and_valuation_lt_one i).1⟩ := Subtype.ext (by rw [e]; push_cast; rfl)
    rw [e', map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg θ.2 fun i _ => ?_
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h₀ _).1).trans
      (Finset.le_sup (f := fun i => ‖π₀ ⟨C.params i, (C.params_mem_and_valuation_lt_one i).1⟩‖₊) (Finset.mem_univ i))
  refine ⟨θ, hθ, fun z hz => ?_⟩
  obtain ⟨F, z₀, -, hF, hFz⟩ := h3 z
  have hg : IsGround (groundSubalgebra κg C.R) := (IsPresentedFunction.isGround_groundSubalgebra_iff (mem_centerRing_of_isCenterOfFiniteType hG)).2 (isFFiniteSubfield_of_isCenterOfFiniteType hG)
  letI : Field (groundSubalgebra κg C.R) := hg.1.toField
  obtain ⟨s, hs⟩ := Desingularization.LogResolution.ThickLocalUniformization.LocalHenselization.exists_seq_tendsto_of_isHenselFunction (F := Ω) ⟨z₀, (IsPresentedFunction.iff_overGroundField_of_isGround hg).1 hF⟩
  have hid : IsCentredPoint S ![] S.val := ⟨fun f => ⟨hS1 f f.2, id⟩, fun i => Fin.elim0 i⟩
  have t1 := hs _ (isAdmissible_span_norm_lt_one ((S.val.comp (Subalgebra.inclusion h) : C.R →ₐ[k] Ω) : C.R →+* Ω)
    fun f => hid.1 (Subalgebra.inclusion h f))
  have t2 := hs π₀ (isAdmissible_span_norm_lt_one π₀ h₀)
  rw [hFz S.val hid] at t1
  rw [show F π₀ = π z from hFz π hπ] at t2
  refine le_of_tendsto t2.norm ?_
  filter_upwards [t1.norm.eventually (gt_mem_nhds (show ‖S.val z‖ < 1 from hz))] with n hn
  exact hm _ hn

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
