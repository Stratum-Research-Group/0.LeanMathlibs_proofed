import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.WeightedCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_mem_norm_algHom_sub_le_of_mem_adjoin {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) {T : Set Ω} {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hT : ∀ x ∈ T, ∃ h : x ∈ K, ‖x‖ ≤ 1 ∧ ‖Q ⟨x, h⟩ - x‖ ≤ β) {c : Ω}
    (hc : c ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) T) : ∃ h : c ∈ K, ‖c‖ ≤ 1 ∧ ‖Q ⟨c, h⟩ - c‖ ≤ β := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap c =>
    refine ⟨K.algebraMap_mem (c : k), normValuation_le_one_iff.1 c.2, ?_⟩
    have e : (⟨algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) Ω c, K.algebraMap_mem (c : k)⟩ : K) = algebraMap k K c := rfl
    rw [e, AlgHom.commutes]
    change ‖algebraMap k Ω c - algebraMap k Ω c‖ ≤ β
    rw [sub_self, norm_zero]; exact hβ
  | add x y _ _ ihx ihy =>
    obtain ⟨hx, x1, px⟩ := ihx
    obtain ⟨hy, y1, py⟩ := ihy
    refine ⟨add_mem hx hy, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le x1 y1), ?_⟩
    have e : (⟨x + y, add_mem hx hy⟩ : K) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le px py)
  | mul x y _ _ ihx ihy =>
    obtain ⟨hx, x1, px⟩ := ihx
    obtain ⟨hy, y1, py⟩ := ihy
    refine ⟨mul_mem hx hy, by rw [norm_mul]; exact mul_le_one₀ x1 (norm_nonneg _) y1, ?_⟩
    have e : (⟨x * y, mul_mem hx hy⟩ : K) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    have e2 : Q ⟨x, hx⟩ * Q ⟨y, hy⟩ - x * y = Q ⟨x, hx⟩ * (Q ⟨y, hy⟩ - y) + (Q ⟨x, hx⟩ - x) * y := by ring
    rw [e, map_mul, e2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_norm_sub_le_one x1 (px.trans hβ1))).trans py
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) y1).trans px

theorem coeffsMem_sum {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) Ω} {ι : Type*} (s : Finset ι) {F : ι → Polynomial Ω}
    (h : ∀ i ∈ s, CoeffsMem R (F i)) : CoeffsMem R (∑ i ∈ s, F i) :=
  coeffsMem_iff_mem_lifts.2 (Subsemiring.sum_mem _ fun i hi => coeffsMem_iff_mem_lifts.1 (h i hi))

theorem coeffsMem_pow {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) Ω} {p : Polynomial Ω} (hp : CoeffsMem R p) (n : ℕ) :
    CoeffsMem R (p ^ n) :=
  coeffsMem_iff_mem_lifts.2 (pow_mem (coeffsMem_iff_mem_lifts.1 hp) n)

theorem norm_eval_lt_one_of_weightedCoeff_lt_one {φ : Polynomial Ω} {r : ℝ} (hr : 0 < r) (h : ∀ i, weightedCoeff φ r i < 1) {u : Ω}
    (hu : ‖u‖ = r) : ‖φ.eval u‖ < 1 := by
  rw [eval_eq_sum_range]
  refine norm_sum_lt_of_forall_norm_lt _ _ zero_lt_one fun i _ => ?_
  rw [norm_mul, norm_pow, hu]; exact h i

theorem exists_isTopWeightIndex {φ : Polynomial Ω} {r : ℝ} (hlow : ∀ i, weightedCoeff φ r i ≤ 1)
    (hex : ∃ i, 1 ≤ i ∧ weightedCoeff φ r i = 1) : ∃ i₀, 1 ≤ i₀ ∧ IsTopWeightIndex φ r i₀ := by
  classical
  obtain ⟨i, hi1, hi⟩ := hex
  have hin : i ≤ φ.natDegree := by
    by_contra h
    push Not at h
    rw [weightedCoeff, coeff_eq_zero_of_natDegree_lt h, norm_zero, zero_mul] at hi
    exact zero_ne_one hi
  set S := (Finset.range (φ.natDegree + 1)).filter fun j => weightedCoeff φ r j = 1
  have hS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi⟩
  refine ⟨S.max' ⟨i, hS⟩, le_trans hi1 (S.le_max' i hS), ⟨hlow, fun j hj => ?_⟩,
    (Finset.mem_filter.1 (S.max'_mem ⟨i, hS⟩)).2⟩
  by_cases hjn : j ≤ φ.natDegree
  · refine lt_of_le_of_ne (hlow j) fun e => ?_
    have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), e⟩
    exact absurd (S.le_max' j hjS) (not_le.2 hj)
  · push Not at hjn
    rw [weightedCoeff, coeff_eq_zero_of_natDegree_lt hjn, norm_zero, zero_mul]; exact zero_lt_one

theorem norm_pow_sub_pow_le {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (m : ℕ) : ‖x ^ m - y ^ m‖ ≤ ‖x - y‖ := by
  have := norm_eval_sub_eval_le_of_norm_coeff_le_one (g := (X : Polynomial Ω) ^ m) (fun i => by
    rw [coeff_X_pow]; split_ifs <;> simp) hx hy
  simpa using this

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : ValuationChart (ValuationAtlases.normValuation Ω) K} {j : Fin C.c}
  {θ : Ω} {G : Polynomial Ω} [IsAlgClosed Ω]

theorem coe_mvPolynomial_aeval {σ : Type*} (W : σ → K) (g : MvPolynomial σ k) :
    ((MvPolynomial.aeval W g : K) : Ω) = MvPolynomial.aeval (fun l => (W l : Ω)) g :=
  congrArg (fun φ : MvPolynomial σ k →ₐ[k] Ω => φ g) (MvPolynomial.comp_aeval (R := k) (f := W) K.val)

def PowerNormOneUpToMonomial (C : ValuationChart (ValuationAtlases.normValuation Ω) K) : Prop :=
  ∀ f : Ω, f ∈ K → f ≠ 0 → ∃ m : ℕ, 1 ≤ m ∧ ∃ (a : Fin C.r → ℤ) (γ : k), γ ≠ 0 ∧
    ‖algebraMap k Ω γ * f ^ m * ∏ i, C.x i ^ a i‖ = 1

def ResidueAlgebraicOverResidueCoords (C : ValuationChart (ValuationAtlases.normValuation Ω) K) : Prop :=
  ∀ e : Ω, e ∈ K → ‖e‖ = 1 → ∃ (d : ℕ) (hl : ℕ → Ω), 1 ≤ d ∧
    (∀ l, hl l ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) (Set.range C.W)) ∧ ‖hl d‖ = 1 ∧
    ‖∑ l ∈ Finset.range (d + 1), hl l * e ^ l‖ < 1

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
