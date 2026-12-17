import Foliation.AllRanks.Local.Slicing.NewChartEmbedding

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial

theorem norm_one_add_of_norm_lt_one {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {t : Ω} (ht : ‖t‖ < 1) :
    ‖1 + t‖ = 1 := by
  apply le_antisymm
  · exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (by simp) ht.le)
  · by_contra hlt
    push_neg at hlt
    have h1 : ‖(1 : Ω)‖ ≤ max ‖1 + t‖ ‖-t‖ := by
      have := IsUltrametricDist.norm_add_le_max (1 + t) (-t)
      rwa [add_neg_cancel_right] at this
    rw [norm_neg, norm_one] at h1
    exact absurd h1 (not_le.2 (max_lt hlt ht))

section CondA

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} {Q : SliceLiftChoices P}
variable {m : ℕ} {xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField} {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {R'E : Subalgebra k E}
  {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E} {tE : Fin Q.sliceChart.d → R'E}

namespace IsSlicedChartEmbedding

variable (h : IsSlicedChartEmbedding Q m xt xtt newF R'E ι yv tE)
include h

theorem monomialParam_eq_unit_mul_monomial
    (hβx : ∀ j, ∃ W : SliceCompletionWithVariable Q.sliceChart, IsUnit W ∧ ∃ b : Fin Q.sliceChart.r → ℕ, (∀ i, 1 ≤ b i) ∧
      Q.βb (Q.completionMap (P.chart.monomialParam j)) = W * Q.completionMonomial b) (j : Fin P.chart.r) :
    ∃ w : R'E, IsUnit w ∧ ∃ B : Fin Q.sliceChart.r → ℕ, (∀ i, 1 ≤ B i) ∧
      ((P.chart.monomialParam j : P.chart.R) : E) = (w : E) * ∏ i, (yv (.inl i) : E) ^ B i := by
  obtain ⟨W, hW, b, hb, he⟩ := hβx j
  have h1 := h.img_chart (P.chart.monomialParam j)
  rw [he] at h1
  obtain ⟨w, hw, hz⟩ := h.isUnitMulMonomial_of_completion hW b h1
  exact ⟨w, hw, b, hb, hz⟩

theorem unitMulMonomial_transport
    (hβx : ∀ j, ∃ W : SliceCompletionWithVariable Q.sliceChart, IsUnit W ∧ ∃ b : Fin Q.sliceChart.r → ℕ, (∀ i, 1 ≤ b i) ∧
      Q.βb (Q.completionMap (P.chart.monomialParam j)) = W * Q.completionMonomial b) {z : E} (hz : P.chart.IsUnitMulMonomial z) :
    ∃ w : R'E, IsUnit w ∧ ∃ b' : Fin Q.sliceChart.r → ℕ, z = (w : E) * ∏ i, (yv (.inl i) : E) ^ b' i := by
  obtain ⟨w0, hw0, b, rfl⟩ := hz
  choose wj hwj Bj hBj hxj using h.monomialParam_eq_unit_mul_monomial hβx
  have hprod : IsUnit (∏ j, wj j ^ b j) := by
    rw [show (∏ j, wj j ^ b j) = ((∏ j, (hwj j).unit ^ b j : R'Eˣ) : R'E) by simp]
    exact Units.isUnit _
  refine ⟨Subalgebra.inclusion h.chart_le w0 * ∏ j, wj j ^ b j, (hw0.map _).mul hprod,
    fun i => ∑ j, b j * Bj j i, ?_⟩
  have key : ∏ j, (∏ i, (yv (.inl i) : E) ^ Bj j i) ^ b j =
      ∏ i, (yv (.inl i) : E) ^ (∑ j, b j * Bj j i) := by
    simp only [← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_comm]
  unfold RationalChart.monomial
  simp only [hxj, mul_pow, Finset.prod_mul_distrib]
  rw [key]
  push_cast
  simp only [Subalgebra.coe_inclusion]
  ring

theorem dvd_prod_boundaryVar_transport
    (hβx : ∀ j, ∃ W : SliceCompletionWithVariable Q.sliceChart, IsUnit W ∧ ∃ b : Fin Q.sliceChart.r → ℕ, (∀ i, 1 ≤ b i) ∧
      Q.βb (Q.completionMap (P.chart.monomialParam j)) = W * Q.completionMonomial b) (hr : 0 < P.chart.r) {a : E} (g : P.chart.R)
    (ha : a = (∏ i, ((P.chart.monomialParam i : P.chart.R) : E)) * g) :
    ∃ g' : R'E, a = (∏ i, (yv (.inl i) : E)) * g' := by
  choose wj hwj Bj hBj hxj using h.monomialParam_eq_unit_mul_monomial hβx
  have hS : ∀ i, 1 ≤ ∑ j, Bj j i := fun i =>
    le_trans (hBj ⟨0, hr⟩ i) (Finset.single_le_sum (f := fun j => Bj j i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _))
  refine ⟨(∏ j, wj j) * (∏ i, yv (.inl i) ^ (∑ j, Bj j i - 1)) * Subalgebra.inclusion h.chart_le g, ?_⟩
  have e1 : ∀ i, ∏ j, (yv (.inl i) : E) ^ Bj j i = (yv (.inl i) : E) * (yv (.inl i) : E) ^ (∑ j, Bj j i - 1) := by
    intro i
    rw [Finset.prod_pow_eq_pow_sum, ← pow_succ', Nat.sub_add_cancel (hS i)]
  have key : ∏ j, ((P.chart.monomialParam j : P.chart.R) : E) = (∏ j, (wj j : E)) * ((∏ i, (yv (.inl i) : E)) *
      ∏ i, (yv (.inl i) : E) ^ (∑ j, Bj j i - 1)) := by
    simp only [hxj, Finset.prod_mul_distrib]
    rw [Finset.prod_comm (f := fun j i => (yv (.inl i) : E) ^ Bj j i)]
    simp only [e1, Finset.prod_mul_distrib]
  rw [ha, key]
  push_cast
  simp only [Subalgebra.coe_inclusion]
  ring

end IsSlicedChartEmbedding

end CondA

end

end Foliation.AllRanks.Local.Slicing
