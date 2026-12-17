import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ChartRefinement.RefinedChart
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement.RefinementData

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {K : IntermediateField k Ω} {C : MonomialChart w K} (D : RefinementData C)

theorem prod_coord_zpow (a : Fin C.r → ℤ) : ∏ i, C.x i ^ a i =
    (∏ i, algebraMap k Ω (D.γ i) ^ a i) * ∏ i, D.x' i ^ a i := by
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by rw [D.heq i, mul_zpow]

theorem chart_mono {ψ : Ω} (h : C.monomial ψ) : D.chart.monomial ψ := by
  obtain ⟨γ, hγ, e, he, he1, a, rfl⟩ := h
  refine ⟨γ * ∏ i, D.γ i ^ a i, mul_ne_zero hγ (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (D.hγ i)),
    e, D.subring_le he, he1, a, ?_⟩
  show _ = _ * _ * ∏ i : Fin C.r, D.x' i ^ a i
  rw [D.prod_coord_zpow, map_mul, map_prod]; simp only [map_zpow₀]; ring

theorem prod_single_eq {n : ℕ} (z : Fin n → Ω) (i : Fin n) : ∏ j, z j ^ ((Pi.single i (1 : ℤ) : Fin n → ℤ) j) = z i := by
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, zpow_one]

theorem monotone_coord (i : Fin C.r) : C.monomial (D.x' i) :=
  ⟨(D.γ i)⁻¹, inv_ne_zero (D.hγ i), 1, one_mem _, map_one w, Pi.single i (1 : ℤ), by
    rw [prod_single_eq, D.heq i, map_inv₀, mul_one, ← mul_assoc, inv_mul_cancel₀ (D.coord_ne i), one_mul]⟩

theorem monotone_previous_coord (i : Fin C.r) : D.chart.monomial (C.x i) :=
  ⟨D.γ i, D.hγ i, 1, one_mem _, map_one w, Pi.single i (1 : ℤ), by
    show _ = _ * _ * ∏ j : Fin C.r, D.x' j ^ ((Pi.single i (1 : ℤ) : Fin C.r → ℤ) j)
    rw [prod_single_eq, mul_one, D.heq i]⟩

noncomputable def exponentSubgroup : k := D.γ₀ * ∏ i, D.γ i

theorem valueGroup_le : w (algebraMap k Ω D.exponentSubgroup) ≤ 1 := by
  rw [exponentSubgroup, map_mul, map_prod, map_mul, map_prod]
  exact mul_le_one' D.hle0 (Finset.prod_le_one₀ (fun _ _ => zero_le) fun i _ => D.hle i)

theorem valueGroup_ne_bot : D.exponentSubgroup ≠ 0 := mul_ne_zero D.h0 (Finset.prod_ne_zero_iff.2 fun i _ => D.hγ i)

theorem exists_scale {z : Ω} (hz : z ∈ D.refinedCoordinateRing) : ∃ N : ℕ, algebraMap k Ω D.exponentSubgroup ^ N * z ∈ C.R := by
  classical
  have hΓR : algebraMap k Ω D.exponentSubgroup ∈ C.R := mem_of_isIntegral _ D.valueGroup_le
  let S : Subalgebra (valuationRing k w) Ω :=
    { carrier := {z | ∃ N : ℕ, algebraMap k Ω D.exponentSubgroup ^ N * z ∈ C.R}
      mul_mem' := by
        rintro z1 z2 ⟨N1, h1⟩ ⟨N2, h2⟩
        refine ⟨N1 + N2, ?_⟩
        rw [show algebraMap k Ω D.exponentSubgroup ^ (N1 + N2) * (z1 * z2) =
          (algebraMap k Ω D.exponentSubgroup ^ N1 * z1) * (algebraMap k Ω D.exponentSubgroup ^ N2 * z2) by ring]
        exact mul_mem h1 h2
      add_mem' := by
        rintro z1 z2 ⟨N1, h1⟩ ⟨N2, h2⟩
        refine ⟨N1 + N2, ?_⟩
        rw [show algebraMap k Ω D.exponentSubgroup ^ (N1 + N2) * (z1 + z2) = algebraMap k Ω D.exponentSubgroup ^ N2 *
          (algebraMap k Ω D.exponentSubgroup ^ N1 * z1) + algebraMap k Ω D.exponentSubgroup ^ N1 * (algebraMap k Ω D.exponentSubgroup ^ N2 * z2) by ring]
        exact add_mem (mul_mem (pow_mem hΓR _) h1) (mul_mem (pow_mem hΓR _) h2)
      algebraMap_mem' := fun c => ⟨0, by rw [pow_zero, one_mul]; exact C.R.algebraMap_mem c⟩ }
  have hγR : ∀ i, algebraMap k Ω (D.γ i) ∈ C.R := fun i => mem_of_isIntegral _ (D.hle i)
  have hle : D.refinedCoordinateRing ≤ S := sup_le (fun b hb => ⟨0, by rw [pow_zero, one_mul]; exact bound_le_subring C hb⟩)
    (Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨⟨1, by
      rw [pow_one, exponentSubgroup, map_mul, map_prod, show algebraMap k Ω D.γ₀ * (∏ i, algebraMap k Ω (D.γ i)) * D.x0' =
        (∏ i, algebraMap k Ω (D.γ i)) * (algebraMap k Ω D.γ₀ * D.x0') by ring, ← D.heq0]
      exact mul_mem (prod_mem fun i _ => hγR i) C.x0_mem.1⟩,
      Set.range_subset_iff.2 fun j => ⟨1, by
        rw [pow_one, exponentSubgroup, map_mul, map_prod,
          ← Finset.mul_prod_erase Finset.univ (fun i => algebraMap k Ω (D.γ i)) (Finset.mem_univ j),
          show algebraMap k Ω D.γ₀ * (algebraMap k Ω (D.γ j) * ∏ i ∈ Finset.univ.erase j, algebraMap k Ω (D.γ i)) *
            D.x' j = algebraMap k Ω D.γ₀ * (∏ i ∈ Finset.univ.erase j, algebraMap k Ω (D.γ i)) *
            (algebraMap k Ω (D.γ j) * D.x' j) by ring, ← D.heq j]
        exact mul_mem (mul_mem (mem_of_isIntegral _ D.hle0) (prod_mem fun i _ => hγR i)) (C.x_mem j).1⟩⟩))
  exact hle hz

theorem chart_denominators : D.chart.HasDenominatorsOver C.R := by
  refine ⟨D.subring_le, ?_⟩
  rintro f ⟨g, hg, h, hh, h1, rfl⟩
  obtain ⟨Ng, hNg⟩ := D.exists_scale hg
  obtain ⟨Nh, hNh⟩ := D.exists_scale hh
  have hhne : h ≠ 0 := by rintro rfl; simp at h1
  have hΓR : algebraMap k Ω D.exponentSubgroup ∈ C.R := mem_of_isIntegral _ D.valueGroup_le
  refine ⟨algebraMap k Ω D.exponentSubgroup ^ (Ng + Nh) * h, ?_, ⟨D.exponentSubgroup ^ (Ng + Nh), pow_ne_zero _ D.valueGroup_ne_bot, h, le_center _ hh, h1, 0,
    by simp [map_pow]⟩, ?_⟩
  · rw [pow_add, mul_assoc]; exact mul_mem (pow_mem hΓR _) hNh
  · rw [show g / h * (algebraMap k Ω D.exponentSubgroup ^ (Ng + Nh) * h) = algebraMap k Ω D.exponentSubgroup ^ Nh *
      (algebraMap k Ω D.exponentSubgroup ^ Ng * g) by field_simp; ring]
    exact mul_mem (pow_mem hΓR _) hNg

theorem chart_le : C.Dominates D.chart := ⟨D.chart_denominators, D.monotone_previous_coord⟩

end Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement.RefinementData
