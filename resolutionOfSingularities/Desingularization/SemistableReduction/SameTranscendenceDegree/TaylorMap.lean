import Desingularization.SemistableReduction.SameTranscendenceDegree.TaylorMapDominantIndex
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.TaylorExpansion

theorem existsTaylorMap {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hT : TopDominantIndexCalculus Ω w) (hM : Charts.ChartMonomialProperties k Ω w) : ExistsTaylorMap k Ω w := by
  intro l S θ G i w₀ θ₀ U' hind hstd hti hU h0 hθ
  have h : TaylorHypotheses S θ G i w₀ θ₀ U' := ⟨hind, hstd, hti, hU, h0, hθ⟩
  refine ⟨h.taylorMap hw, fun g n => ?_, fun j g hg => ?_, fun g hg => ?_, fun g N => h.exists_eq_trunc_taylorMap_add_pow_mul hw g N,
    h.exists_root_sub_updatedRoot_eq_mul hw, ?_⟩
  · rw [h.coeff_taylorMap]
    exact ⟨SetLike.coe_mem _, h.valuation_le_one_of_mem_pointSubalgebra hw _ (SetLike.coe_mem _)⟩
  · rw [h.coeff_taylorMap, h.taylorMapCoeffs_coordinates hw j g hg, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_coordSeries]
    rfl
  · rw [h.coeff_taylorMap, h.taylorMapCoeffs_root hw g hg, PowerSeries.coeff_zero_eq_constantCoeff_apply, h.constantCoeff_rootSeries]
    rfl
  · intro r hr g hg
    obtain ⟨e, heR, he1, a, hga⟩ := hg
    have he0 : e ≠ 0 := by
      rintro rfl
      rw [map_zero] at he1
      exact zero_ne_one he1
    have ha : ∀ j, 0 ≤ a j := by
      apply (hM l S).1 a
      have : ∏ j, S.x j ^ a j = (g : Ω) * e⁻¹ := by
        rw [hga]
        field_simp
      rw [this]
      exact mul_mem g.2 (S.inv_mem heR he1)
    have hxn : ∀ j, S.x j ^ a j = S.x j ^ (a j).toNat := fun j => by
      rw [← zpow_natCast, Int.toNat_of_nonneg (ha j)]
    have hxpos : ∀ j, 0 < w (S.x j) := fun j =>
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 (S.monomialCoordinates_ne_zero j))
    let eR : S.R := ⟨e, heR⟩
    let xR : Fin S.r → S.R := fun j => ⟨S.x j, S.coordinates_mem (Sum.inl j)⟩
    have hgR : g = eR * ∏ j, xR j ^ (a j).toNat := by
      apply Subtype.ext
      rw [hga]
      push_cast
      simp only [eR, xR, hxn]
    have hwg : w (g : Ω) = ∏ j, w (S.x j) ^ (a j).toNat := by
      rw [hga, map_mul, he1, one_mul, map_prod]
      simp only [hxn, map_pow]
    rw [hwg, hgR, map_mul, map_prod]
    simp only [map_pow]
    have hprod : 0 < ∏ j, w (S.x j) ^ (a j).toNat :=
      Finset.prod_pos fun j _ => pow_pos (hxpos j) _
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r) with hr0 | hr0
    · subst hr0
      apply isTopDominantIndex_zero_radius hprod
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_prod, map_mul, map_prod,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h.valuation_coeff_zero_taylorMap_of_unit hw eR he1, one_mul]
      apply Finset.prod_congr rfl
      intro j _
      rw [map_pow, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have := (h.isTopDominantIndex_taylorMap_monomialCoordinates hw hr j (xR j) rfl).1
      rw [pow_zero, mul_one] at this
      rw [this]
    · have h1 := h.isTopDominantIndex_taylorMap_of_unit hw hr eR he1
      have h2 := isTopDominantIndex_prod_pow hT hr0 hr Finset.univ (fun j => h.taylorMap hw (xR j)) (fun j => w (S.x j))
        (fun j => (a j).toNat) (fun j _ => h.isTopDominantIndex_taylorMap_monomialCoordinates hw hr j (xR j) rfl) (fun j _ => hxpos j)
      have := (hT r hr0).1 _ _ 0 0 1 _ one_pos hprod h1 h2
      simpa using this

end Desingularization.SemistableReduction.GoodCharts
