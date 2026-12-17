import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.AlgebraicOverUniformizer
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizationAtNonUnits
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationFinite
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.KrullDomain
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

noncomputable def _root_.Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield.familyValuation (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) : Valuation L.E ℝ≥0 := g.vE.comap (algebraMap L.E g.Eb)

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield.family_valuation_apply (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (x : L.E) : L.familyValuation x = g.vE (x : g.Eb) := rfl

theorem valuation_le_one_of_isIntegral {F : Type u} [Field F] [Algebra kk F] (w : Valuation F ℝ≥0) (B : Subalgebra kk F) (hB : ∀ b ∈ B, w b ≤ 1)
    (x : F) (hx : IsIntegral B x) : w x ≤ 1 := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨P, hm, hP⟩ := hx
  rw [eval₂_eq_sum_range] at hP
  have hx0 : w x ≠ 0 := (lt_trans zero_lt_one hlt).ne'
  have key := Valuation.map_sum_eq_of_lt w (s := Finset.range (P.natDegree + 1))
    (f := fun i => algebraMap B F (P.coeff i) * x ^ i) (j := P.natDegree) (Finset.self_mem_range_succ _) (by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.mp hi
      have hilt : i < P.natDegree := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1))
        (fun h => hi2 (Finset.mem_singleton.mpr h))
      show w (algebraMap B F (P.coeff i) * x ^ i) < w (algebraMap B F (P.coeff P.natDegree) * x ^ P.natDegree)
      rw [hm.coeff_natDegree, map_one, one_mul, map_mul, map_pow, map_pow]
      calc w (algebraMap B F (P.coeff i)) * w x ^ i ≤ 1 * w x ^ i := mul_le_mul' (hB _ (P.coeff i).2) le_rfl
        _ = w x ^ i := one_mul _
        _ < w x ^ P.natDegree := pow_lt_pow_right₀ hlt hilt)
  rw [hP, map_zero, hm.coeff_natDegree, map_one, one_mul, map_pow] at key
  exact pow_ne_zero _ hx0 key.symm

theorem exists_fg_spansFractionField_valuation_le_one (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) : ∃ B : Subalgebra kk L.E, B.FG ∧ Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField B ∧ (∀ b ∈ B, L.familyValuation b ≤ 1) ∧
    (⟨g.π, L.le g.π_mem⟩ : L.E) ∈ B ∧ (⟨L.ϖ, L.mem⟩ : L.E) ∈ B := by
  classical
  obtain ⟨s₀, hs₀⟩ := g.fg
  obtain ⟨s, hs⟩ := L.fin
  let ν : g.Eb → g.Eb := fun γ => if g.vE γ ≤ 1 then γ else γ⁻¹
  have hν1 : ∀ γ, g.vE (ν γ) ≤ 1 := by
    intro γ
    by_cases h : g.vE γ ≤ 1
    · simp only [ν, if_pos h]; exact h
    · simp only [ν, if_neg h]; rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.mp h).le
  set G' : Finset g.Eb := (s₀ ∪ s).image ν ∪ {g.π, L.ϖ} with hG'
  have hGE : ∀ γ ∈ s₀ ∪ s, γ ∈ L.E := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact L.le (by rw [hs₀]; exact IntermediateField.subset_adjoin _ _ h)
    · rw [hs]; exact IntermediateField.subset_adjoin _ _ (Or.inr h)
  have hG'E : ∀ γ ∈ G', γ ∈ L.E := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp h
      by_cases h1 : g.vE δ ≤ 1
      · simp only [ν, if_pos h1]; exact hGE δ hδ
      · simp only [ν, if_neg h1]; exact inv_mem (hGE δ hδ)
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact L.le g.π_mem
      · rw [Finset.mem_singleton.mp h]; exact L.mem
  have hG'1 : ∀ γ ∈ G', g.vE γ ≤ 1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · obtain ⟨δ, -, rfl⟩ := Finset.mem_image.mp h; exact hν1 δ
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact g.π_lt.le
      · rw [Finset.mem_singleton.mp h]; exact L.lt.le
  have hle : L.E ≤ IntermediateField.adjoin kk (G' : Set g.Eb) := by
    have hmem : ∀ γ ∈ s₀ ∪ s, γ ∈ IntermediateField.adjoin kk (G' : Set g.Eb) := by
      intro γ hγ
      have h1 : ν γ ∈ IntermediateField.adjoin kk (G' : Set g.Eb) :=
        IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem ν hγ)))
      by_cases h : g.vE γ ≤ 1
      · simpa only [ν, if_pos h] using h1
      · have h2 := inv_mem h1
        simpa only [ν, if_neg h, inv_inv] using h2
    have h0 : g.E₀ ≤ IntermediateField.adjoin kk (G' : Set g.Eb) := by
      rw [hs₀]
      exact IntermediateField.adjoin_le_iff.mpr fun γ hγ => hmem γ (Finset.mem_union_left _ hγ)
    rw [hs]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro γ (hγ | hγ)
    · exact h0 hγ
    · exact hmem γ (Finset.mem_union_right _ hγ)
  set Gt : Finset L.E := G'.subtype (fun z => z ∈ L.E) with hGt
  set B : Subalgebra kk L.E := Algebra.adjoin kk (Gt : Set L.E) with hB
  have hlift : ∀ r ∈ Algebra.adjoin kk (G' : Set g.Eb), ∃ r' ∈ B, ((r' : L.E) : g.Eb) = r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => exact ⟨⟨x, hG'E x hx⟩, Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_subtype.mpr hx)), rfl⟩
    | algebraMap c => exact ⟨algebraMap kk L.E c, B.algebraMap_mem c, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact ⟨x' + y', B.add_mem hx' hy', rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact ⟨x' * y', B.mul_mem hx' hy', rfl⟩
  refine ⟨B, ⟨Gt, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨r, hr, t, ht, hxe⟩ := IntermediateField.mem_adjoin_iff_div.mp (hle x.2)
    obtain ⟨r', hr', hr'e⟩ := hlift r hr
    obtain ⟨t', ht', ht'e⟩ := hlift t ht
    by_cases ht0 : t' = 0
    · refine ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, Subtype.ext ?_⟩
      rw [hxe, ← ht'e, ht0]; simp
    · exact ⟨r', hr', t', ht', ht0, Subtype.ext (by rw [hxe, ← hr'e, ← ht'e]; rfl)⟩
  · intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact hG'1 _ (Finset.mem_subtype.mp (Finset.mem_coe.mp hx))
    | algebraMap c => exact g.valuation_algebraMap_le_one c
    | add x y _ _ hx hy => exact L.familyValuation.map_add_le hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy
  · exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_subtype.mpr
      (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))
  · exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_subtype.mpr
      (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
