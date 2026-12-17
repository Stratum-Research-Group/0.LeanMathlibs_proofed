import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.Charts.Henselization
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuationCharts.HenselizationInvariance

theorem chart_ascends_to_extension {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hU : ChartAscent k Ω w) (hO : LocalUniformizationOfDimensionOne k Ω w) : AscentOfLocalUniformization k Ω w := by
  classical
  intro K A G θ₀ θ hK hAK hA hG hE
  obtain ⟨A1, hA1, hs⟩ := exists_isAffine K hK (insert θ₀ (G.support.image G.coeff)) (by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_image] at hz
    rcases hz with rfl | ⟨i, -, rfl⟩
    · exact ⟨hAK _ hG.2.2.1, hA _ hG.2.2.1⟩
    · exact ⟨hAK _ (hG.2.1 i), hA _ (hG.2.1 i)⟩)
  have hGc : ∀ i, G.coeff i ∈ A1 := fun i => by
    by_cases hi : i ∈ G.support
    · exact hs _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
    · rw [Polynomial.notMem_support_iff.1 hi]; exact zero_mem _
  have hG1 : henselRoot w A1 G θ₀ θ := ⟨hG.1, hGc, hs _ (Finset.mem_insert_self _ _), hG.2.2.2⟩
  have hθ1 : w θ ≤ 1 := hG1.valuation_le_one hA1.2.1
  have hGn : ∀ i, w (G.coeff i) ≤ 1 := fun i => hA1.2.1 _ (hGc i)
  have hA0 : IsAffine w (K ⊔ k⟮θ⟯) (A1 ⊔ Algebra.adjoin (valuationRing k w) {θ}) := by
    simpa using hA1.sup_adjoin {θ} (by simpa using hθ1)
  refine (hO _).1 _ hA0 fun Ψ hΨ => ?_
  have hrep : ∀ ψ ∈ Ψ, ∃ P Q : Polynomial Ω, (∀ i, P.coeff i ∈ A1) ∧ (∀ i, Q.coeff i ∈ A1) ∧
      P.eval θ ≠ 0 ∧ Q.eval θ ≠ 0 ∧ ψ = P.eval θ / Q.eval θ := by
    intro ψ hψ
    have h0 := (hΨ ψ hψ).2
    obtain ⟨g, hg, h, hh, rfl⟩ := (hA0.2.2 ψ).1 (hΨ ψ hψ).1
    obtain ⟨P, hP, rfl⟩ := mem_sup_adjoin_singleton.1 hg
    obtain ⟨Q, hQ, rfl⟩ := mem_sup_adjoin_singleton.1 hh
    exact ⟨P, Q, hP, hQ, fun hz => h0 (by simp [hz]), fun hz => h0 (by simp [hz]), rfl⟩
  choose! PP QQ hPc hQc hP0 hQ0 hPQ using hrep
  set S : Finset (Polynomial Ω) := Ψ.image PP ∪ Ψ.image QQ with hSdef
  have hS : ∀ P ∈ S, (∀ i, P.coeff i ∈ A1) ∧ P.eval θ ≠ 0 := by
    intro P hP
    rcases Finset.mem_union.1 hP with hP | hP <;> obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hP
    · exact ⟨hPc ψ hψ, hP0 ψ hψ⟩
    · exact ⟨hQc ψ hψ, hQ0 ψ hψ⟩
  have hj : ∀ P ∈ S, ∃ j, w (newtonPolygon G θ₀ j - θ) < w (P.eval θ) := by
    intro P hP
    obtain ⟨j₀, hj₀⟩ := hG1.newton_sub_lt hA1.2.1 (w (P.eval θ)) (by
      rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).2 (hS P hP).2)
    exact ⟨j₀, hj₀ j₀ le_rfl⟩
  choose! jj hjj using hj
  have hnorm : ∀ P ∈ S, w (newtonPolygon G θ₀ (jj P)) ≤ 1 ∧
      w (P.eval (newtonPolygon G θ₀ (jj P))) = w (P.eval θ) ∧
      w (G.eval (newtonPolygon G θ₀ (jj P)) / P.eval (newtonPolygon G θ₀ (jj P))) < 1 := fun P hP =>
    isIntegrallyClosed_henselization (fun i => hA1.2.1 _ ((hS P hP).1 i)) hGn hθ1 hG.2.2.2.1 (hjj P hP)
  have htK : ∀ j, newtonPolygon G θ₀ j ∈ K := fun j => hG1.newton_mem_field (fun f hf => hA1.le hf) j
  set L : Finset Ω := (S.image (fun P => P.eval (newtonPolygon G θ₀ (jj P))) ∪
    S.image (fun P => G.eval (newtonPolygon G θ₀ (jj P)) / P.eval (newtonPolygon G θ₀ (jj P)))).filter (· ≠ 0)
    with hLdef
  have hL : ∀ ψ ∈ L, ψ ∈ K ∧ ψ ≠ 0 := by
    intro ψ hψ
    rw [hLdef, Finset.mem_filter] at hψ
    refine ⟨?_, hψ.2⟩
    rcases Finset.mem_union.1 hψ.1 with h | h <;> obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 h
    · exact eval_mem_field (fun i => hA1.le ((hS P hP).1 i)) (htK _)
    · exact div_mem (eval_mem_field (fun i => hA1.le (hGc i)) (htK _))
        (eval_mem_field (fun i => hA1.le ((hS P hP).1 i)) (htK _))
  obtain ⟨C, hCA, hCs⟩ := hE A1 hA1 L hL
  have hA1C : A1 ≤ C.R := hCA.1
  obtain ⟨C', hC'R, -, -, -, -, hmono, -, hden⟩ := hU K _ C G θ₀ θ rfl (hG1.mem_of_le hA1C)
  refine ⟨C', hden A1 hCA, fun ψ hψ => ?_⟩
  have key : ∀ P ∈ S, C'.monomial (P.eval θ) := by
    intro P hP
    obtain ⟨-, hPt, hGt⟩ := hnorm P hP
    have hPt0 : P.eval (newtonPolygon G θ₀ (jj P)) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hPt
      exact (hS P hP).2 ((Valuation.zero_iff w).1 hPt.symm)
    refine mem_of_le_extension C C' hC'R hmono (hG1.mem_of_le hA1C) (fun i => hA1C ((hS P hP).1 i))
      (hG1.newton_mem hA1C (fun f hf => C.le_one hf) C.center_baseRing _) (hjj P hP) ?_ ?_
    · refine (hCs _ ?_).1
      rw [hLdef, Finset.mem_filter]
      exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP), hPt0⟩
    · by_cases h0 : G.eval (newtonPolygon G θ₀ (jj P)) / P.eval (newtonPolygon G θ₀ (jj P)) = 0
      · rw [h0]; exact zero_mem _
      · refine (hCs _ ?_).2.1 hGt.le
        rw [hLdef, Finset.mem_filter]
        exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem
          (fun P => G.eval (newtonPolygon G θ₀ (jj P)) / P.eval (newtonPolygon G θ₀ (jj P))) hP), h0⟩
  rw [hPQ ψ hψ]
  exact (key _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hψ))).div
    (key _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hψ)))

theorem chart_descends_of_extension {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hD : DescentToMinimalChart k Ω w) (hO : LocalUniformizationOfDimensionOne k Ω w) : DescentOfLocalUniformization k Ω w := by
  classical
  intro K A G θ₀ θ hK hAK hA hG hE
  obtain ⟨g, hg⟩ : ∃ g, g = (minpoly K θ).map (algebraMap K Ω) := ⟨_, rfl⟩
  have hgcoe : ∀ i, g.coeff i = ((minpoly K θ).coeff i : Ω) := fun i => by rw [hg, coeff_map]; rfl
  have hgn : ∀ i, w (g.coeff i) ≤ 1 := fun i => by
    rw [hgcoe]; exact valuation_le_one_of_isIntegral hA (hG.minpoly_coeff_isIntegral hAK i)
  have hgK : ∀ i, g.coeff i ∈ K := fun i => by rw [hgcoe]; exact ((minpoly K θ).coeff i).2
  have hθ : w θ ≤ 1 := hG.valuation_le_one hA
  have hθ₀ : w θ₀ ≤ 1 := hA _ hG.2.2.1
  obtain ⟨coeffAlgebra, hA0, hs⟩ := exists_isAffine K hK (insert θ₀ (g.support.image g.coeff)) (by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_image] at hz
    rcases hz with rfl | ⟨i, -, rfl⟩
    · exact ⟨hAK _ hG.2.2.1, hθ₀⟩
    · exact ⟨hgK i, hgn i⟩)
  have hgA0 : ∀ i, g.coeff i ∈ coeffAlgebra := fun i => by
    by_cases hi : i ∈ g.support
    · exact hs _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
    · rw [Polynomial.notMem_support_iff.1 hi]; exact zero_mem _
  have hG' := (hG.minpoly_eq (A' := A ⊔ Algebra.adjoin (valuationRing k w) (Set.range g.coeff)) hAK le_sup_left
    (sup_adjoin_le_one hA (by rintro _ ⟨i, rfl⟩; exact hgn i))
    (fun i => by
      rw [← hgcoe]
      exact (le_sup_right : _ ≤ A ⊔ _) (Algebra.subset_adjoin ⟨i, rfl⟩))).1
  rw [← hg] at hG'
  have hg0 : henselRoot w coeffAlgebra g θ₀ θ := ⟨hG'.1, hgA0, hs θ₀ (Finset.mem_insert_self _ _), hG'.2.2.2⟩
  by_cases h0 : g.eval θ₀ = 0
  · obtain ⟨e, -, he1, he⟩ := hg0.aeval_eq_zero (R := ValuationSubringAdjoin.valuationSubring (k := k) (w := w)) (fun f hf => hA0.2.1 f hf)
      (fun f hf => hf) hθ hθ₀ (by rw [Valuation.map_sub_swap]; exact hG.2.2.2.2.2)
    have e0 : e ≠ 0 := by rintro rfl; simp at he1
    rw [h0, eq_comm, mul_eq_zero, sub_eq_zero] at he
    have hθK : θ ∈ K := by
      rcases he with he | he
      · rw [← he]; exact hAK _ hG.2.2.1
      · exact absurd he e0
    have : K ⊔ k⟮θ⟯ = K := sup_eq_left.2 (IntermediateField.adjoin_simple_le_iff.2 hθK)
    rwa [this] at hE
  · refine (hO K).1 coeffAlgebra hA0 fun Ψ hΨ => ?_
    have hA0' : IsAffine w (K ⊔ k⟮θ⟯) (coeffAlgebra ⊔ Algebra.adjoin (valuationRing k w) {θ}) := by
      simpa using hA0.sup_adjoin {θ} (by simpa using hθ)
    have hgθ₀K : g.eval θ₀ ∈ K := eval_mem_field hgK (hAK _ hG.2.2.1)
    obtain ⟨C', hC'A, hC's⟩ := hE _ hA0' (insert (g.eval θ₀) Ψ) (by
      intro ψ hψ
      rcases Finset.mem_insert.1 hψ with rfl | hψ
      · exact ⟨(le_sup_left : K ≤ K ⊔ k⟮θ⟯) hgθ₀K, h0⟩
      · exact ⟨(le_sup_left : K ≤ K ⊔ k⟮θ⟯) (hΨ ψ hψ).1, (hΨ ψ hψ).2⟩)
    have hlt : w (g.eval θ₀) < 1 := by
      have := valuation_eval_sub_le hgn hθ₀ hθ
      rw [hG'.2.2.2.1, sub_zero] at this
      exact this.trans_lt (by rw [Valuation.map_sub_swap]; exact hG.2.2.2.2.2)
    have hfull := (hC's _ (Finset.mem_insert_self _ _)).2.2 hlt
    obtain ⟨C, hC⟩ := hD K _ coeffAlgebra g θ₀ θ le_sup_left (fun f hf => hA0.le hf) ⟨coeffAlgebra, hA0.1, le_rfl, le_center coeffAlgebra⟩ hg0
      (by rw [hg, natDegree_map]) C' hC'A hfull
    exact ⟨C, hC.1, fun ψ hψ => ((hC.2.1 ψ (hΨ ψ hψ).1).2.1).2 (hC's ψ (Finset.mem_insert_of_mem hψ)).1⟩

theorem exists_chart_of_henselization {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hU : AscentOfLocalUniformization k Ω w) (hD : DescentOfLocalUniformization k Ω w) (hH : HenselizationIsImmediate k Ω w) : IsHenselizationInvariant k Ω w := by
  classical
  intro K K' hK hK' heq hE
  obtain ⟨s1, hs1⟩ := IntermediateField.essFiniteType_iff.1 hK
  obtain ⟨A2, G2, θ20, θ2, hA2K', hA2, hR2, hs1'⟩ := (hH K').2.2.2 s1 (by
    intro a ha
    rw [← heq]
    exact mem_henselization_self K (by rw [← hs1]; exact IntermediateField.subset_adjoin k _ ha))
  have hKK3 : K ≤ K' ⊔ k⟮θ2⟯ := by
    rw [← hs1, IntermediateField.adjoin_le_iff]; exact fun a ha => hs1' a ha
  have hθ2 : θ2 ∈ henselization w K' := hR2.mem_henselization hA2 hA2K'
  obtain ⟨s2, hs2⟩ := IntermediateField.essFiniteType_iff.1 hK'
  obtain ⟨A3, G3, θ30, θ3, hA3K, hA3, hThetaSpec, hs2'⟩ := (hH K).2.2.2 (insert θ2 s2) (by
    intro a ha
    rw [heq]
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hθ2
    · exact mem_henselization_self K' (by rw [← hs2]; exact IntermediateField.subset_adjoin k _ ha))
  have hK'4 : K' ≤ K ⊔ k⟮θ3⟯ := by
    rw [← hs2, IntermediateField.adjoin_le_iff]
    exact fun a ha => hs2' a (Finset.mem_insert_of_mem ha)
  have hK34 : K' ⊔ k⟮θ2⟯ ≤ K ⊔ k⟮θ3⟯ :=
    sup_le hK'4 (IntermediateField.adjoin_simple_le_iff.2 (hs2' _ (Finset.mem_insert_self _ _)))
  have h4 : (K' ⊔ k⟮θ2⟯) ⊔ k⟮θ3⟯ = K ⊔ k⟮θ3⟯ :=
    le_antisymm (sup_le hK34 le_sup_right) (sup_le_sup_right hKK3 _)
  have hE4 : LocalUniformizationAbove w (K ⊔ k⟮θ3⟯) := hU K A3 G3 θ30 θ3 hK hA3K hA3 hThetaSpec hE
  have hE3 : LocalUniformizationAbove w (K' ⊔ k⟮θ2⟯) := hD _ A3 G3 θ30 θ3 (essFiniteType_sup hK' θ2)
    (fun f hf => hKK3 (hA3K f hf)) hA3 hThetaSpec (by rw [h4]; exact hE4)
  exact hD K' A2 G2 θ20 θ2 hK' hA2K' hA2 hR2 hE3

theorem exists_chart_iff_henselization {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hU : AscentOfLocalUniformization k Ω w) (hD : DescentOfLocalUniformization k Ω w) (hH : HenselizationIsImmediate k Ω w) : Desingularization.SemistableReduction.RegularModels.LocalUniformization.IsHenselizationInvariant k Ω w :=
  fun K K' hK hK' heq hE => exists_chart_of_henselization hU hD hH K K' hK.1 hK'.1 heq hE

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
