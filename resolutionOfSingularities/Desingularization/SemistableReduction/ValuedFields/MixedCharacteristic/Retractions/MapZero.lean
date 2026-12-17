import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.Retractions.Refinement
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Retraction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion Desingularization.SemistableReduction.RegularModels.ChartExpansion.RootDistance Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps

theorem map_zero : AllReturnToModel.{u} := by
  intro p _ k _ _ Ω _ _ _ w _ hG hp ϑ _ hϑ2 l U c c'' a j ψ hSt _ _ hj hAD _ hAdm hConv'' hle hOut
  classical
  intro K hK A hAff Ψ hΨ
  have : IsAlgClosed k := hG.1
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.instInfinitePerfectFieldOfIsAlgClosed k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hR : IsRefinement k Ω w := ValuationCharts.ChartConstruction.refine hG
  have hpp : p.Prime := Fact.out
  obtain ⟨-, hcl, hAdmc, -, -⟩ := hAD
  have hc''l : c'' ∈ l := hAdm.1
  have hU1 : w U ≤ 1 := by
    rcases hSt.2.2.2 with h | h
    · exact h.le
    · exact h.1.le
  have hc''1 : w c'' ≤ 1 := by
    rcases hConv'' with h | h
    · rw [h, _root_.map_zero]; exact zero_le
    · rw [h.1]; exact hU1
  obtain ⟨d, hdA, hd0, hcd⟩ : ∃ d ∈ A, d ≠ 0 ∧ c'' * d ∈ A := by
    by_cases h0 : c'' = 0
    · exact ⟨1, A.one_mem, one_ne_zero, by rw [h0, zero_mul]; exact A.zero_mem⟩
    · obtain ⟨g, hg, d, hd, hgd⟩ := (hAff.2.2 c'').1 hc''l
      have hd0 : d ≠ 0 := by rintro rfl; rw [div_zero] at hgd; exact h0 hgd
      exact ⟨d, hd, hd0, by rw [hgd, div_mul_cancel₀ g hd0]; exact hg⟩
  let A' := A ⊔ Algebra.adjoin (valuationRing k w) ((({c''} : Finset Ω)) : Set Ω)
  have hA'0 := hAff.sup_adjoin {c''} (by simpa using hc''1)
  have hl : l ⊔ IntermediateField.adjoin k (({c''} : Finset Ω) : Set Ω) = l := by
    rw [Finset.coe_singleton]; exact sup_eq_left.2 ((adjoin_simple_le_iff).2 hc''l)
  have hA' : IsAffine w l A' := by rw [← hl]; exact hA'0
  have hK' : K = l ⊔ k⟮U - c''⟯ := by
    rw [hK]
    apply le_antisymm
    · refine sup_le le_sup_left ((adjoin_simple_le_iff).2 ?_)
      have := add_mem ((le_sup_right : k⟮U - c''⟯ ≤ l ⊔ k⟮U - c''⟯) (mem_adjoin_simple_self k (U - c'')))
        ((le_sup_left : l ≤ l ⊔ k⟮U - c''⟯) hc''l)
      rwa [sub_add_cancel] at this
    · refine sup_le le_sup_left ((adjoin_simple_le_iff).2 ?_)
      exact sub_mem ((le_sup_right : k⟮U⟯ ≤ _) (mem_adjoin_simple_self k _)) ((le_sup_left : l ≤ _) hc''l)
  let Ψ' : Finset Ω := (Ψ ∪ {d, c'', c'' - c}).filter (· ≠ 0)
  have hΨ' : ∀ b ∈ Ψ', b ∈ l ∧ b ≠ 0 := by
    intro b hb
    obtain ⟨hb, hb0⟩ := Finset.mem_filter.1 hb
    refine ⟨?_, hb0⟩
    rcases Finset.mem_union.1 hb with hb | hb
    · exact (hΨ b hb).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact hAff.le hdA
      · exact hc''l
      · exact sub_mem hc''l hcl
  have hsub : ∀ b ∈ Ψ, b ∈ Ψ' := fun b hb => Finset.mem_filter.2 ⟨Finset.mem_union_left _ hb, (hΨ b hb).2⟩
  have hdΨ : d ∈ Ψ' := Finset.mem_filter.2 ⟨Finset.mem_union_right _ (by simp), hd0⟩
  obtain ⟨C, hGd, hB, hMu⟩ := hOut K hK' A' hA' Ψ' hΨ'
  have hMp : C.monomial (p : Ω) := by
    have := C.isMonomial_const (γ := (p : k)) (by exact_mod_cast hpp.ne_zero)
    rwa [map_natCast] at this
  let X : Finset Ω := if c'' = 0 then ∅ else {(U - c'') / c''}
  have hX : ∀ x ∈ X, C.monomial x := by
    intro x hx
    by_cases h0 : c'' = 0
    · simp [X, h0] at hx
    · simp only [X, if_neg h0, Finset.mem_singleton] at hx
      rw [hx]
      exact hMu.div (hGd.2.1 c'' (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (by simp), h0⟩)).1
  obtain ⟨C', hG', hRle, hSe, hSX, hB'⟩ : ∃ C' : MonomialChart w K, IsGoodModel w C' A' (U - c'') Ψ' (taylorCoefficients c'' ψ) ∧ C.R ≤ C'.R ∧
      (∀ g, C.HasCenterOn g → C'.HasCenterOn g) ∧ (∀ x ∈ X, C'.HasCenterOn x) ∧ MemValueSet w C' ((U - c) ^ p ^ j - a) (dist w U l ^ p ^ j) := by
    obtain ⟨n, hn⟩ := comp_eq_id hpp hj (U - c'') (c'' - c) a
    have e1 : U - c'' + (c'' - c) = U - c := by ring
    have e2 : -(c'' - c) = c - c'' := by ring
    rw [e1, e2] at hn
    by_cases he : c'' - c = 0
    · obtain ⟨C', h1, h2, h3, h4, h5⟩ := mem_of_refine hR hGd hMu C.isMonomial_one hMp (q := 0) hB
        (fun i hi => absurd hi (Nat.not_lt_zero i)) n X hX
      refine ⟨C', h1, h2, h3, h4, ?_⟩
      rw [hn, Finset.sum_eq_zero]
      · simpa using h5
      · intro i hi
        rw [he, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)), mul_zero, mul_zero]
    · have hMe : C.monomial (c'' - c) := (hGd.2.1 _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (by simp), he⟩)).1
      obtain ⟨C', h1, h2, h3, h4, h5⟩ := mem_of_refine hR hGd hMu hMe hMp (q := p ^ j) hB (by
        intro i hi
        have hwe : w (c'' - c) ≤ w (U - c) := by
          have : c'' - c = (U - c) - (U - c'') := by ring
          rw [this]
          exact (Valuation.map_sub w _ _).trans (max_le le_rfl hle)
        have h6 : w (U - c'') ^ i * w (c'' - c) ^ (p ^ j - i) ≤ w (U - c) ^ p ^ j := by
          calc w (U - c'') ^ i * w (c'' - c) ^ (p ^ j - i) ≤ w (U - c) ^ i * w (U - c) ^ (p ^ j - i) := by gcongr
            _ = w (U - c) ^ p ^ j := by rw [← pow_add, Nat.add_sub_of_le hi.le]
        rw [map_mul, map_mul, map_pow, map_pow, mul_assoc]
        calc w (p : Ω) * (w (U - c'') ^ i * w (c'' - c) ^ (p ^ j - i)) ≤ w (p : Ω) * w (U - c) ^ p ^ j := by gcongr
          _ < ϑ * dist w U l ^ p ^ j := (hAdmc hj).2
          _ ≤ dist w U l ^ p ^ j := mul_le_of_le_one_left' hϑ2.le) n X hX
      exact ⟨C', h1, h2, h3, h4, by rw [hn]; exact h5⟩
  have hSd : C'.HasCenterOn d := hG'.2.1 d hdΨ
  have hR' : A' ⊔ Algebra.adjoin (valuationRing k w) {U - c''} ≤ C'.R := hG'.1.1
  have hAR : A ≤ C'.R := fun x hx => hR' ((le_sup_left : A' ≤ _) ((le_sup_left : A ≤ A') hx))
  have hcR : c'' ∈ C'.R := hR' ((le_sup_left : A' ≤ _) ((le_sup_right : _ ≤ A') (Algebra.subset_adjoin (by simp))))
  have huR : U - c'' ∈ C'.R := hR' ((le_sup_right : Algebra.adjoin (valuationRing k w) {U - c''} ≤ _) (Algebra.subset_adjoin rfl))
  have hUR : U ∈ C'.R := by
    have := add_mem huR hcR; rwa [sub_add_cancel] at this
  let B := A ⊔ Algebra.adjoin (valuationRing k w) {U}
  have hBR : B ≤ C'.R := sup_le hAR (Algebra.adjoin_le (by simpa using hUR))
  let S : Subalgebra (valuationRing k w) Ω :=
    { carrier := {f | C'.HasDenominatorsIn B f}
      mul_mem' := fun hf hg => MonomialChart.HasDenominatorsIn.mul hf hg
      add_mem' := fun hf hg => MonomialChart.HasDenominatorsIn.add hf hg
      algebraMap_mem' := fun c => MonomialChart.HasDenominatorsIn.of_mem (B.algebraMap_mem c) }
  have hBS : B ≤ S := fun x hx => MonomialChart.HasDenominatorsIn.of_mem hx
  have hcS : c'' ∈ S := ⟨d, (le_sup_left : A ≤ B) hdA, hSd.1, (le_sup_left : A ≤ B) hcd⟩
  have hUS : U ∈ S := hBS ((le_sup_right : Algebra.adjoin (valuationRing k w) {U} ≤ B) (Algebra.subset_adjoin rfl))
  have hA'S : A' ⊔ Algebra.adjoin (valuationRing k w) {U - c''} ≤ S := by
    refine sup_le (sup_le (fun x hx => hBS ((le_sup_left : A ≤ B) hx)) (Algebra.adjoin_le ?_)) (Algebra.adjoin_le ?_)
    · simpa using hcS
    · simpa using sub_mem hUS hcS
  refine ⟨C', ⟨MonomialChart.HasDenominatorsOver.of_hasDenominatorIn hG'.1 hBR fun x hx => hA'S hx, fun b hb => hG'.2.1 b (hsub b hb), ?_, fun hU => ?_⟩, hB'⟩
  · intro P hP
    have hm : taylor c'' P ∈ taylorCoefficients c'' ψ := by
      unfold taylorCoefficients; convert Finset.mem_image_of_mem (taylor c'') hP
    have := hG'.2.2.1 _ hm; rwa [taylor_eval, sub_add_cancel] at this
  · rcases hConv'' with h0 | ⟨hw, hlt⟩
    · have := hG'.2.2.2 (by rwa [h0, sub_zero])
      rwa [h0, sub_zero] at this
    · have h0 : c'' ≠ 0 := by
        rintro rfl
        rw [sub_zero] at hlt; exact lt_irrefl _ hlt
      have hSc : C'.HasCenterOn c'' := hG'.2.1 c'' (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (by simp), h0⟩)
      refine ⟨c'', hSc.1, hw, ?_⟩
      have hx : (U - c'') / c'' ∈ X := by simp [X, h0]
      have h1 : w ((U - c'') / c'') ≤ 1 := by
        rw [map_div₀, hw]; exact div_le_one_of_le₀ hlt.le zero_le
      have e : U / c'' = 1 + (U - c'') / c'' := by field_simp; ring
      rw [e]
      exact add_mem (one_mem _) ((hSX _ hx).2.1 h1)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Retraction
