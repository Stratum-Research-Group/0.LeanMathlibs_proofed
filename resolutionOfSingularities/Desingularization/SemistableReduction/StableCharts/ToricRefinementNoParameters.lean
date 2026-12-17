import Desingularization.SemistableReduction.StableCharts.ToricRefinementMonomial
import Desingularization.SemistableReduction.StableCharts.HenselizationToricCover
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
namespace ToricRefinementExistence
open Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem eq_one_of_not_mem_span_boundaryParam (C : MonomialChart w K) (hc : C.c = 0) (h : C.R) (hh : h ∉ Ideal.span (Set.range (boundaryParam C))) :
    w (h : Ω) = 1 := by
  refine le_antisymm (valuation_le_one C h) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨a, b, ha, -, he⟩ := C.max_eq h h.2 hlt
  have : IsEmpty (Fin C.c) := by rw [hc]; infer_instance
  apply hh
  have : h = ∑ i, (⟨a i, ha i⟩ : C.R) * boundaryParam C i := by
    apply Subtype.ext
    simp [he, boundaryParam]
  rw [this]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem exists_isToricRefinement (hT : ExistsToricRefinement k Ω w) (C : MonomialChart w K) : ∃ C' : MonomialChart w K, IsToricRefinement C C' := by
  obtain ⟨C', hLE, -, -, hx, hxy, hW, hR⟩ := hT K C ∅ (by simp)
  exact ⟨C', hLE, hx, hxy, hW, hR⟩

theorem exists_isToricRefinement_mem_of_numParameters_eq_zero (hT : ExistsToricRefinement k Ω w) (C : MonomialChart w K) (hc : C.c = 0) {f : Ω} (hf : f ∈ K) (hf1 : w f ≤ 1) :
    ∃ C' : MonomialChart w K, IsToricRefinement C C' ∧ f ∈ C'.R := by
  classical
  obtain ⟨B, hB, hBR⟩ := C.aff
  have hBC : ∀ z ∈ B, z ∈ C.R := fun z hz => by
    have : z ∈ (C.R : Set Ω) := by rw [hBR]; exact ⟨z, hz, 1, one_mem _, by simp, by simp⟩
    exact this
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
  by_cases h0 : g = 0 ∨ h = 0
  · obtain ⟨C', hC'⟩ := exists_isToricRefinement hT C
    refine ⟨C', hC', ?_⟩
    rcases h0 with rfl | rfl <;> simp
  push Not at h0
  set g' : C.R := ⟨g, hBC g hg⟩
  set h' : C.R := ⟨h, hBC h hh⟩
  obtain ⟨αg, ug, Lg, hdg⟩ := exists_eq_mul_evalMonomial_add_listEval_boundaryParam C g'
  obtain ⟨αh, uh, Lh, hdh⟩ := exists_eq_mul_evalMonomial_add_listEval_boundaryParam C h'
  obtain ⟨hug, hltg, heg⟩ := hdg h0.1
  obtain ⟨huh, hlth, heh⟩ := hdh h0.2
  set xΩ : (Fin C.r → ℕ) → Ω := fun α => ((evalMonomial (boundaryParam C) α : C.R) : Ω) with hxΩ
  set Ψ : Finset Ω := insert (xΩ αg) (insert (xΩ αh)
    ((Lg.toFinset.image fun q => xΩ q.1) ∪ (Lh.toFinset.image fun q => xΩ q.1))) with hΨ
  have hmono_xm : ∀ α, C.IsMonomial (xΩ α) := fun α => ⟨1, one_mem _, map_one w, fun i => (α i : ℤ), by
    simp only [xΩ]; rw [coe_evalMonomial, one_mul]; simp only [evalMonomial, zpow_natCast]; rfl⟩
  have hmono : ∀ ψ ∈ Ψ, C.IsMonomial ψ := by
    intro ψ hψ
    simp only [Ψ, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hψ
    rcases hψ with rfl | rfl | ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩ <;> exact hmono_xm _
  obtain ⟨C', hLE, hS, hSd, hx', hxy, hW, hR'⟩ := hT K C Ψ hmono
  have hRR : C.R ≤ C'.R := hLE.1.1
  have hfac : ∀ (z : C.R) (α : Fin C.r → ℕ) (u : C.R) (L : List ((Fin C.r → ℕ) × C.R)),
      xΩ α ∈ Ψ → (∀ q ∈ L, xΩ q.1 ∈ Ψ) → u ∉ Ideal.span (Set.range (boundaryParam C)) →
      (∀ p ∈ L, w (xΩ p.1) < w (xΩ α)) → z = u * evalMonomial (boundaryParam C) α + listEval L (boundaryParam C) →
      (z : Ω) = xΩ α * ((u : Ω) + listEvalDiv C (xΩ α) L) ∧ (u : Ω) + listEvalDiv C (xΩ α) L ∈ C'.R ∧
        w ((u : Ω) + listEvalDiv C (xΩ α) L) = 1 := by
    intro z α u L hα hL hu hlt he
    have hμ0 : xΩ α ≠ 0 := (w.ne_zero_iff).1 (valuation_evalMonomial_pos w (boundaryParam C) (monomialCoordinates_ne_zero C) α).ne'
    have hrat : ∀ q ∈ L, w (xΩ q.1 / xΩ α) < 1 := fun q hq => by
      rw [map_div₀]; exact (div_lt_one (valuation_evalMonomial_pos w (boundaryParam C) (monomialCoordinates_ne_zero C) _)).2 (hlt q hq)
    have hu1 := eq_one_of_not_mem_span_boundaryParam C hc u hu
    refine ⟨?_, add_mem (hRR u.2) (listEvalDiv_mem C _ C'.R hRR _ fun q hq =>
      (hSd _ (hL q hq) _ hα).2.1 (hrat q hq).le), ?_⟩
    · conv_lhs => rw [he]
      push_cast
      rw [mul_add, mul_listEvalDiv C hμ0, mul_comm]
    · rw [w.map_add_eq_of_lt_left (by rw [hu1]; exact listEvalDiv_lt_one C _ _ hrat), hu1]
  obtain ⟨eg, hgR, hg1⟩ := hfac g' αg ug Lg (by simp [Ψ])
    (fun q hq => by simp only [Ψ, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
                    exact Or.inr (Or.inr (Or.inl ⟨q, List.mem_toFinset.2 hq, rfl⟩))) hug hltg heg
  obtain ⟨eh, hhR, hh1⟩ := hfac h' αh uh Lh (by simp [Ψ])
    (fun q hq => by simp only [Ψ, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
                    exact Or.inr (Or.inr (Or.inr ⟨q, List.mem_toFinset.2 hq, rfl⟩))) huh hlth heh
  set Ug := (ug : Ω) + listEvalDiv C (xΩ αg) Lg
  set Uh := (uh : Ω) + listEvalDiv C (xΩ αh) Lh
  have hg0 : (g' : Ω) = g := rfl
  have hh0 : (h' : Ω) = h := rfl
  rw [hg0] at eg
  rw [hh0] at eh
  have hUh0 : Uh ≠ 0 := fun h0' => by rw [h0', map_zero] at hh1; exact zero_ne_one hh1
  have hμh0 : xΩ αh ≠ 0 := (w.ne_zero_iff).1 (valuation_evalMonomial_pos w (boundaryParam C) (monomialCoordinates_ne_zero C) αh).ne'
  have hle : w (xΩ αg / xΩ αh) ≤ 1 := by
    have : w (g / h) = w (xΩ αg / xΩ αh) := by
      rw [eg, eh, map_div₀, map_div₀, map_mul, map_mul, hg1, hh1, mul_one, mul_one]
    rw [← this]; exact hf1
  have hm : xΩ αg / xΩ αh ∈ C'.R :=
    (hSd _ (by simp [Ψ]) _ (by simp [Ψ])).2.1 hle
  have hinv : Uh⁻¹ ∈ C'.R := by
    have := inv_mem_localizationAtCenterSubalgebra (w := w) (B := C'.R) (by rw [C'.localizationAtCenterSubalgebra_localRing]; exact hhR) hh1
    rwa [C'.localizationAtCenterSubalgebra_localRing] at this
  refine ⟨C', ⟨hLE, hx', hxy, hW, hR'⟩, ?_⟩
  have : g / h = (xΩ αg / xΩ αh) * (Ug * Uh⁻¹) := by
    rw [eg, eh]; field_simp
  rw [this]
  exact mul_mem hm (mul_mem hgR hinv)

theorem exists_isToricRefinement_forall_mem_of_numParameters_eq_zero (hT : ExistsToricRefinement k Ω w) (C : MonomialChart w K) (hc : C.c = 0) (s : Finset Ω)
    (hs : ∀ f ∈ s, f ∈ K ∧ w f ≤ 1) : ∃ C' : MonomialChart w K, IsToricRefinement C C' ∧ ∀ f ∈ s, f ∈ C'.R := by
  classical
  choose Cs hCs hmem using fun f : s => exists_isToricRefinement_mem_of_numParameters_eq_zero hT C hc (hs f f.2).1 (hs f f.2).2
  obtain ⟨C', hTC, hle⟩ := HenselizationToricCover.exists_common_isToricRefinement hT C Cs hCs
  exact ⟨C', hTC, fun f hf => hle ⟨f, hf⟩ (hmem ⟨f, hf⟩)⟩

end ToricRefinementExistence
end Desingularization.SemistableReduction.FormalFlows
