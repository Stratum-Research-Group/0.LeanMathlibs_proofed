import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.InductiveReduction
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.MinpolyDegreeDecrease
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.RegularModelOfCenter
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GlobalSemistableModel
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion Desingularization.SemistableReduction.RegularModels.ChartExpansion.AffineChartGluing Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps

theorem isSemistable_of_strictNormalCrossings_fiber : SubcaseImplication.{u} := by
  intro hExistsRegularModel hRC hRet p _ k _ _ Ω _ _ _ w hc hG hp ϑ hϑ1 hϑ2 l U c a j ψ hE hSt hψ hCf hj hAD hConv hex hBel
  obtain ⟨c'', hc''l, hval⟩ := hex
  have RC := hRC p k Ω w hc hG hp
  obtain ⟨c₂, hc₂l, hval₂, hConv₂⟩ : ∃ c₂ ∈ l, (∀ b ∈ l, w b ≠ w (U - c₂)) ∧ IsConvergent w U c₂ := by
    rcases lt_trichotomy (w c'') (w U) with h | h | h
    · refine ⟨0, l.zero_mem, fun b hb => ?_, Or.inl rfl⟩
      have e : w (U - c'') = w U := Valuation.map_sub_eq_of_lt_left w h
      rw [sub_zero, ← e]
      exact hval b hb
    · refine ⟨c'', hc''l, hval, Or.inr ⟨h, lt_of_le_of_ne ?_ ?_⟩⟩
      · exact (Valuation.map_sub w _ _).trans (max_le le_rfl h.le)
      · intro e
        exact hval c'' hc''l (h.trans e.symm)
    · exfalso
      have e : w (U - c'') = w c'' := Valuation.map_sub_eq_of_lt_right w h
      exact hval c'' hc''l e.symm
  have hρ : w (U - c₂) = dist w U l := by
    refine le_antisymm (le_dist U fun b hb => ?_) (dist_le U hc₂l)
    have e : U - b = (U - c₂) + (c₂ - b) := by ring
    rw [e, Valuation.map_add_of_distinct_val w (hval₂ _ (l.sub_mem hc₂l hb)).symm]
    exact le_max_left _ _
  have hq : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hρ0 : 0 < dist w U l := by
    rw [pos_iff_ne_zero]
    intro h
    have hlt := hAD.2.2.2.1
    rw [h, zero_pow hq] at hlt
    exact not_lt_zero hlt
  have hAdm₂ : IsAdmissible w p ϑ (dist w U l) l U c₂ j :=
    ⟨hc₂l, by rw [hρ]; exact mul_lt_mul_of_pos_right hϑ1 (pow_pos hρ0 _)⟩
  have hle : w (U - c₂) ≤ w (U - c) := by
    rw [hρ]
    exact dist_le U hAD.2.1
  have hdist : dist w (U - c₂) l = dist w U l := by
    refine le_antisymm (le_dist _ fun b hb => ?_) (le_dist _ fun b hb => ?_)
    · have := dist_le (w := w) (U - c₂) (l.sub_mem hb hc₂l)
      rwa [show U - c₂ - (b - c₂) = U - b by ring] at this
    · have := dist_le (w := w) U (l.add_mem hc₂l hb)
      rwa [show U - (c₂ + b) = U - c₂ - b by ring] at this
  have hu1 : w (U - c₂) < 1 := by
    refine lt_of_le_of_ne ?_ (fun e => hval₂ 1 l.one_mem (by rw [e, map_one]))
    rw [hρ]
    exact (dist_le_one hSt).2.1.trans (dist_le_one hSt).1
  have hSt' : Desingularization.SemistableReduction.RegularModels.ChartExpansion.StandardForm w l (U - c₂) :=
    ⟨hSt.1, PotentialDecrease.transcendental_sub hSt.2.1 hc₂l,
      by rw [PotentialDecrease.sup_sub hc₂l]; exact hSt.2.2.1, Or.inl hu1⟩
  have hpot : listPotential w l (U - c₂) (taylorCoefficients c₂ ψ) = listPotential w l U ψ := by
    change potential w l (U - c₂) (productOfFactors (taylorCoefficients c₂ ψ)) = potential w l U (productOfFactors ψ)
    rw [productOfFactors_taylorCoefficients, PotentialDecrease.potential_taylor hc₂l]
  have hAD' : affineData w p ϑ l (U - c₂) 0 (a + (c - c₂) ^ p ^ j) j (dist w (U - c₂) l) := by
    rw [hdist]
    refine ⟨l.add_mem hAD.1 (pow_mem (l.sub_mem hAD.2.1 hc₂l) _), l.zero_mem,
      fun _ => ⟨l.zero_mem, by rw [sub_zero]; exact hAdm₂.2⟩, ?_, ?_⟩
    · rw [sub_zero]
      refine (RC U c c₂ a j).trans_lt (max_lt hAD.2.2.2.1 ?_)
      rw [max_eq_left hle]
      exact ((hAD.2.2.1 hj).2).trans_le (mul_le_of_le_one_left' hϑ2.le)
    · intro i hi c' hc' b hb
      have := hAD.2.2.2.2 i hi (c₂ + c')
        ⟨l.add_mem hc₂l hc'.1, by rw [show U - (c₂ + c') = U - c₂ - c' by ring]; exact hc'.2⟩ b hb
      rwa [show U - (c₂ + c') = U - c₂ - c' by ring] at this
  have hout := hExistsRegularModel p k Ω w hc hG hp ϑ hϑ1 hϑ2 l (U - c₂) (a + (c - c₂) ^ p ^ j) j (taylorCoefficients c₂ ψ) hE hSt'
    (leadingTermNeZero_taylorCoefficients hψ) (coefficientFamily_taylorCoefficients hCf hc₂l) hj hAD' hval₂ (by rw [hpot]; exact hBel)
  rw [hdist] at hout
  exact hRet p k Ω w hc hG hp ϑ hϑ1 hϑ2 l U c c₂ a j ψ hSt hψ hCf hj hAD hConv hAdm₂ hConv₂ hle hout

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GlobalSemistableModel
