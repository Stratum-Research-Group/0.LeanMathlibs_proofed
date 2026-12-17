import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.LocalModelGluing
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.RegularQuotient
open IsLocalRing
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

theorem isRegularLocalRingOfQuotientByNonZeroDivisor : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsRegularLocalRingOfQuotientByNonZeroDivisor.{u} := by
  intro A _ _ _ x hxm hx hreg
  classical
  have : IsLocalRing (A ⧸ Ideal.span {x}) := hreg.toIsLocalRing
  set d := (maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank with hd
  have hdimQ : ringKrullDim (A ⧸ Ideal.span {x}) = (d : WithBot ℕ∞) :=
    hreg.spanFinrank_maximalIdeal.symm
  obtain ⟨t, htc, hts⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (A ⧸ Ideal.span {x})))
  have hc : Fintype.card t = d := by rw [Fintype.card_coe]; exact htc
  let g : Fin d ≃ t := (Fintype.equivFinOfCardEq hc).symm
  let y : Fin d → A ⧸ Ideal.span {x} := fun i => (g i : A ⧸ Ideal.span {x})
  have hy : Set.range y = (t : Set (A ⧸ Ideal.span {x})) := by
    ext a; constructor
    · rintro ⟨i, rfl⟩; exact (g i).2
    · intro ha; exact ⟨g.symm ⟨a, ha⟩, by simp [y]⟩
  choose zs hzs using fun i => Ideal.Quotient.mk_surjective (y i)
  let z : Fin (d + 1) → A := Fin.cons x zs
  have hz0 : z 0 = x := Fin.cons_zero _ _
  have hspan : Ideal.span (Set.range z) = maximalIdeal A := by
    have hmap : (Ideal.span (Set.range zs)).map (Ideal.Quotient.mk (Ideal.span {x})) =
        maximalIdeal (A ⧸ Ideal.span {x}) := by
      rw [Ideal.map_span, ← Set.range_comp]
      have : (Ideal.Quotient.mk (Ideal.span {x})) ∘ zs = y := funext hzs
      rw [this, hy]
      exact hts
    have h1 : maximalIdeal A = Ideal.span (Set.range zs) ⊔ Ideal.span {x} := by
      rw [← Desingularization.SemistableReduction.SemistableCharts.SmoothRegularity.comap_mk_maximalIdeal (Ideal.span {x}), ← hmap,
        Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    rw [h1, Fin.range_cons, Ideal.span_insert, sup_comm]
  have hle : (maximalIdeal A).spanFinrank ≤ d + 1 := by
    rw [← hspan]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range z)).trans ?_
    have : Set.range z = ((Finset.univ.image z : Finset A) : Set A) := by simp
    rw [this, Set.ncard_coe_finset]
    exact (Finset.card_image_le).trans (by simp)
  have hlow : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A := by
    have := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hx
    rw [hdimQ] at this
    exact_mod_cast this
  have hup : ringKrullDim A ≤ ((d + 1 : ℕ) : WithBot ℕ∞) :=
    (ringKrullDim_le_spanFinrank_maximalIdeal (R := A)).trans (by exact_mod_cast hle)
  have hdim : ringKrullDim A = ((d + 1 : ℕ) : WithBot ℕ∞) := le_antisymm hup hlow
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, d, z, hz0, hspan, hdim⟩
  rw [hdim]; exact_mod_cast hle

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
