import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelFamilies
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem map_compExpand (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {σ₁ σ₂ : Type} (τ₁' : L.formField → MvPowerSeries σ₁ L.formField) (τ₂' : L.formField → MvPowerSeries σ₂ L.formField)
    (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (h₁ : ∀ y, map L.incl (τ₁' y) = τ₁ (L.incl y)) (h₂ : ∀ y, map L.incl (τ₂' y) = τ₂ (L.incl y)) (f : L.formField) :
    map L.incl (Desingularization.SemistableReduction.BallPresentations.compExpand τ₁' τ₂' f) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.composeExpansions τ₁ τ₂ (L.incl f) := by
  ext d
  rw [coeff_map]
  show L.incl (coeff _ (τ₁' (coeff _ (τ₂' f)))) = coeff _ (τ₁ (coeff _ (τ₂ (L.incl f))))
  rw [← coeff_map, h₁, ← coeff_map, h₂]

theorem levelFormCommutes : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFormCommutes.{u} := by
  intro kk _ g K _ _ L K₀ R p q p' q' hK hp hq hc
  obtain ⟨Np, τp, idp, Tp, εp, fxp⟩ := p'
  obtain ⟨Nq, τq, idq, Tq, εq, fxq⟩ := q'
  obtain ⟨hNp, -, -, hτp⟩ := hp
  obtain ⟨hNq, -, -, hτq⟩ := hq
  dsimp only at hNp hNq hτp hτq ⊢
  subst hNp hNq
  have mp : ∀ y, map L.incl (τp y) = p.τ (L.incl y) := fun y => by
    ext d; rw [coeff_map, hτp]; simp
  have mq : ∀ y, map L.incl (τq y) = q.τ (L.incl y) := fun y => by
    ext d; rw [coeff_map, hτq]; simp
  obtain ⟨gg, hg1, hg2, hg3⟩ := hc
  choose gc hgc using fun i d => hK ((hg1 i).1 d)
  let g' : Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) L.formField := fun i d => gc i d
  have mg : ∀ i, map L.incl (g' i) = gg i := fun i => by ext d; rw [coeff_map]; exact hgc i d
  refine ⟨g', fun i => ⟨fun d => ?_, fun d hd => ?_⟩, fun i d hd => ?_, fun f => ?_⟩
  · show L.incl (coeff d (g' i)) ∈ R
    rw [← coeff_map, mg]; exact (hg1 i).2.1 d
  · apply L.incl.injective; rw [← coeff_map, ← coeff_map, mg, map_X]; exact (hg1 i).2.2 d hd
  · apply L.incl.injective; rw [← coeff_map, mg, map_zero]; exact hg2 i d hd
  · have ha' : HasSubst (Sum.elim (fun i => X (Sum.inl i)) g' : Fin p.N ⊕ Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) L.formField) := by
      refine hasSubst_of_constantCoeff_zero fun s => ?_
      rcases s with i | i
      · simp
      · simp only [Sum.elim_inr]
        rw [← coeff_zero_eq_constantCoeff_apply]
        apply L.incl.injective; rw [← coeff_map, mg, map_zero]; exact hg2 i 0 (by simp)
    have hsub : (fun s => map L.incl ((Sum.elim (fun i => X (Sum.inl i)) g' : Fin p.N ⊕ Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) L.formField) s)) =
        Sum.elim (fun i => X (Sum.inl i)) gg := by
      funext s; rcases s with i | i
      · simp [map_X]
      · simp [mg]
    ext d
    apply L.incl.injective
    have hL : L.incl (Desingularization.SemistableReduction.BallPresentations.compExpand (⇑τq) (⇑τp) f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.composeExpansions (⇑q.τ) (⇑p.τ) (L.incl f) (Finsupp.equivMapDomain (Equiv.sumComm _ _) d) := by
      have := congrArg (coeff (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.map_compExpand L _ _ _ _ mq mp f)
      rw [coeff_map] at this; exact this
    have hR : L.incl (coeff d (subst (Sum.elim (fun i => X (Sum.inl i)) g') (Desingularization.SemistableReduction.BallPresentations.compExpand (⇑τp) (⇑τq) f))) =
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.composeExpansions (⇑q.τ) (⇑p.τ) (L.incl f) (Finsupp.equivMapDomain (Equiv.sumComm _ _) d) := by
      rw [← coeff_map, map_subst ha', hsub, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.map_compExpand L _ _ _ _ mp mq, ← hg3 (L.incl f)]; try rfl
    exact hL.trans hR.symm
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
