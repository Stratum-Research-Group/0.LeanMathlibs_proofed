import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.EmbeddingExtensionDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_le_card_of_isAlgebraic_adjoin {F L : Type u} [Field F] [Field L] [Algebra F L] (t : Finset L)
    (h : ∀ x : L, IsAlgebraic (IntermediateField.adjoin F (t : Set L)) x) :
    Algebra.trdeg F L ≤ (t.card : Cardinal.{u}) := by
  have h0 : Algebra.IsAlgebraic (IntermediateField.adjoin F (t : Set L)) L := ⟨h⟩
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin F (t : Set L)) L :=
    (IsFractionRing.comap_isAlgebraic_iff (A := Algebra.adjoin F (t : Set L))
      (K := IntermediateField.adjoin F (t : Set L)) (C := L)).2 h0
  have h2 := Algebra.IsAlgebraic.trdeg_le_cardinalMk F (t : Set L)
  simpa using h2

theorem le_card_of_algebraicIndependent {F L : Type u} [Field F] [Field L] [Algebra F L] (t : Finset L)
    (h : ∀ x : L, IsAlgebraic (IntermediateField.adjoin F (t : Set L)) x) {r : ℕ} (a : Fin r → L)
    (ha : AlgebraicIndependent F a) : r ≤ t.card := by
  have h3 : (r : Cardinal.{u}) ≤ Algebra.trdeg F L := by
    simpa using ha.lift_cardinalMk_le_trdeg
  exact_mod_cast h3.trans (trdeg_le_card_of_isAlgebraic_adjoin t h)

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
