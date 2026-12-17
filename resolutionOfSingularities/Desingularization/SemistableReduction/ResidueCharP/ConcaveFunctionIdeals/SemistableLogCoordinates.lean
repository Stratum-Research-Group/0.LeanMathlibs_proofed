import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.PolytopeMonoidRestriction
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.TranscendenceDegreeFormField
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_logCoordinates_isSemistable_of_isSemistableAtLevel (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (hSS : IsSemistableAtLevel L (L.restrictSubalgebra R)) :
    ∃ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R), C.IsSemistable := by
  obtain ⟨C', hC⟩ := hSS
  have hm : 0 < C'.m := by
    by_contra h0
    have h1 := ((hC (g.π⁻¹, 0)).1 fun s => absurd s.2 (by omega)).1
    rw [map_inv₀] at h1
    have hpos : 0 < g.vE g.π := by
      rw [pos_iff_ne_zero, Ne, map_eq_zero]
      exact g.π_ne
    exact absurd h1 (not_le.2 ((one_lt_inv₀ hpos).2 g.π_lt))
  obtain ⟨C, hr, hm', -, -, -, ht, -, -⟩ := exists_sameLogCoord_of_restrict L R hV hP hI (trdeg_formField_eq_trdeg_valuedField L) C' hm
  refine ⟨C, Or.inr ⟨L.ϖ, L.ne, L.lt, ?_⟩⟩
  obtain ⟨r, c, d, m, e, t, y, W, h1, h2, h3, h4, h5, h6, h7⟩ := C
  dsimp only at hr hm' ht ⊢
  subst hr hm'
  intro q
  rw [← hC q]
  refine forall_congr' fun s => ?_
  have key : ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb) =
      ∏ i, (((C'.t s i : L.Eˣ) : L.E) : g.Eb) ^ q.2 i := by
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Units.val_zpow_eq_zpow_val, ht s i]
    rfl
  rw [key]

theorem exists_logCoordinates_isSemistable_of_charP (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L : FunctionFieldForm g K) (_hF : IsFunctionField g K)
    (R' : Subalgebra g.vE.integer K) (hV : IsVertical g R') (hP : IsPointDefinedOverForm L R')
    (hI : ∃ M : Submodule R' K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R') (hSS : IsSemistableAtLevel L (L.restrictSubalgebra R')) :
    ∃ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R' (groundConstantIdealOnBase g K R'), C.IsSemistable := exists_logCoordinates_isSemistable_of_isSemistableAtLevel L R' hV hP hI hSS
end

end Desingularization.SemistableReduction.LevelIdeals
