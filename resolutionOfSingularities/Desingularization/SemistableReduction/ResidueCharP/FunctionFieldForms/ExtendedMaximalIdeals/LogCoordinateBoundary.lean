import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LogCoordinateDefs
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.VerticalStableIdeals
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.HorizontalStableIdeals
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.UnitMonomialExpansionExistence
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.LogHasseCombinations
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.InverseYRescaling
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.MaximalIdealMonomialSpan
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ApproxConstantLifts
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

def logCoordPiBoundary {R : Subalgebra g.vE.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R) :=
  { C with
    bdry := ⟨g.π, g.π_ne, g.π_lt, by
      ext f
      constructor
      · rintro ⟨hf, n, hn⟩
        refine ⟨hf, n, ?_⟩
        have h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (groundConstantIdealOnBase g K R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K g.π} := by
          show ((Submodule.span R ((Submodule.span R {algebraMap g.Eb K g.π} : Submodule R K) : Set K) : Submodule R K) : Set K) = _
          rw [Submodule.span_eq]; rfl
        rw [← h1]; exact hn
      · rintro ⟨hf, n, hn⟩
        exact ⟨hf, n, Submodule.subset_span hn⟩⟩ }

theorem isVertical_of_numVertices_ne_zero {R : Subalgebra g.vE.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (hm : C.m ≠ 0) : IsVertical g R := by
  have hpos : 0 < C.m := Nat.pos_of_ne_zero hm
  show algebraMap g.Eb K g.π ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R
  rw [C.maxl]
  refine Submodule.subset_span (Or.inl ⟨(g.π, 0), ?_, g.π_ne, ?_, ?_⟩)
  · intro s
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one]
    exact g.π_lt.le
  · intro h
    have h1 := h ⟨0, hpos⟩
    simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀] at h1
    have h2 : 1 < (g.vE g.π)⁻¹ := (one_lt_inv₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff g.vE).2 g.π_ne))).2 g.π_lt
    exact absurd h1 (not_le.2 h2)
  · simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]

theorem isFunctionField_of_fg_of_forall_eq_div (B : Subalgebra g.vE.integer K) (hB : B.FG) (hF : ∀ x : K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b) : IsFunctionField g K := by
  obtain ⟨s, rfl⟩ := hB
  refine ⟨s, eq_top_iff.2 fun x _ => ?_⟩
  have key : ∀ y ∈ Algebra.adjoin g.vE.integer (s : Set K), y ∈ IntermediateField.adjoin g.Eb (s : Set K) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin _ _ hy
    | algebraMap r => exact (IntermediateField.adjoin g.Eb (s : Set K)).algebraMap_mem (r : g.Eb)
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  obtain ⟨a, ha, b, hb, _, rfl⟩ := hF x
  exact div_mem (key a ha) (key b hb)

theorem inclusion_monomialTerm_and_mem_polytopeMonoid (L : FunctionFieldForm g K) {r r' m m' : ℕ} (hr : r' = r) (hm : m' = m) (e : Fin r → Kˣ) (e' : Fin r' → L.FormFieldˣ)
    (he : ∀ i, L.incl (e' i : L.FormField) = (e (Fin.cast hr i) : K)) (t : Fin m → Fin r → g.Ebˣ) (t' : Fin m' → Fin r' → L.Eˣ)
    (ht : ∀ s i, (((t' s i : L.Eˣ) : L.E) : g.Eb) = (t (Fin.cast hm s) (Fin.cast hr i) : g.Eb))
    (q : L.E × (Fin r' → ℤ)) (hq : q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t') :
    L.incl (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e' q) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e ((q.1 : g.Eb), fun i => q.2 (Fin.cast hr.symm i)) ∧
      ((q.1 : g.Eb), fun i => q.2 (Fin.cast hr.symm i)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t := by
  subst hr; subst hm
  simp only [Fin.cast_eq_self] at he ht ⊢
  constructor
  · simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm, map_mul, Units.coe_prod, map_prod, Units.val_zpow_eq_zpow_val, map_zpow₀, he]
    rw [L.compat]
  · intro s
    have e : ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb)) =
        L.E.subtype (q.1 * ((∏ i, t' s i ^ q.2 i : L.Eˣ) : L.E)) := by
      rw [map_mul, Units.coe_prod, Units.coe_prod, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀]
      congr 1
      exact (ht s i).symm
    show g.vE ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb)) ≤ 1
    rw [e]
    exact hq s
end

end Desingularization.SemistableReduction.LevelIdeals
