import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.AbhyankarInequality.AbhyankarInequality
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.PositiveCharUniformization

section
variable {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0} {v : Valuation L ℝ≥0}

theorem isValueIndependent_comp_castLE {m n : ℕ} (h : m ≤ n) {x : Fin n → L} (hx : Desingularization.SemistableReduction.PositiveCharUniformization.IsValueIndependent vC v x) :
    Desingularization.SemistableReduction.PositiveCharUniformization.IsValueIndependent vC v (x ∘ Fin.castLE h) := by
  refine ⟨fun i => hx.1 _, fun a γ hγ he => ?_⟩
  let a' : Fin n → ℤ := fun j => if hj : (j : ℕ) < m then a ⟨j, hj⟩ else 0
  have ha' : ∀ i : Fin m, a' (Fin.castLE h i) = a i := fun i => by
    simp only [a', Fin.val_castLE, i.isLt, dif_pos]
  have hp : ∏ i, v ((x ∘ Fin.castLE h) i) ^ a i = ∏ j, v (x j) ^ a' j := by
    refine Fintype.prod_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun j hj => ?_)
      (fun i => by rw [ha']; rfl)
    have : ¬ (j : ℕ) < m := fun hlt => hj ⟨⟨j, hlt⟩, Fin.ext rfl⟩
    simp only [a', this, dif_neg, not_false_eq_true, zpow_zero]
  have h0 := hx.2 a' γ hγ (hp ▸ he)
  funext i
  rw [← ha' i, h0]; rfl

theorem isResidueAlgIndependent_comp_castLE {m n : ℕ} (h : m ≤ n) {W : Fin n → L} (hW : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC v W) :
    Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC v (W ∘ Fin.castLE h) := by
  intro P h1 ⟨d, hd⟩
  have hinj := Fin.castLE_injective h
  have e : MvPolynomial.aeval (W ∘ Fin.castLE h) P = MvPolynomial.aeval W (MvPolynomial.rename (Fin.castLE h) P) :=
    (MvPolynomial.aeval_rename _ _ _).symm
  rw [e]
  refine hW _ (fun d' => ?_) ⟨d.mapDomain (Fin.castLE h), by rw [MvPolynomial.coeff_rename_mapDomain _ hinj]; exact hd⟩
  by_cases hd' : ∃ u : Fin m →₀ ℕ, u.mapDomain (Fin.castLE h) = d'
  · obtain ⟨u, rfl⟩ := hd'
    rw [MvPolynomial.coeff_rename_mapDomain _ hinj]; exact h1 u
  · rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => (hd' ⟨u, hu⟩).elim), map_zero]; exact zero_le_one

theorem sSup_isValueIndependent_eq_of_isRationalRank {r : ℕ} (h : IsRationalRank vC v r) : sSup {m | ∃ x : Fin m → L, Desingularization.SemistableReduction.PositiveCharUniformization.IsValueIndependent vC v x} = r := by
  refine IsGreatest.csSup_eq ⟨h.1, fun m ⟨x, hx⟩ => ?_⟩
  by_contra hlt
  exact h.2 ⟨_, isValueIndependent_comp_castLE (Nat.succ_le_of_lt (not_le.1 hlt)) hx⟩

theorem sSup_isResidueAlgIndependent_eq_of_isResidueFieldTrdeg {s : ℕ} (h : IsResidueFieldTrdeg vC v s) : sSup {m | ∃ W : Fin m → L, Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC v W} = s := by
  refine IsGreatest.csSup_eq ⟨h.1, fun m ⟨x, hx⟩ => ?_⟩
  by_contra hlt
  exact h.2 ⟨_, isResidueAlgIndependent_comp_castLE (Nat.succ_le_of_lt (not_le.1 hlt)) hx⟩

end

theorem chartDimensionsEqInvariants (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : ChartDimensionsEqInvariants k Ω w := by
  intro K r s c hr hs ht
  refine ⟨(sSup_isValueIndependent_eq_of_isRationalRank hr).symm, (sSup_isResidueAlgIndependent_eq_of_isResidueFieldTrdeg hs).symm, ?_⟩
  rw [Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.AbhyankarInequality.trdeg_eq_of_hasTranscendenceBasisOfCard ht]
  congr 1
  omega

end Desingularization.SemistableReduction.LevelSubrings
