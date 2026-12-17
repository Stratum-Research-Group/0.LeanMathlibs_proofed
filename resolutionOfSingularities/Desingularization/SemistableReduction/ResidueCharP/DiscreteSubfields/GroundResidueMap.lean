import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers

open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def DiscreteSubfieldOver.toGroundInteger {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) : L.valuation.integer →+* g.vE.integer where
  toFun x := ⟨((x : L.E) : g.Eb), x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def DiscreteSubfieldOver.residueMap {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) : L.valuation.integer →+* kk := g.ρ.comp L.toGroundInteger

theorem DiscreteSubfieldOver.residueMap_eq_zero_iff {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) (a : L.valuation.integer) : L.residueMap a = 0 ↔ L.valuation (a : L.E) < 1 :=
  g.ρ_ker (L.toGroundInteger a)

theorem DiscreteSubfield.residueMap_surjective (L : DiscreteSubfield g) : Function.Surjective L.residueMap := by
  intro c
  obtain ⟨x, rfl⟩ := g.ρ_surj c
  obtain ⟨e, he, hxe⟩ := g.full (x : g.Eb) x.2
  have he1 : g.vE e ≤ 1 := by
    have h : e = (x : g.Eb) - ((x : g.Eb) - e) := by ring
    rw [h]
    exact (g.vE.map_sub _ _).trans (max_le x.2 hxe.le)
  refine ⟨⟨⟨e, L.le he⟩, he1⟩, ?_⟩
  have h0 : g.ρ (x - ⟨e, he1⟩) = 0 := (g.ρ_ker _).2 hxe
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

theorem DiscreteSubfield.exists_valuation_eq_one_pairwise_sub [Infinite kk] (L : DiscreteSubfield g) (n : ℕ) :
    ∃ l : Fin n → L.E, (∀ i, L.valuation (l i) = 1) ∧ ∀ i j, i ≠ j → L.valuation (l i - l j) = 1 := by
  classical
  let e := Infinite.natEmbedding kk
  choose f hf using fun i : Fin n => DiscreteSubfield.residueMap_surjective L (e (i + 1) - e 0)
  have key : ∀ a : L.valuation.integer, L.residueMap a ≠ 0 → L.valuation (a : L.E) = 1 := fun a ha =>
    le_antisymm a.2 (not_lt.1 fun h => ha ((L.residueMap_eq_zero_iff a).2 h))
  refine ⟨fun i => (f i : L.E), fun i => key _ ?_, fun i j hij => ?_⟩
  · rw [hf, sub_ne_zero]
    exact fun h => absurd (e.injective h) (by omega)
  · have := key (f i - f j) (by
      rw [map_sub, hf, hf, sub_sub_sub_cancel_right, sub_ne_zero]
      exact fun h => hij (Fin.ext (by have := e.injective h; omega)))
    simpa using this

theorem DiscreteSubfield.existsJacobianParametersAtPrimeOverIntegers [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField kk] (L : DiscreteSubfield g) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField L.E] : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.ExistsJacobianParametersAtPrimeOverIntegers L.valuation :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.existsJacobianParametersAtPrimeOverIntegers_of_perfect L.E kk L.residueMap (DiscreteSubfield.residueMap_surjective L) L.residueMap_eq_zero_iff

end Desingularization.SemistableReduction.LevelIdeals
