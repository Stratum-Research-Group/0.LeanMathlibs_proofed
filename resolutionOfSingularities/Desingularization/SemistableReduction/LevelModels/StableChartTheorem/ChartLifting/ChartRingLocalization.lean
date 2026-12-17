import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.PositiveCharUniformization

theorem fg_of_etale {O : Type u} [CommRing O] {T L : Type u} [CommRing T] [Algebra O T] [Algebra.FiniteType O T] [Field L] [Algebra O L]
    (E : Subalgebra O L) (f : T →ₐ[O] E) (hf : f.toRingHom.Etale) : E.FG := by
  letI : Algebra T E := f.toRingHom.toAlgebra
  have hE : Algebra.Etale T E := hf
  have : IsScalarTower O T E := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have h1 : Algebra.FiniteType T E := inferInstance
  have h2 : Algebra.FiniteType O E := Algebra.FiniteType.trans (S := T) inferInstance h1
  exact E.fg_iff_finiteType.2 h2

theorem exists_fg_subalgebra_localization_of_isEtaleSemistableChart {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0} {v : Valuation L ℝ≥0} {r c s : ℕ}
    {π : vC.integer} {R : Subalgebra vC.integer L} {x : Fin (r + 1) → L} {y : Fin c → L} {W : Fin s → L}
    (h : IsEtaleSemistableChart vC v π R x y W) :
    ∃ B : Subalgebra vC.integer L, B.FG ∧ (∀ b ∈ B, v b ≤ 1) ∧ (∀ f : L, ∃ g ∈ B, ∃ h ∈ B, f = g / h) ∧
      ∀ f : L, f ∈ R ↔ ∃ g ∈ B, ∃ h ∈ B, v h = 1 ∧ f = g / h := by
  obtain ⟨-, -, ⟨E, f, hf, -, -, -, hle, hR⟩, hfr, -⟩ := h
  refine ⟨E, fg_of_etale E f hf, hle, fun z => ?_, hR⟩
  obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective (A := R) z
  obtain ⟨a1, ha1, a2, ha2, -, ea⟩ := (hR a).1 a.2
  obtain ⟨b1, hb1, b2, hb2, -, eb⟩ := (hR b).1 b.2
  refine ⟨a1 * b2, E.mul_mem ha1 hb2, a2 * b1, E.mul_mem ha2 hb1, ?_⟩
  rw [← e]
  change (a : L) / (b : L) = _
  rw [ea, eb, div_div_div_eq]

theorem chartRingIsLocalizationOfFG (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : ChartRingIsLocalizationOfFG k Ω w :=
  fun _ _ _ _ _ _ _ _ _ h => exists_fg_subalgebra_localization_of_isEtaleSemistableChart h

end Desingularization.SemistableReduction.LevelSubrings
