import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBounds
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.AdjoinVariablesLocalization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k]

theorem trdeg_eq_add_of_isPurelyTranscendentalBy {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K') (hV : IsPurelyTranscendentalBy i v) :
    Algebra.trdeg k K' = Algebra.trdeg k K + s := by
  set L := i.fieldRange with hL
  have h1 : Algebra.trdeg k L = Algebra.trdeg k K :=
    (AlgEquiv.ofInjectiveField i).trdeg_eq.symm
  have hmem : ∀ x : K', x ∈ IntermediateField.adjoin L (Set.range v) := by
    intro x
    have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by
      rw [hV.2]; trivial
    have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤
        (IntermediateField.adjoin L (Set.range v)).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (⟨y, rfl⟩ | ⟨a, rfl⟩)
      · exact (IntermediateField.adjoin L (Set.range v)).algebraMap_mem (⟨i y, y, rfl⟩ : L)
      · exact IntermediateField.subset_adjoin L _ ⟨a, rfl⟩
    exact hle hx
  have halg : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range v)) K' := by
    constructor
    intro x
    obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (hmem x)
    by_cases ht0 : t = 0
    · rw [ht0, div_zero]; exact isAlgebraic_zero
    refine ⟨Polynomial.C (⟨t, ht⟩ : Algebra.adjoin L (Set.range v)) * Polynomial.X -
      Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
    · intro h
      have := congrArg (fun p => Polynomial.coeff p 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, Polynomial.coeff_zero] at this
      simp at this
      exact ht0 (congrArg Subtype.val this)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show t * (r / t) - r = 0
      field_simp; ring
  have hT : IsTranscendenceBasis L v := hV.1.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have h2 : Algebra.trdeg L K' = s := by
    have := hT.lift_cardinalMk_eq_trdeg
    simpa using this.symm
  rw [← trdeg_add_eq k L (A := K'), h1, h2]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.AdjoinVariablesLocalization
