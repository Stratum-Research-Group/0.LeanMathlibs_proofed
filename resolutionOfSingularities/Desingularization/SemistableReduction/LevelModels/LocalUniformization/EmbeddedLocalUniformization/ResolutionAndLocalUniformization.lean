import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Mathlib
open AlgebraicGeometry CategoryTheory IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations

section
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

def IsRankOneValuedFunctionField : Prop :=
  Algebra.EssFiniteType k K ∧ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (v.comap (algebraMap k K)) ∧
    ∃ x : K, v x ≠ 0 ∧ v x ≠ 1

end

section
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

def ValuesMulIndependent {m : ℕ} (x : Fin m → K) : Prop := Desingularization.SemistableReduction.PositiveCharUniformization.IsValueIndependent (v.comap (algebraMap k K)) v x

def ResiduesAlgebraicIndependent {m : ℕ} (W : Fin m → K) : Prop := Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent (v.comap (algebraMap k K)) v W

noncomputable def rationalRank : ℕ := sSup {m | ∃ x : Fin m → K, ValuesMulIndependent k v x}

noncomputable def residueTrdeg : ℕ := sSup {m | ∃ W : Fin m → K, ResiduesAlgebraicIndependent k v W}

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

noncomputable def restrictValuation (F : IntermediateField k Ω) : Valuation F ℝ≥0 := w.comap (algebraMap F Ω)

def henselization (F : IntermediateField k Ω) : Set Ω :=
  {a | IsSeparable F a ∧ ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, w (a - c) < ε}

end

end Desingularization.SemistableReduction.TerminalPresentations
