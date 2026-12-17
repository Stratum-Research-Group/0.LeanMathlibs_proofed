import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Mathlib
open AlgebraicGeometry CategoryTheory IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels

section
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

def IsValuedFunctionFieldOverGround : Prop :=
  Algebra.EssFiniteType k K ∧ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (v.comap (algebraMap k K)) ∧
    ∃ x : K, v x ≠ 0 ∧ v x ≠ 1

end

section
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

def IsValueIndependent {m : ℕ} (x : Fin m → K) : Prop := Desingularization.SemistableReduction.PositiveCharUniformization.IsValueIndependent (v.comap (algebraMap k K)) v x

def IsResidueAlgIndependent {m : ℕ} (W : Fin m → K) : Prop := Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent (v.comap (algebraMap k K)) v W

noncomputable def rationalRank : ℕ := sSup {m | ∃ x : Fin m → K, IsValueIndependent k v x}

noncomputable def residueTranscendenceDegree : ℕ := sSup {m | ∃ W : Fin m → K, IsResidueAlgIndependent k v W}

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

noncomputable def restrict (F : IntermediateField k Ω) : Valuation F ℝ≥0 := w.comap (algebraMap F Ω)

def henselization (F : IntermediateField k Ω) : Set Ω :=
  {a | IsSeparable F a ∧ ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, w (a - c) < ε}

def IsTerminal (L l : IntermediateField k Ω) (T : Ω) : Prop :=
  Algebra.EssFiniteType k l ∧ Algebra.trdeg k l + 1 = Algebra.trdeg k L ∧
    henselization w (l ⊔ k⟮T⟯) = henselization w L ∧
    rationalRank k (restrict w l) = rationalRank k (restrict w L) ∧ residueTranscendenceDegree k (restrict w l) = residueTranscendenceDegree k (restrict w L)

end

end Desingularization.SemistableReduction.RegularModels
