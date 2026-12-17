import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.HahnFieldEmbeddings.HenselianPresentation
import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
open Set IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}

def PreservesResidueClass {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {e : ℕ}
    (ℓ : ParametrizedPointMap k v (Desingularization.AbsorbingWords.RealHahnSeries κ) e) : Prop :=
  ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → Desingularization.AbsorbingWords.SameGraded P (ℓ.act P s)

def IsInversePointMap {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {e : ℕ}
    (ℓ ℓi : ParametrizedPointMap k v (Desingularization.AbsorbingWords.RealHahnSeries κ) e) : Prop :=
  ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → ℓi.act (ℓ.act P s) s = P ∧ ℓ.act (ℓi.act P s) s = P

variable {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

structure EntireAdditiveFamilyData (Φ : AutomorphismFamily κg K a) (j₀ : Fin N) where
  ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1
  ℓi : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1
  act_eq : ∀ b a' Q Q', PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) Q → Φ.MovesTo b a' Q Q' →
    Q' = (if b then ℓ else ℓi).act Q ![a' j₀]
  gr : PreservesResidueClass ℓ
  inv : IsInversePointMap ℓ ℓi
  add : ∀ P s t, PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
    IsNear (ℓ.act (ℓ.act P ![t]) ![s]) (ℓ.act P ![s + t])
  ne : ¬ IsNear K.val (ℓ.act K.val ![a j₀])
  grℓ : ℓ.gr = groundComapSubfield κg K ∧ ℓi.gr = groundComapSubfield κg K

end

def StandingHypotheses (X : ∀ (k κ : Type u) [Field k] [Field κ] [Algebra k κ] (_ : ℕ), Prop) : Prop :=
  ∀ (k κ : Type u) [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] (p : ℕ)
    [Fact p.Prime] [CharP k p], Cardinal.aleph0 < Cardinal.mk κ → X k κ p

def HahnFieldIsLargeComplete : Prop := StandingHypotheses.{u} fun k κ _ _ _ _ => IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)

end Desingularization.LogResolution.AdditiveWords
