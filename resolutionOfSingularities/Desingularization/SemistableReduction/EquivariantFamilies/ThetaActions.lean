import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.EquivariantFamilies.FinitenessAndAdditivityConditions
import Desingularization.SemistableReduction.StableCharts.IsometricFamilies
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

def PreservesSameGraded {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {e : ℕ}
    (ℓ : HenselianPointAction k v (Desingularization.AbsorbingWords.RealHahnSeries κ) e) : Prop :=
  ∀ P s, IsPointOverValuation v P → (∀ i, ‖s i‖ ≤ 1) → Desingularization.AbsorbingWords.SameGraded P (ℓ.act P s)

def IsInverseAction {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {e : ℕ}
    (ℓ ℓi : HenselianPointAction k v (Desingularization.AbsorbingWords.RealHahnSeries κ) e) : Prop :=
  ∀ P s, IsPointOverValuation v P → (∀ i, ‖s i‖ ≤ 1) → ℓi.act (ℓ.act P s) s = P ∧ ℓ.act (ℓi.act P s) s = P

variable {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

structure AdditiveActionData (Φ : IsometricFamily K a) (j₀ : Fin N) where
  ℓ : HenselianPointAction k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1
  ℓi : HenselianPointAction k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1
  act_eq : ∀ b a' Q Q', IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) Q → Φ.Moves b a' Q Q' →
    Q' = (if b then ℓ else ℓi).act Q ![a' j₀]
  gr : PreservesSameGraded ℓ
  inv : IsInverseAction ℓ ℓi
  add : ∀ P s t, IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
    IsNear (ℓ.act (ℓ.act P ![t]) ![s]) (ℓ.act P ![s + t])
  ne : ¬ IsNear K.val (ℓ.act K.val ![a j₀])

def IsTranslate (C : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (j : Fin C.c) (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (b : Desingularization.AbsorbingWords.RealHahnSeries κ)
    (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop :=
  (∀ f : K, (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ C.R → ‖Q f - P f‖ < 1) ∧
    ∀ i (f : K), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) = C.coordinates i → Q f = P f + if i = Sum.inr (Sum.inl j) then b else 0

def ClosedDiscShiftsSameGraded (C : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (j : Fin C.c) (r : ℝ≥0) : Prop :=
  ∀ P b, IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → ‖b‖₊ ≤ r → ∃ Q, IsTranslate C j P b Q ∧ Desingularization.AbsorbingWords.SameGraded P Q

end

def UnderStandingHypotheses (X : ∀ (k κ : Type u) [Field k] [Field κ] [Algebra k κ] (_ : ℕ), Prop) : Prop :=
  ∀ (k κ : Type u) [Field k] [Desingularization.PerfectBaseField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] (p : ℕ)
    [Fact p.Prime] [CharP k p], ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ → X k κ p

def LargeAndComplete : Prop := UnderStandingHypotheses.{u} fun k κ _ _ _ _ => LargeField k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)

def ExistsGoodRadius : Prop := UnderStandingHypotheses.{u} fun k κ _ _ _ _ =>
  ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)), Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) →
    HasLocalMonomialization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K → IsFullValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K →
    ∀ (C : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (j : Fin C.c), ∃ r : ℝ≥0, 0 < r ∧ r < 1 ∧ ClosedDiscShiftsSameGraded C j r ∧
      ∀ P b Q, IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P ![b] (fun _ => r) →
        IsTranslate C j P b Q → ¬ IsNear P Q

end Desingularization.SemistableReduction.EquivariantActions
