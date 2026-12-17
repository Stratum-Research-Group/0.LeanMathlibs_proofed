import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def WeightedBoundCommutes : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] [Finite σ']
  (R : Subalgebra vk.integer K) (w : SeminormPoint vk K) (τ₁ : PowerSeriesHom vk K σ) (τ₂ : PowerSeriesHom vk K σ') (f : K) (r t : ℝ),
  w.HasCenter R → 0 ≤ r → r ≤ 1 → IsDeformationMap τ₁ → IsDeformationMap τ₂ → MapsCoeffsInto τ₁ R → MapsCoeffsInto τ₂ R → f ∈ R → CommutesUpToSubstitution R τ₁ τ₂ →
  IsBoundedOnPolydisc w (Sum.elim (fun _ => r) (fun _ => 1)) (composeExpansions τ₂ τ₁ f) t → IsBoundedOnPolydisc w (Sum.elim (fun _ => 1) (fun _ => r)) (composeExpansions τ₁ τ₂ f) t

def ExistsGaussPoint : Prop := ∀ (A : LocalizedFrame vk) (w : A.Point), w ∈ A.F.tube A.variety → ∃ u, A.c.IsGaussPoint w u

def GaussPointMemTube : Prop := ∀ (A : LocalizedFrame vk) (w u : A.Point), w ∈ A.F.tube A.variety → A.c.IsGaussPoint w u → u ∈ A.F.tube A.variety

def TaylorMapsAreMutualSubstitutions : Prop := ∀ (A : LocalizedFrame vk) (t : IdealSheaf vk A.K) (y₀ y₁ : Subalgebra vk.integer A.K) (C₀ : LogCoordinates y₀ (A.boundaryIdeal y₀))
  (τ₀ : PowerSeriesHom vk A.K (Fin C₀.r ⊕ Fin C₀.c ⊕ Fin C₀.d)), A.IsStableIdeal t → y₀ ∈ normalizedBlowup A.variety t → y₁ ∈ normalizedBlowup A.variety t → y₁ ∈ spec y₀ →
  IsDeformationMap τ₀ → IsLogTranslation C₀ 1 τ₀ →
  ∃ (C₁ : LogCoordinates y₁ (A.boundaryIdeal y₁)) (τ₁ : PowerSeriesHom vk A.K (Fin C₁.r ⊕ Fin C₁.c ⊕ Fin C₁.d))
    (cc : (Fin C₁.r ⊕ Fin C₁.c ⊕ Fin C₁.d) → MvPowerSeries (Fin C₀.r ⊕ Fin C₀.c ⊕ Fin C₀.d) A.K)
    (cc' : (Fin C₀.r ⊕ Fin C₀.c ⊕ Fin C₀.d) → MvPowerSeries (Fin C₁.r ⊕ Fin C₁.c ⊕ Fin C₁.d) A.K),
    IsDeformationMap τ₁ ∧ IsLogTranslation C₁ 1 τ₁ ∧ HasCoeffsInWithoutConstant y₁ cc ∧ HasCoeffsInWithoutConstant y₁ cc' ∧ (∀ f, τ₀ f = subst cc (τ₁ f)) ∧
    ∀ f ∈ y₁, τ₁ f = subst cc' (τ₀ f)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
