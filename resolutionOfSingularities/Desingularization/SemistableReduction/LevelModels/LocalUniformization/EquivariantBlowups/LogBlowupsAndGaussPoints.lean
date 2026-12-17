import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {vk} {K : Type u} [Field K] [Algebra k K]
def idealMul (I J : IdealSheaf vk K) : IdealSheaf vk K := fun R => span R {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b}
def idealPow (I : IdealSheaf vk K) (n : ℕ) : IdealSheaf vk K := fun R => ((Submodule.span R (I R)) ^ n : Submodule R K)
def IsPrincipalAt (J : IdealSheaf vk K) (R : Subalgebra vk.integer K) : Prop := ∃ g, J R = span R {g}
def HasLogTaylorExpansion (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop) : Prop :=
  ∃ (c : LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K),
    (∀ f, constantCoeff (τ f) = f) ∧ IsLogTranslation c 1 τ ∧ P _ τ
def IsLogDerivativeClosure (π I MI : IdealSheaf vk K) (R : Subalgebra vk.integer K) : Prop :=
  HasLogTaylorExpansion π R fun _ τ => MI R = span R {g | ∃ f ∈ I R, ∃ d, g = coeff d (τ f)}
def IsLogBlowup (π : IdealSheaf vk K) (V V' : ModelSpace vk K) : Prop :=
  ∃ m, IsCoherentIdealSheaf V m ∧ (∀ R ∈ V, IsMonomialIdeal π m R) ∧ V' = normalizedBlowup V m
end

def BlowupOfVarietyIsVariety : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) (W : ModelSpace vk K) J,
  IsSeparatedVariety W → F.G.IsCoveredByHomogeneousCharts W → IsCoherentIdealSheaf W J → F.G.IsHomogeneousIdeal W J →
  IsSeparatedVariety (normalizedBlowup W J) ∧ F.G.IsCoveredByHomogeneousCharts (normalizedBlowup W J) ∧ (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W J) R) ∧
  (∀ R ∈ W, (1 : K) ∈ J R → R ∈ normalizedBlowup W J) ∧
  ∀ w : SeminormPoint vk K, (∃ R ∈ W, w.HasCenter R) → (∃ R ∈ W, R = w.R ∧ (1 : K) ∈ J R) → ∃! R', R' ∈ normalizedBlowup W J ∧ w.HasCenter R'
def ValuationSpaceCompact : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j),
  @IsCompact _ F.normTopology F.normalizedTube ∧ (∀ w ∈ F.normalizedTube, ∀ w' ∈ F.normalizedTube, @Inseparable _ F.normTopology w w' → w = w') ∧
  ∀ W V, F.IsAdmissibleBlowup W → IsOpenSubspace V W →
    @IsClosed _ (F.normTopology.induced (Subtype.val : F.normalizedTube → SeminormPoint vk K)) (Subtype.val ⁻¹' F.tube V)
def EqualNormsImplyEqualIntegralClosure : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W A I J,
  F.IsAdmissibleBlowup W → IsOpenSubspace A W → IsCoherentIdealSheaf A I → IsCoherentIdealSheaf A J →
  (∀ w ∈ F.tube A, idealNorm A I w = idealNorm A J w) → (∀ R ∈ A, integralClosureIdeal R (I R) = integralClosureIdeal R (J R)) ∧ normalizedBlowup A I = normalizedBlowup A J
def BlowupOfBlowupIsBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) J J',
  F.IsAdmissibleIdeal F.X J → F.IsAdmissibleIdeal (normalizedBlowup F.X J) J' → ∃ (J'' : IdealSheaf vk K) (d : ℕ), F.IsAdmissibleIdeal F.X J'' ∧
    normalizedBlowup F.X J'' = normalizedBlowup (normalizedBlowup F.X J) J' ∧
    ∀ w ∈ F.tube F.X, idealNorm F.X J'' w = idealNorm F.X J w ^ d * idealNorm (normalizedBlowup F.X J) J' w
def ClosureExtendsIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V J,
  F.IsAdmissibleBlowup W → IsOpenSubspace V W → V.Nonempty → F.G.IsCoveredByHomogeneousCharts V → F.IsAdmissibleIdeal V J →
  F.IsAdmissibleIdeal W (extendFrom V J) ∧ ∀ R ∈ V, extendFrom V J R = J R
def GoodLocusIsOpen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W,
  F.IsAdmissibleBlowup W → IsOpenSubspace {R ∈ W | HasLogCoordinates (pullback F.X F.π) R} W ∧ F.G.IsCoveredByHomogeneousCharts {R ∈ W | HasLogCoordinates (pullback F.X F.π) R} ∧
    IsOpenSubspace {R ∈ W | IsSemistableAt (pullback F.X F.π) R} W
def LogDerivativeClosureMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V I,
  F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → (∀ R ∈ V, HasLogCoordinates (pullback F.X F.π) R) → F.IsAdmissibleIdeal V I →
  ∃ MI, F.IsAdmissibleIdeal V MI ∧ (∀ R ∈ V, IsLogDerivativeClosure (pullback F.X F.π) I MI R ∧ IsMonomialIdeal (pullback F.X F.π) MI R) ∧
    ∀ V', IsLogBlowup (pullback F.X F.π) V V' → ∀ R ∈ V', HasLogCoordinates (pullback F.X F.π) R ∧
      IsLogDerivativeClosure (pullback F.X F.π) (pullback V I) (pullback V MI) R
def SemistableRefinementExists : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V,
  F.IsAdmissibleBlowup W → IsOpenSubspace V W → (∀ R ∈ V, HasLogCoordinates (pullback F.X F.π) R) →
  ∃ V', IsLogBlowup (pullback F.X F.π) V V' ∧ (∀ R ∈ V', IsSemistableAt (pullback F.X F.π) R)
def StableIdealBasicProperties : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V
    (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V →
  (∀ J, c.IsStableIdeal V J → c.IsStableIdeal V (fun R => integralClosureIdeal R (J R)) ∧
    ∀ m ∈ c.M, m.StrictlyStabilizesIdeal V (fun R => integralClosureIdeal R (J R))) ∧
  (∀ V' J, IsOpenSubspace V' V → V'.Nonempty → F.G.IsCoveredByHomogeneousCharts V' → F.IsAdmissibleIdeal V' J →
    (∀ m ∈ c.M, m.StrictlyStabilizesIdeal V' J) → ∀ m ∈ c.M, m.StrictlyStabilizesIdeal V (extendFrom V' J)) ∧
  (∀ J, IsCoherentIdealSheaf V J → IsCosupportedIn V J (pullback F.X F.π) → ∃ Jst, c.IsStableIdeal V Jst ∧ (∀ R ∈ V, J R ⊆ Jst R) ∧
    ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → idealNorm V Jst w = idealNorm V J η) ∧
  (∀ J, F.IsAdmissibleIdeal V J → (c.IsStableIdeal V J ↔ ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → idealNorm V J w = idealNorm V J η))
def ChainLiftsToBlowupOfStableIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V
    (c : PresentationChain F V) J, F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → c.IsStableIdeal V J →
  ∃ c' : PresentationChain F (normalizedBlowup V J), c'.tor = c.tor ∧
    List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily (normalizedBlowup V J)) =>
      ∀ R ∈ normalizedBlowup V J, m'.presentationsAt R ⊆ m.presentationsAt R) c.M c'.M
def ExistsUniqueGaussPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V
    (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ w ∈ F.tube V,
  (∃! η, c.IsGaussPoint w η) ∧ ∀ η, c.IsGaussPoint w η → η ∈ F.tube V ∧ idealNorm F.X F.π η = idealNorm F.X F.π w ∧
    ∀ ξ ∈ V, η.HasCenter ξ → ∀ p, (p = c.tor ∨ ∃ m ∈ c.M, p ∈ m.presentationsAt ξ) → ∀ f ∈ ξ, gaussNorm η (p.τ f) = η.v f
def GaussPointSeparation : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V
    (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V →
  ∀ w ∈ F.normalizedTube ∩ F.tube V, ∀ η, c.IsGaussPoint w η →
    (∀ w' ∈ F.normalizedTube ∩ F.tube V, c.IsGaussPoint w' η ↔ ∀ J, c.IsStableIdeal V J → idealNorm V J w' = idealNorm V J w) ∧
    ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenter z → η.HasCenter ξ → z ≤ ξ ∧
      (HasLogCoordinates (pullback F.X F.π) ξ → HasLogCoordinates (pullback F.X F.π) z) ∧ (IsSemistableAt (pullback F.X F.π) ξ → IsSemistableAt (pullback F.X F.π) z)
def CodimBoundBlowupAndGoodLocus : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V
    (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ w ∈ F.tube V,
  (∀ J m, c.IsStableIdeal V J → c.CodimLE V w m → c.CodimLE (normalizedBlowup V J) w m) ∧
  (∀ z ∈ V, w.HasCenter z → HasLogCoordinates (pullback F.X F.π) z → c.CodimLE V w 0 → ∀ I MI, c.IsStableIdeal V I →
    IsLogDerivativeClosure (pullback F.X F.π) I MI z → (1 : K) ∈ MI z → (1 : K) ∈ I z) ∧
  (∀ z ∈ V, w.HasCenter z → (∃ m ∈ c.M, ∃ p ∈ m.presentationsAt z, IsUnitIn z p.T) → c.CodimLE V w 0 ∧
    ∀ I, c.IsStableIdeal V I → IsMonomialIdeal (pullback F.X F.π) (fun R => integralClosureIdeal R (I R)) z)
def TrdegResidueFieldBound : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (j : ℕ)
    (F : EquivariantVarietyWithBoundary vk K j) (G' : TorusGrading vk K' j) (R : Subalgebra vk.integer K) (ρ : R →ₐ[vk.integer] K'), R ∈ F.X →
  Function.Surjective ρ → (∀ l, ∀ x ∈ G'.pc l, ∃ f : R, (f : K) ∈ F.G.pc l ∧ ρ f = x) →
  G'.degreeZeroTrdeg ≤ F.G.degreeZeroTrdeg ∧ Algebra.trdeg k K' = G'.degreeZeroTrdeg + G'.rank
end Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
