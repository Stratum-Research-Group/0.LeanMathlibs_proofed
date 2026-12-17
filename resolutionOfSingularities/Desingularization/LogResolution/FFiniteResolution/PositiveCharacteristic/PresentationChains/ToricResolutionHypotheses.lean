import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.PresentationFamilies
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

section
variable {k} {K : Type u} [Field K] [Algebra k K]
def mulIdeal (I J : IdealSheaf k K) : IdealSheaf k K := fun R => spanIn R {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b}
def powIdeal (I : IdealSheaf k K) (n : ℕ) : IdealSheaf k K := fun R => ((Submodule.span R (I R)) ^ n : Submodule R K)
def IsPrincipalAt (J : IdealSheaf k K) (R : Subalgebra k K) : Prop := ∃ g, J R = spanIn R {g}
def HasTaylorFamily (π : IdealSheaf k K) (R : Subalgebra k K) (P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop) : Prop :=
  ∃ (c : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K),
    (∀ f, constantCoeff (τ f) = f) ∧ IsLogTaylorTranslation c 1 τ ∧ P _ τ
def IsTaylorCoeffIdeal (π I MI : IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  HasTaylorFamily π R fun _ τ => MI R = spanIn R {g | ∃ f ∈ I R, ∃ d, g = coeff d (τ f)}
def IsLogBlowup (π : IdealSheaf k K) (V V' : BirationalSpace k K) : Prop :=
  ∃ m, IsCoherentIdeal V m ∧ (∀ R ∈ V, IsMonomialIdeal π m R) ∧ V' = normalizedBlowup V m
end

def NormalizedBlowupIsVariety : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) (W : BirationalSpace k K) J,
  IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → IsCoherentIdeal W J → F.G.IsHomogeneousIdeal W J →
  IsNormalSeparatedVariety (normalizedBlowup W J) ∧ F.G.IsCoveredByGradedCharts (normalizedBlowup W J) ∧ (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W J) R) ∧
  (∀ R ∈ W, (1 : K) ∈ J R → R ∈ normalizedBlowup W J) ∧
  ∀ w : SeminormPoint k K, (∃ R ∈ W, w.HasCenterOn R) → (∃ R ∈ W, R = w.R ∧ (1 : K) ∈ J R) → ∃! R', R' ∈ normalizedBlowup W J ∧ w.HasCenterOn R'
def ValuationLocusCompact : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j),
  @IsCompact _ F.normTopology F.normalizedTube ∧ (∀ w ∈ F.normalizedTube, ∀ w' ∈ F.normalizedTube, @Inseparable _ F.normTopology w w' → w = w') ∧
  ∀ W V, F.IsNormalizedBlowup W → IsOpenIn V W →
    @IsClosed _ (F.normTopology.induced (Subtype.val : F.normalizedTube → SeminormPoint k K)) (Subtype.val ⁻¹' F.tube V)
def IntegralClosureEqOfNormEq : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W A I J,
  F.IsNormalizedBlowup W → IsOpenIn A W → IsCoherentIdeal A I → IsCoherentIdeal A J →
  (∀ w ∈ F.tube A, idealNorm A I w = idealNorm A J w) → (∀ R ∈ A, integralClosureIdeal R (I R) = integralClosureIdeal R (J R)) ∧ normalizedBlowup A I = normalizedBlowup A J
def BlowupCompExists : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) J J',
  F.IsAdmissibleIdeal F.X J → F.IsAdmissibleIdeal (normalizedBlowup F.X J) J' → ∃ (J'' : IdealSheaf k K) (d : ℕ), F.IsAdmissibleIdeal F.X J'' ∧
    normalizedBlowup F.X J'' = normalizedBlowup (normalizedBlowup F.X J) J' ∧
    ∀ w ∈ F.tube F.X, idealNorm F.X J'' w = idealNorm F.X J w ^ d * idealNorm (normalizedBlowup F.X J) J' w
def CloseUpExtendsIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V J,
  F.IsNormalizedBlowup W → IsOpenIn V W → V.Nonempty → F.G.IsCoveredByGradedCharts V → F.IsAdmissibleIdeal V J →
  F.IsAdmissibleIdeal W (extendFromOpen V J) ∧ ∀ R ∈ V, extendFromOpen V J R = J R
def GoodLocusIsOpen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W,
  F.IsNormalizedBlowup W → IsOpenIn {R ∈ W | IsLogRegular (pullback F.X F.π) R} W ∧ F.G.IsCoveredByGradedCharts {R ∈ W | IsLogRegular (pullback F.X F.π) R} ∧
    IsOpenIn {R ∈ W | IsSimpleNormalCrossingsAt (pullback F.X F.π) R} W
def TaylorCoeffIdealMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V I,
  F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → (∀ R ∈ V, IsLogRegular (pullback F.X F.π) R) → F.IsAdmissibleIdeal V I →
  ∃ MI, F.IsAdmissibleIdeal V MI ∧ (∀ R ∈ V, IsTaylorCoeffIdeal (pullback F.X F.π) I MI R ∧ IsMonomialIdeal (pullback F.X F.π) MI R) ∧
    ∀ V', IsLogBlowup (pullback F.X F.π) V V' → ∀ R ∈ V', IsLogRegular (pullback F.X F.π) R ∧
      IsTaylorCoeffIdeal (pullback F.X F.π) (pullback V I) (pullback V MI) R
def ToricResolution : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V,
  F.IsNormalizedBlowup W → IsOpenIn V W → (∀ R ∈ V, IsLogRegular (pullback F.X F.π) R) →
  ∃ V', IsLogBlowup (pullback F.X F.π) V V' ∧ (∀ R ∈ V', IsSimpleNormalCrossingsAt (pullback F.X F.π) R) ∧
    ∀ R ∈ V, IsSimpleNormalCrossingsAt (pullback F.X F.π) R → R ∈ V'
def StableIdealClosureProperties : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V →
  (∀ J, c.IsStableIdeal V J → c.IsStableIdeal V (fun R => integralClosureIdeal R (J R)) ∧
    ∀ m ∈ c.M, m.StrictlyStabilizesIdeal V (fun R => integralClosureIdeal R (J R))) ∧
  (∀ V' J, IsOpenIn V' V → V'.Nonempty → F.G.IsCoveredByGradedCharts V' → F.IsAdmissibleIdeal V' J →
    (∀ m ∈ c.M, m.StrictlyStabilizesIdeal V' J) → ∀ m ∈ c.M, m.StrictlyStabilizesIdeal V (extendFromOpen V' J)) ∧
  (∀ J, IsCoherentIdeal V J → IsCosupportedIn V J (pullback F.X F.π) → ∃ Jst, c.IsStableIdeal V Jst ∧ (∀ R ∈ V, J R ⊆ Jst R) ∧
    ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → idealNorm V Jst w = idealNorm V J η) ∧
  (∀ J, F.IsAdmissibleIdeal V J → (c.IsStableIdeal V J ↔ ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → idealNorm V J w = idealNorm V J η))
def ChainLiftsToBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V
    (c : PresentationChain F V) J, F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → c.IsStableIdeal V J →
  ∃ c' : PresentationChain F (normalizedBlowup V J), c'.tor = c.tor ∧
    List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily (normalizedBlowup V J)) =>
      ∀ R ∈ normalizedBlowup V J, m'.presentationsAt R ⊆ m.presentationsAt R) c.M c'.M
def GaussPointExistsUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V,
  (∃! η, c.IsGaussPoint w η) ∧ ∀ η, c.IsGaussPoint w η → η ∈ F.tube V ∧ idealNorm F.X F.π η = idealNorm F.X F.π w ∧
    ∀ ξ ∈ V, η.HasCenterOn ξ → ∀ p, (p = c.tor ∨ ∃ m ∈ c.M, p ∈ m.presentationsAt ξ) → ∀ f ∈ ξ, gaussNorm η (p.τ f) = η.v f
def GaussPointSeparation : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V →
  ∀ w ∈ F.normalizedTube ∩ F.tube V, ∀ η, c.IsGaussPoint w η →
    (∀ w' ∈ F.normalizedTube ∩ F.tube V, c.IsGaussPoint w' η ↔ ∀ J, c.IsStableIdeal V J → idealNorm V J w' = idealNorm V J w) ∧
    ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenterOn z → η.HasCenterOn ξ → z ≤ ξ ∧
      (IsLogRegular (pullback F.X F.π) ξ → IsLogRegular (pullback F.X F.π) z) ∧ (IsSimpleNormalCrossingsAt (pullback F.X F.π) ξ → IsSimpleNormalCrossingsAt (pullback F.X F.π) z)
def CodimLEPreservedByStableBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V,
  (∀ J m, c.IsStableIdeal V J → c.HasCodimLE V w m → c.HasCodimLE (normalizedBlowup V J) w m) ∧
  (∀ z ∈ V, w.HasCenterOn z → IsLogRegular (pullback F.X F.π) z → c.HasCodimLE V w 0 → ∀ I MI, c.IsStableIdeal V I →
    IsTaylorCoeffIdeal (pullback F.X F.π) I MI z → (1 : K) ∈ MI z → (1 : K) ∈ I z) ∧
  (∀ z ∈ V, w.HasCenterOn z → (∃ m ∈ c.M, ∃ p ∈ m.presentationsAt z, IsUnitIn z p.T) → c.HasCodimLE V w 0 ∧
    ∀ I, c.IsStableIdeal V I → IsMonomialIdeal (pullback F.X F.π) (fun R => integralClosureIdeal R (I R)) z)
def ResidueGradingTrdeg : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (j : ℕ)
    (F : TorusVarietyWithBoundary k K j) (G' : TorusGrading k K' j) (R : Subalgebra k K) (ρ : R →ₐ[k] K'), R ∈ F.X →
  Function.Surjective ρ → (∀ l, ∀ x ∈ G'.pc l, ∃ f : R, (f : K) ∈ F.G.pc l ∧ ρ f = x) →
  G'.effectiveDimension ≤ F.G.effectiveDimension ∧ Algebra.trdeg k K' = G'.effectiveDimension + G'.rank
end Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
