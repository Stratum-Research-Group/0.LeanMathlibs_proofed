import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallPresentations
universe u
variable (k : Type u) [Field k]

section
variable {k} {K : Type u} [Field K] [Algebra k K]
def mulIdeal (I J : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.IdealSheaf k K := fun R => Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b}
def powIdeal (I : Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) : Desingularization.LogRegularModels.IdealSheaf k K := fun R => ((Submodule.span R (I R)) ^ n : Submodule R K)
def IsPrincipalAt (J : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Prop := ∃ g, J R = Desingularization.LogRegularModels.spanIn R {g}
def HasLogTaylorExpansion (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop) : Prop :=
  ∃ (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K),
    (∀ f, constantCoeff (τ f) = f) ∧ IsLogTranslation c 1 τ ∧ P _ τ
def IsTaylorCoeffIdeal (π I MI : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  HasLogTaylorExpansion π R fun _ τ => MI R = Desingularization.LogRegularModels.spanIn R {g | ∃ f ∈ I R, ∃ d, g = coeff d (τ f)}
def IsLogBlowup (π : Desingularization.LogRegularModels.IdealSheaf k K) (V V' : Desingularization.LogRegularModels.Model k K) : Prop :=
  ∃ m, Desingularization.LogRegularModels.IsCoherentIdeal V m ∧ (∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal π m R) ∧ V' = Desingularization.LogRegularModels.normalizedBlowup V m
end

def NormalizedBlowupIsVariety : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (W : Desingularization.LogRegularModels.Model k K) J,
  Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W → Desingularization.LogRegularModels.IsCoherentIdeal W J → F.G.IsInvariantIdeal W J →
  Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup W J) ∧ F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup W J) ∧ (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup W J, IsPrincipalAt (Desingularization.LogRegularModels.pullback W J) R) ∧
  (∀ R ∈ W, (1 : K) ∈ J R → R ∈ Desingularization.LogRegularModels.normalizedBlowup W J) ∧
  ∀ w : Desingularization.LogRegularModels.SeminormPoint k K, (∃ R ∈ W, w.HasCenter R) → (∃ R ∈ W, R = w.R ∧ (1 : K) ∈ J R) → ∃! R', R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J ∧ w.HasCenter R'
def ValuationSpaceCompact : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j),
  @IsCompact _ F.normTopology F.link ∧ (∀ w ∈ F.link, ∀ w' ∈ F.link, @Inseparable _ F.normTopology w w' → w = w') ∧
  ∀ W V, F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W →
    @IsClosed _ (F.normTopology.induced (Subtype.val : F.link → Desingularization.LogRegularModels.SeminormPoint k K)) (Subtype.val ⁻¹' F.tube V)
def IntegralClosureEqOfNormEq : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W A I J,
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace A W → Desingularization.LogRegularModels.IsCoherentIdeal A I → Desingularization.LogRegularModels.IsCoherentIdeal A J →
  (∀ w ∈ F.tube A, Desingularization.LogRegularModels.idealNorm A I w = Desingularization.LogRegularModels.idealNorm A J w) → (∀ R ∈ A, Desingularization.LogRegularModels.integralClosureIdeal R (I R) = Desingularization.LogRegularModels.integralClosureIdeal R (J R)) ∧ Desingularization.LogRegularModels.normalizedBlowup A I = Desingularization.LogRegularModels.normalizedBlowup A J
def BlowupComposition : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) J J',
  F.IsAdmissibleIdeal F.X J → F.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup F.X J) J' → ∃ (J'' : Desingularization.LogRegularModels.IdealSheaf k K) (d : ℕ), F.IsAdmissibleIdeal F.X J'' ∧
    Desingularization.LogRegularModels.normalizedBlowup F.X J'' = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup F.X J) J' ∧
    ∀ w ∈ F.tube F.X, Desingularization.LogRegularModels.idealNorm F.X J'' w = Desingularization.LogRegularModels.idealNorm F.X J w ^ d * Desingularization.LogRegularModels.idealNorm (Desingularization.LogRegularModels.normalizedBlowup F.X J) J' w
def ClosureExtendsIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V J,
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → V.Nonempty → F.G.IsCoveredByInvariantCharts V → F.IsAdmissibleIdeal V J →
  F.IsAdmissibleIdeal W (Desingularization.LogRegularModels.extendByClosure V J) ∧ ∀ R ∈ V, Desingularization.LogRegularModels.extendByClosure V J R = J R
def GoodLocusIsOpen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W,
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R} W ∧ F.G.IsCoveredByInvariantCharts {R ∈ W | Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R} ∧
    Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) R} W
def TaylorCoeffIdealMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V I,
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → (∀ R ∈ V, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) → F.IsAdmissibleIdeal V I →
  ∃ MI, F.IsAdmissibleIdeal V MI ∧ (∀ R ∈ V, IsTaylorCoeffIdeal (Desingularization.LogRegularModels.pullback F.X F.π) I MI R ∧ Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) MI R) ∧
    ∀ V', IsLogBlowup (Desingularization.LogRegularModels.pullback F.X F.π) V V' → ∀ R ∈ V', Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R ∧
      IsTaylorCoeffIdeal (Desingularization.LogRegularModels.pullback F.X F.π) (Desingularization.LogRegularModels.pullback V I) (Desingularization.LogRegularModels.pullback V MI) R
def ToricResolution : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V,
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → (∀ R ∈ V, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) →
  ∃ V', IsLogBlowup (Desingularization.LogRegularModels.pullback F.X F.π) V V' ∧ (∀ R ∈ V', Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) R) ∧
    ∀ R ∈ V, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) R → R ∈ V'
def StableIdealClosureProperties : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V →
  (∀ J, c.IsStable V J → c.IsStable V (fun R => Desingularization.LogRegularModels.integralClosureIdeal R (J R)) ∧
    ∀ m ∈ c.M, m.IsStrictlyStable V (fun R => Desingularization.LogRegularModels.integralClosureIdeal R (J R))) ∧
  (∀ V' J, Desingularization.LogRegularModels.IsOpenSubspace V' V → V'.Nonempty → F.G.IsCoveredByInvariantCharts V' → F.IsAdmissibleIdeal V' J →
    (∀ m ∈ c.M, m.IsStrictlyStable V' J) → ∀ m ∈ c.M, m.IsStrictlyStable V (Desingularization.LogRegularModels.extendByClosure V' J)) ∧
  (∀ J, Desingularization.LogRegularModels.IsCoherentIdeal V J → Desingularization.LogRegularModels.IsCosupportedIn V J (Desingularization.LogRegularModels.pullback F.X F.π) → ∃ Jst, c.IsStable V Jst ∧ (∀ R ∈ V, J R ⊆ Jst R) ∧
    ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → Desingularization.LogRegularModels.idealNorm V Jst w = Desingularization.LogRegularModels.idealNorm V J η) ∧
  (∀ J, F.IsAdmissibleIdeal V J → (c.IsStable V J ↔ ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → Desingularization.LogRegularModels.idealNorm V J w = Desingularization.LogRegularModels.idealNorm V J η))
def ChainLiftsToBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : PresentationChain F V) J, F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → c.IsStable V J →
  ∃ c' : PresentationChain F (Desingularization.LogRegularModels.normalizedBlowup V J), c'.tor = c.tor ∧
    List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily (Desingularization.LogRegularModels.normalizedBlowup V J)) =>
      ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup V J, m'.presentationsAt R ⊆ m.presentationsAt R) c.M c'.M
def GaussPointUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ w ∈ F.tube V,
  (∃! η, c.IsGaussPoint w η) ∧ ∀ η, c.IsGaussPoint w η → η ∈ F.tube V ∧ Desingularization.LogRegularModels.idealNorm F.X F.π η = Desingularization.LogRegularModels.idealNorm F.X F.π w ∧
    ∀ ξ ∈ V, η.HasCenter ξ → ∀ p, (p = c.tor ∨ ∃ m ∈ c.M, p ∈ m.presentationsAt ξ) → ∀ f ∈ ξ, gaussNorm η (p.τ f) = η.v f
def GaussPointSeparation : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V →
  ∀ w ∈ F.link ∩ F.tube V, ∀ η, c.IsGaussPoint w η →
    (∀ w' ∈ F.link ∩ F.tube V, c.IsGaussPoint w' η ↔ ∀ J, c.IsStable V J → Desingularization.LogRegularModels.idealNorm V J w' = Desingularization.LogRegularModels.idealNorm V J w) ∧
    ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenter z → η.HasCenter ξ → z ≤ ξ ∧
      (Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) ξ → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) z) ∧ (Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) z)
def CodimLEBlowupAndUnitIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ w ∈ F.tube V,
  (∀ J m, c.IsStable V J → c.CodimLE V w m → c.CodimLE (Desingularization.LogRegularModels.normalizedBlowup V J) w m) ∧
  (∀ z ∈ V, w.HasCenter z → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) z → c.CodimLE V w 0 → ∀ I MI, c.IsStable V I →
    IsTaylorCoeffIdeal (Desingularization.LogRegularModels.pullback F.X F.π) I MI z → (1 : K) ∈ MI z → (1 : K) ∈ I z) ∧
  (∀ z ∈ V, w.HasCenter z → (∃ m ∈ c.M, ∃ p ∈ m.presentationsAt z, Desingularization.LogRegularModels.IsUnitIn z p.T) → c.CodimLE V w 0 ∧
    ∀ I, c.IsStable V I → Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) (fun R => Desingularization.LogRegularModels.integralClosureIdeal R (I R)) z)
def TrdegResidueEqEffPlusRank : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (j : ℕ)
    (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (G' : Desingularization.LogRegularModels.TorusGrading k K' j) (R : Subalgebra k K) (ρ : R →ₐ[k] K'), R ∈ F.X →
  Function.Surjective ρ → (∀ l, ∀ x ∈ G'.pc l, ∃ f : R, (f : K) ∈ F.G.pc l ∧ ρ f = x) →
  G'.effectiveDim ≤ F.G.effectiveDim ∧ Algebra.trdeg k K' = G'.effectiveDim + G'.torusRank
end Desingularization.SemistableReduction.BallPresentations
