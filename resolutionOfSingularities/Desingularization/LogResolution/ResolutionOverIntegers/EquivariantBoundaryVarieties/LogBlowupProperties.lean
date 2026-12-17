import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable (k : Type u) [CommRing k]

section
variable {k} {K : Type u} [Field K] [Algebra k K]
def idealMul (I J : IdealSheaf k K) : IdealSheaf k K := fun R => spanIn R {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b}
def idealPow (I : IdealSheaf k K) (n : ℕ) : IdealSheaf k K := fun R => ((Submodule.span R (I R)) ^ n : Submodule R K)
def IsPrincipalAt (J : IdealSheaf k K) (R : Subalgebra k K) : Prop := ∃ g, J R = spanIn R {g}
def IsLogBlowup (π : IdealSheaf k K) (V V' : PointSpace k K) : Prop :=
  ∃ m, IsCoherentIdeal V m ∧ (∀ R ∈ V, IsMonomialIdealAt π m R) ∧ V' = normalizedBlowup V m
end
def NormalizedBlowupIsVariety : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W : PointSpace k K) J,
  IsNormalVariety W → F.G.IsCoveredByHomogeneousCharts W → IsCoherentIdeal W J → F.G.IsHomogeneousIdeal W J →
  IsNormalVariety (normalizedBlowup W J) ∧ F.G.IsCoveredByHomogeneousCharts (normalizedBlowup W J) ∧ (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W J) R) ∧
  (∀ R ∈ W, (1 : K) ∈ J R → R ∈ normalizedBlowup W J) ∧
  ∀ w : LocalSeminorm k K, (∃ R ∈ W, w.IsCentredAt R) → (∃ R ∈ W, R = w.R ∧ (1 : K) ∈ J R) → ∃! R', R' ∈ normalizedBlowup W J ∧ w.IsCentredAt R'
def SeminormSpaceCompactTubesClosed : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j),
  @IsCompact _ F.topology F.normSphere ∧ (∀ w ∈ F.normSphere, ∀ w' ∈ F.normSphere, @Inseparable _ F.topology w w' → w = w') ∧
  ∀ W V, F.IsBlowupModel W → IsOpenSubspace V W →
    @IsClosed _ (F.topology.induced (Subtype.val : F.normSphere → LocalSeminorm k K)) (Subtype.val ⁻¹' F.tube V)
def EqIntegralClosureOfEqIdealNorm : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) W A I J,
  F.IsBlowupModel W → IsOpenSubspace A W → IsCoherentIdeal A I → IsCoherentIdeal A J →
  (∀ w ∈ F.tube A, idealNorm A I w = idealNorm A J w) → (∀ R ∈ A, idealIntegralClosure R (I R) = idealIntegralClosure R (J R)) ∧ normalizedBlowup A I = normalizedBlowup A J
def BlowupOpenOfIdealNormEq : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) W A J₁ J₂ c,
  F.IsBlowupModel W → F.IsAdmissibleIdeal W J₁ → F.IsAdmissibleIdeal W J₂ → F.IsAdmissibleIdeal W c → (∀ R ∈ W, idealMul J₂ c R ⊆ idealIntegralClosure R (J₁ R)) →
  IsOpenSubspace A (normalizedBlowup W J₂) → (∀ R ∈ A, IsPrincipalAt (pullback W c) R) →
  (∀ w ∈ F.tube A, idealNorm W J₁ w = idealNorm W (idealMul J₂ c) w) → IsOpenSubspace A (normalizedBlowup W J₁)
def IteratedBlowupIsBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) J J',
  F.IsAdmissibleIdeal F.X J → F.IsAdmissibleIdeal (normalizedBlowup F.X J) J' → ∃ (J'' : IdealSheaf k K) (d : ℕ), F.IsAdmissibleIdeal F.X J'' ∧
    normalizedBlowup F.X J'' = normalizedBlowup (normalizedBlowup F.X J) J' ∧
    ∀ w ∈ F.tube F.X, idealNorm F.X J'' w = idealNorm F.X J w ^ d * idealNorm (normalizedBlowup F.X J) J' w
def ExtendByClosureIsQIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) W V J,
  F.IsBlowupModel W → IsOpenSubspace V W → V.Nonempty → F.G.IsCoveredByHomogeneousCharts V → F.IsAdmissibleIdeal V J →
  F.IsAdmissibleIdeal W (extendByClosure V J) ∧ ∀ R ∈ V, extendByClosure V J R = J R
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
