import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.WindowDictionary
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
variable {ι : Type} {kb : ι → Type u} [∀ i, Field (kb i)]

def IdealNormsMatchUpToPowers {kb : Type u} [Field kb] (A : Desingularization.LogResolution.FrameTowers.LocalizedFrame kb) (lies : A.Point → UntiltPoint Vp k K → Prop) (V : PointSpace k K)
    (I : IdealSheaf k K) (I' : Desingularization.LogRegularModels.IdealSheaf kb A.K) : Prop :=
  ∃ D E : ℕ, 1 ≤ D ∧ 1 ≤ E ∧ ∀ ζ P, lies ζ P → A.idealNorm I' ζ ^ E = untiltIdealNorm V I P ^ D

structure PowerMatchedWindowDictionary {j : ℕ} (F : EquivariantBoundaryVariety k K j) (om : MoveRelation Vp k K) (V : PointSpace k K) (T : IdealSheaf k K)
    (A : ∀ i, Desingularization.LogResolution.FrameTowers.LocalizedFrame (kb i)) (lies : ∀ i, (A i).Point → UntiltPoint Vp k K → Prop) : Prop where
  fin : Finite ι
  exOver : ∀ P ∈ boundaryUntiltPoints (Vp := Vp) F V, ∃ i ζ, lies i ζ P
  under : ∀ i ζ P, lies i ζ P →
    ζ ∈ (A i).F.tube (A i).space ∧ P ∈ boundaryUntiltPoints (Vp := Vp) F V ∧ (A i).idealNorm (A i).F.π ζ = untiltIdealNorm F.X F.π P
  snc : ∀ i, ∀ R ∈ (A i).space, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (A i).uniformizerIdeal R
  fl : ∀ J, IsRadiusStable F om V T V J → ∃ (J' : ∀ i, Desingularization.LogRegularModels.IdealSheaf (kb i) (A i).K) (D : ℕ),
    ∀ i, (A i).IsStableIdeal (J' i) ∧ IdealNormsMatch (A i) (lies i) V J (J' i) D
  flMono : ∀ aa, IsInvertibleMonomialIdeal F V aa → ∃ aa' : ∀ i, Desingularization.LogRegularModels.IdealSheaf (kb i) (A i).K, ∀ i, (A i).IsStableIdeal (aa' i) ∧
    IdealNormsMatch (A i) (lies i) V aa (aa' i) 1 ∧ ∀ R ∈ (A i).space, Desingularization.LogResolution.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback (A i).space (aa' i)) R
  down : ∀ J' : ∀ i, Desingularization.LogRegularModels.IdealSheaf (kb i) (A i).K, (∀ i, (A i).IsStableIdeal (J' i)) → ∃ (J : IdealSheaf k K) (D : ℕ), 1 ≤ D ∧
    IsRadiusStable F om V T V J ∧ ∀ i ζ P, lies i ζ P → untiltIdealNorm V J P = (A i).idealNorm (J' i) ζ ^ D
  lift : ∀ J₁, IsCoherentIdeal V J₁ → F.G.IsHomogeneousIdeal V J₁ → IsCosupportedIn V J₁ (pullback F.X F.π) →
    ∃ (JG : ∀ i, Desingularization.LogRegularModels.IdealSheaf (kb i) (A i).K) (D : ℕ), 1 ≤ D ∧ ∀ i, Desingularization.LogRegularModels.IsCoherentIdeal (A i).space (JG i) ∧
      (A i).F.G.IsInvariantIdeal (A i).space (JG i) ∧ Desingularization.LogRegularModels.IsCosupportedIn (A i).space (JG i) (A i).uniformizerIdeal ∧
      ∀ ζ P, lies i ζ P → (A i).idealNorm (JG i) ζ = ballSupNorm F V T J₁ P ^ D
  gaussLe : ∀ i (JG : Desingularization.LogRegularModels.IdealSheaf (kb i) (A i).K), Desingularization.LogRegularModels.IsCoherentIdeal (A i).space JG → (A i).F.G.IsInvariantIdeal (A i).space JG →
    Desingularization.LogRegularModels.IsCosupportedIn (A i).space JG (A i).uniformizerIdeal → ∀ (TTT : Set (UntiltPoint Vp k K)) (f : UntiltPoint Vp k K → ℝ), TTT ⊆ boundaryUntiltPoints F V →
    (∀ P ∈ TTT, ∀ Q ∈ boundaryUntiltPoints (Vp := Vp) F V, IsRadiusMove F om V T P Q → Q ∈ TTT ∧ f Q = f P) →
    (∀ ζ P, P ∈ TTT → lies i ζ P → (A i).idealNorm JG ζ = f P) →
    ∀ ζ P, P ∈ TTT → lies i ζ P → ∃ η, (A i).c.IsGaussPoint ζ η ∧ (A i).idealNorm JG η ≤ (A i).idealNorm JG ζ
  supEqIdealNormOnMoveClosedSet : ∀ J₁, IsCoherentIdeal V J₁ → F.G.IsHomogeneousIdeal V J₁ → IsCosupportedIn V J₁ (pullback F.X F.π) → ∀ TTT : Set (UntiltPoint Vp k K),
    TTT ⊆ boundaryUntiltPoints F V → (∀ P ∈ TTT, ∀ Q ∈ boundaryUntiltPoints (Vp := Vp) F V, IsRadiusMove F om V T P Q → Q ∈ TTT ∧ untiltIdealNorm V J₁ Q = untiltIdealNorm V J₁ P) →
    ∀ P ∈ TTT, ballSupNorm F V T J₁ P = untiltIdealNorm V J₁ P
  supGe : ∀ J₁, IsCoherentIdeal V J₁ → IsCosupportedIn V J₁ (pullback F.X F.π) → ∀ P ∈ boundaryUntiltPoints (Vp := Vp) F V,
    untiltIdealNorm V J₁ P ≤ ballSupNorm F V T J₁ P
  sncIff : ∀ i (I J : IdealSheaf k K) (I' J' : Desingularization.LogRegularModels.IdealSheaf (kb i) (A i).K), IsRadiusStable F om V T V I →
    IsRadiusStable F om V T V J → (A i).IsStableIdeal I' → (A i).IsStableIdeal J' → IdealNormsMatchUpToPowers (A i) (lies i) V I I' →
    IdealNormsMatchUpToPowers (A i) (lies i) V J J' → ∀ ζ P, lies i ζ P →
    ((∀ R ∈ normalizedBlowup V I, IsCenterOf P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R) ↔
      ∃ R', Desingularization.LogResolution.FrameTowers.IsCenterOnNormalizedBlowup (A i).F I' ζ R' ∧ Desingularization.LogRegularModels.IsRegularWithNormalCrossings (A i).uniformizerIdeal R' ∧
        Desingularization.LogResolution.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback (A i).space J') R')
  ballIff : ∀ i (I J : IdealSheaf k K) (I' J' : Desingularization.LogRegularModels.IdealSheaf (kb i) (A i).K), IsRadiusStable F om V T V I →
    IsRadiusStable F om V T V J → (A i).IsStableIdeal I' → (A i).IsStableIdeal J' → IdealNormsMatchUpToPowers (A i) (lies i) V I I' →
    IdealNormsMatchUpToPowers (A i) (lies i) V J J' → ∀ ζ P, lies i ζ P →
    (∀ R ∈ normalizedBlowup V I, IsCenterOf P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
    (IsConstOnUnitBall F (normalizedBlowup V I) V J P ↔ (A i).ModelBoundsIdealAt I' J' ζ)
  ballV : ∀ i (J : IdealSheaf k K) (J' : Desingularization.LogRegularModels.IdealSheaf (kb i) (A i).K), IsRadiusStable F om V T V J → (A i).IsStableIdeal J' →
    IdealNormsMatchUpToPowers (A i) (lies i) V J J' → ∀ ζ P, lies i ζ P → (IsConstOnUnitBall F V V J P ↔ (A i).ModelBoundsIdealAt (A i).unitIdeal J' ζ)
  cen : ∀ I, IsCoherentIdeal V I → F.G.IsHomogeneousIdeal V I → IsCosupportedIn V I (pullback F.X F.π) → ∀ R ∈ normalizedBlowup V I,
    (1 : K) ∈ pullback F.X F.π R ∨ ∃ P ∈ boundaryUntiltPoints (Vp := Vp) F V, untiltIdealNorm F.X F.π P = Real.exp (-1) ∧ IsCenterOf P R
  offZ : ∀ I J, IsCoherentIdeal V I → IsCosupportedIn V I (pullback F.X F.π) → IsCoherentIdeal V J → IsCosupportedIn V J (pullback F.X F.π) →
    ∀ R ∈ normalizedBlowup V I, (1 : K) ∈ pullback F.X F.π R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R

end

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

structure PowerMatchedWindowDictionaryData {j : ℕ} (F : EquivariantBoundaryVariety k K j) (om : MoveRelation Vp k K) (V : PointSpace k K) (T : IdealSheaf k K) where
  ι : Type
  kb : ι → Type u
  [instField : ∀ i, Field (kb i)]
  [perf : ∀ i, PerfectField (kb i)]
  [chr : ∀ i, CharP (kb i) p]
  A : ∀ i, Desingularization.LogResolution.FrameTowers.LocalizedFrame (kb i)
  lies : ∀ i, (A i).Point → UntiltPoint Vp k K → Prop
  dict : PowerMatchedWindowDictionary F om V T A lies

attribute [instance] PowerMatchedWindowDictionaryData.instField PowerMatchedWindowDictionaryData.perf PowerMatchedWindowDictionaryData.chr
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
