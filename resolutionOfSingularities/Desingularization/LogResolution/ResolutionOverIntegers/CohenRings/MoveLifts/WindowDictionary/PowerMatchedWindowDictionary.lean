import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowDictionary
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {ι : Type} {kb : ι → Type u} [∀ i, Field (kb i)]

def IsMatchedUpToPowers {kb : Type u} [Field kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (lies : A.Point → UntiltPoint Vp k K t → Prop) (V : PointSpace k K)
    (I : IdealSheaf k K) (I' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb A.K) : Prop :=
  ∃ D E : ℕ, 1 ≤ D ∧ 1 ≤ E ∧ ∀ ζ P, lies ζ P → A.idealNorm I' ζ ^ E = untiltIdealNorm V I P ^ D

structure PowerMatchedWindowDictionary {j : ℕ} (F : EquivariantBoundaryVariety k K j) (om : UntiltPointRel Vp k K t) (V : PointSpace k K) (T : IdealSheaf k K)
    (A : ∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame (kb i)) (lies : ∀ i, (A i).Point → UntiltPoint Vp k K t → Prop) : Prop where
  fin : Finite ι
  exOver : ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∃ i ζ, lies i ζ P
  under : ∀ i ζ P, lies i ζ P →
    ζ ∈ (A i).F.tube (A i).space ∧ P ∈ boundaryPoints (Vp := Vp) (t := t) F V ∧ (A i).idealNorm (A i).F.π ζ = untiltIdealNorm F.X F.π P
  snc : ∀ i, ∀ R ∈ (A i).space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt (A i).boundaryIdeal R
  fl : ∀ J, IsMonomialRadiusStable F om V T V J → ∃ (J' : ∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf (kb i) (A i).K) (D : ℕ),
    ∀ i, (A i).IsStable (J' i) ∧ IsMatchedWithExponent (A i) (lies i) V J (J' i) D
  flMono : ∀ aa, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal F V aa → ∃ aa' : ∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf (kb i) (A i).K, ∀ i, (A i).IsStable (aa' i) ∧
    IsMatchedWithExponent (A i) (lies i) V aa (aa' i) 1 ∧ ∀ R ∈ (A i).space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback (A i).space (aa' i)) R
  down : ∀ J' : ∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf (kb i) (A i).K, (∀ i, (A i).IsStable (J' i)) → ∃ (J : IdealSheaf k K) (D : ℕ), 1 ≤ D ∧
    IsMonomialRadiusStable F om V T V J ∧ ∀ i ζ P, lies i ζ P → untiltIdealNorm V J P = (A i).idealNorm (J' i) ζ ^ D
  lift : ∀ J₁, IsCoherentIdeal V J₁ → F.G.IsHomogeneousIdeal V J₁ → IsCosupportedIn V J₁ (pullback F.X F.π) →
    ∃ (JG : ∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf (kb i) (A i).K) (D : ℕ), 1 ≤ D ∧ ∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCoherentIdeal (A i).space (JG i) ∧
      (A i).F.G.IsHomogeneousIdeal (A i).space (JG i) ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCosupportedIn (A i).space (JG i) (A i).boundaryIdeal ∧
      ∀ ζ P, lies i ζ P → (A i).idealNorm (JG i) ζ = ballSupNorm F V T J₁ P ^ D
  gaussLe : ∀ i (JG : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf (kb i) (A i).K), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCoherentIdeal (A i).space JG → (A i).F.G.IsHomogeneousIdeal (A i).space JG →
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCosupportedIn (A i).space JG (A i).boundaryIdeal → ∀ (TTT : Set (UntiltPoint Vp k K t)) (f : UntiltPoint Vp k K t → ℝ), TTT ⊆ boundaryPoints F V →
    (∀ P ∈ TTT, ∀ Q ∈ boundaryPoints (Vp := Vp) (t := t) F V, IsMonomialRadiusMove F om V T P Q → Q ∈ TTT ∧ f Q = f P) →
    (∀ ζ P, P ∈ TTT → lies i ζ P → (A i).idealNorm JG ζ = f P) →
    ∀ ζ P, P ∈ TTT → lies i ζ P → ∃ η, (A i).c.IsGaussPoint ζ η ∧ (A i).idealNorm JG η ≤ (A i).idealNorm JG ζ
  supEqIdealNormOnMoveClosedSet : ∀ J₁, IsCoherentIdeal V J₁ → F.G.IsHomogeneousIdeal V J₁ → IsCosupportedIn V J₁ (pullback F.X F.π) → ∀ TTT : Set (UntiltPoint Vp k K t),
    TTT ⊆ boundaryPoints F V → (∀ P ∈ TTT, ∀ Q ∈ boundaryPoints (Vp := Vp) (t := t) F V, IsMonomialRadiusMove F om V T P Q → Q ∈ TTT ∧ untiltIdealNorm V J₁ Q = untiltIdealNorm V J₁ P) →
    ∀ P ∈ TTT, ballSupNorm F V T J₁ P = untiltIdealNorm V J₁ P
  supGe : ∀ J₁, IsCoherentIdeal V J₁ → IsCosupportedIn V J₁ (pullback F.X F.π) → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V,
    untiltIdealNorm V J₁ P ≤ ballSupNorm F V T J₁ P
  sncIff : ∀ i (I J : IdealSheaf k K) (I' J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf (kb i) (A i).K), IsMonomialRadiusStable F om V T V I →
    IsMonomialRadiusStable F om V T V J → (A i).IsStable I' → (A i).IsStable J' → IsMatchedUpToPowers (A i) (lies i) V I I' →
    IsMatchedUpToPowers (A i) (lies i) V J J' → ∀ ζ P, lies i ζ P →
    ((∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R) ↔
      ∃ R', Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCenterOnBlowup (A i).F I' ζ R' ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt (A i).boundaryIdeal R' ∧
        Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback (A i).space J') R')
  ballIff : ∀ i (I J : IdealSheaf k K) (I' J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf (kb i) (A i).K), IsMonomialRadiusStable F om V T V I →
    IsMonomialRadiusStable F om V T V J → (A i).IsStable I' → (A i).IsStable J' → IsMatchedUpToPowers (A i) (lies i) V I I' →
    IsMatchedUpToPowers (A i) (lies i) V J J' → ∀ ζ P, lies i ζ P →
    (∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
    (IsConstOnUnitBall F (normalizedBlowup V I) V J P ↔ (A i).IsDominatedAt I' J' ζ)
  ballV : ∀ i (J : IdealSheaf k K) (J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf (kb i) (A i).K), IsMonomialRadiusStable F om V T V J → (A i).IsStable J' →
    IsMatchedUpToPowers (A i) (lies i) V J J' → ∀ ζ P, lies i ζ P → (IsConstOnUnitBall F V V J P ↔ (A i).IsDominatedAt (A i).oneIdeal J' ζ)
  cen : ∀ I, IsCoherentIdeal V I → F.G.IsHomogeneousIdeal V I → IsCosupportedIn V I (pullback F.X F.π) → ∀ R ∈ normalizedBlowup V I,
    (1 : K) ∈ pullback F.X F.π R ∨ ∃ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, untiltIdealNorm F.X F.π P = Real.exp (-1) ∧ IsCenter P R
  offZ : ∀ I J, IsCoherentIdeal V I → IsCosupportedIn V I (pullback F.X F.π) → IsCoherentIdeal V J → IsCosupportedIn V J (pullback F.X F.π) →
    ∀ R ∈ normalizedBlowup V I, (1 : K) ∈ pullback F.X F.π R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R

end

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

structure PowerMatchedWindowDictionaryData (κ : Type u) [Field κ] {j : ℕ} (F : EquivariantBoundaryVariety k K j) (om : UntiltPointRel Vp k K t) (V : PointSpace k K) (T : IdealSheaf k K) where
  ι : Type
  A : ι → Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame κ
  lies : ∀ i, (A i).Point → UntiltPoint Vp k K t → Prop
  dict : PowerMatchedWindowDictionary (kb := fun _ => κ) F om V T A lies
end

variable (k : Type u) [CommRing k]

def WindowSupBoundOfPowerDictionary : Prop := ∀ (K : Type u) [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) (om : UntiltPointRel Vp k K t)
  (V : PointSpace k K) (T : IdealSheaf k K) (ι : Type) (kb : ι → Type u) [∀ i, Field (kb i)] [∀ i, Desingularization.LogResolution.FFiniteCharPos (kb i)] (A : ∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame (kb i))
  (lies : ∀ i, (A i).Point → UntiltPoint Vp k K t → Prop), PowerMatchedWindowDictionary F om V T A lies → (∀ i, CharPosWindowHypotheses (kb i)) → ExistsStableIdealDominatingPower F om V T

def WindowWeakPrincipalizationOfPowerDictionary : Prop := ∀ (K : Type u) [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) (om : UntiltPointRel Vp k K t)
  (V : PointSpace k K) (T : IdealSheaf k K) (ι : Type) (kb : ι → Type u) [∀ i, Field (kb i)] [∀ i, Desingularization.LogResolution.FFiniteCharPos (kb i)] (A : ∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame (kb i))
  (lies : ∀ i, (A i).Point → UntiltPoint Vp k K t → Prop), PowerMatchedWindowDictionary F om V T A lies → (∀ i, CharPosWindowHypotheses (kb i)) → ExistsStableBlowupOfNormRatio F om V T

def WindowPrincipalizationOfPowerDictionary : Prop := ∀ (K : Type u) [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) (om : UntiltPointRel Vp k K t)
  (V : PointSpace k K) (T : IdealSheaf k K) (ι : Type) (kb : ι → Type u) [∀ i, Field (kb i)] [∀ i, Desingularization.LogResolution.FFiniteCharPos (kb i)] (A : ∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame (kb i))
  (lies : ∀ i, (A i).Point → UntiltPoint Vp k K t → Prop), PowerMatchedWindowDictionary F om V T A lies → (∀ i, CharPosWindowHypotheses (kb i)) → ExistsStableResolvingBlowup F om V T

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
