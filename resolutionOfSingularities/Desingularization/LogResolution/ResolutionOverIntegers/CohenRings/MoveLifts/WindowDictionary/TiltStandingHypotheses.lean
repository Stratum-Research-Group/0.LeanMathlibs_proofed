import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.SupremumAsIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowPremises
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
variable {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {omD : UntiltPointRel Vp Λ KV t}

def SeminormPointLiesOver (yy : TiltFrame Vp Λ kb red F V Tv r₀ omD) (ζ : yy.A.Point) (P : UntiltPoint Vp Λ KV t) : Prop :=
  ζ ∈ yy.A.F.tube yy.A.space ∧ ∃ (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V) (z : TubeTiltPoint Vp yy.A), LiesOverSeminormPoint z.1 ζ ∧ yy.dict.lies z ⟨P, hP⟩
end

def TiltStandingHypotheses {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] (red : Λ →+* kb) {m : ℕ} {t : Fin m → Λ}
    {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV)
    (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : UntiltPointRel Vp Λ KV t) : Prop :=
  HasWittBaseOver p red t ∧ BoundaryContainsParameters F t ∧ (UntiltFieldIsValued Vp ∧ Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ Vp) ∧ F.p = p ∧
  BoundedSeminormsArePullbacks Vp kb ∧ TubeCoveredByUntiltPoints Vp t F ∧ MonicPolynomialsHaveRoots Vp ∧ WindowHypotheses (p := p) F eqv V Tv r₀ ∧ IsBoundaryNonemptyConnected F V ∧
  (∀ P Q, om P Q → omD P Q) ∧
  (∀ J, IsMonomialRadiusStable F om V Tv V J → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ Q ∈ boundaryPoints (Vp := Vp) (t := t) F V, omD P Q →
    untiltIdealNorm V J Q = untiltIdealNorm V J P)

def TiltSeminormPointsCoverOfMoveRefinement : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD,
  (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∃ ζ, SeminormPointLiesOver yy ζ P) ∧
  (∀ ζ P, SeminormPointLiesOver yy ζ P → ζ ∈ yy.A.F.tube yy.A.space ∧ P ∈ boundaryPoints (Vp := Vp) (t := t) F V ∧
    yy.A.idealNorm yy.A.F.π ζ = untiltIdealNorm F.X F.π P) ∧
  ∀ R ∈ yy.A.space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt yy.A.boundaryIdeal R

def TiltSupremumLiftsOfMoveRefinement : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD,
  ∀ J₁, IsCoherentIdeal V J₁ → F.G.IsHomogeneousIdeal V J₁ → IsCosupportedIn V J₁ (pullback F.X F.π) →
    ∃ (JG : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K) (D : ℕ), 1 ≤ D ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCoherentIdeal yy.A.space JG ∧ yy.A.F.G.IsHomogeneousIdeal yy.A.space JG ∧
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCosupportedIn yy.A.space JG yy.A.boundaryIdeal ∧ ∀ ζ P, SeminormPointLiesOver yy ζ P → yy.A.idealNorm JG ζ = ballSupNorm F V Tv J₁ P ^ D

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
