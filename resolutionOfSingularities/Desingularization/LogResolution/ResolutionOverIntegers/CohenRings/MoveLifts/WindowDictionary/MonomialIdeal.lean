import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.MonomialIdealMatching
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace BoundaryMonomialIdeal

noncomputable def monomialGenerator {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
    {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
    {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t} (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (b : Fin yy.tiltData.r → ℕ) : yy.A.K :=
  yy.ib (∏ i, yy.tiltData.tiltCoord i ^ b i)

noncomputable def monomialIdeal {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
    {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
    {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t} (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (b : Fin yy.tiltData.r → ℕ) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K :=
  fun R => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {monomialGenerator yy b}

end BoundaryMonomialIdeal

def MonomialIdealIsAdmissiblePrincipal : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om, ∀ b : Fin yy.tiltData.r → ℕ,
    yy.A.F.IsAdmissibleIdeal yy.A.space (BoundaryMonomialIdeal.monomialIdeal yy b) ∧
    ∀ R ∈ yy.A.space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsMonomialIdeal yy.A.boundaryIdeal (BoundaryMonomialIdeal.monomialIdeal yy b) R ∧
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.space (BoundaryMonomialIdeal.monomialIdeal yy b)) R

def MonomialNormEqLiftValue : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ aa, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal F V aa → ∀ b : Fin yy.tiltData.r → ℕ,
  (∀ R ∈ yy.tiltData.T.F.X, ∀ R₀ ∈ yy.FV.X, (∀ x ∈ R₀, yy.tiltData.ι x ∈ R) →
    (∀ x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R₀, yy.tiltData.ι x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R) → ∀ g, aa R₀ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R₀ {g} →
    ∃ u : yy.tiltData.Kh, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R u ∧ yy.tiltData.ι g = u * ∏ i, yy.tiltData.coord i ^ b i) →
  ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (D : DoubleChart p Λ yy.tiltData.Kh kb yy.tiltData.Kb)
    (jl : D.S →+* WittVector p O), UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → D ∈ yy.tiltData.T.ch → D.IsChartLift Vp P' jl →
    untiltIdealNorm V aa P = P'.seminorm (∏ i, yy.tiltData.coord i ^ b i)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
