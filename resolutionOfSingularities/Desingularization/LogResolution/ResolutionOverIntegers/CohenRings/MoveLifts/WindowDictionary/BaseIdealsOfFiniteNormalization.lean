import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TubeRepresentativesOfTiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltLiftingAndDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FiniteNormalizationCase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem exists_idealSheaf_untiltIdealNorm_eq_pow_of_tiltIdeal {eqv : PointSpace Λ KV → Prop} 
    (hT : ∀ {e : ℕ} {s : Fin e → Λ} {φ : Λ →+* Λ} (hW : FrobeniusLiftBase Λ p kb red s t φ), NormFunctionTransfer Vp Λ kb hW)
    (hD : ∀ {e : ℕ} {s : Fin e → Λ} {φ : Λ →+* Λ} (hW : FrobeniusLiftBase Λ p kb red s t φ), NormDescentAlongLocallyProductMap Vp Λ kb hW)
    (hIN : HomogeneousClosureOfNormBounds Λ) (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om)
    (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (hHom : HomogeneousComponentNormLe eqv yy) :
  ∀ Ib : IdealSheaf kb yy.tiltData.Kb, IsCoherentIdeal yy.tiltData.T.Fb.X Ib → yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Ib →
    IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
    (∀ (P Q : UntiltPoint Vp Λ yy.tiltData.Kh t) (r : ℝ) (τ τ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (w w' : LocalSeminorm kb yy.tiltData.Kb),
        yy.tiltData.T.IsUniformizerNorm P r → yy.tiltData.T.InClosedBall P Q r → yy.tiltData.T.Corresponds P τ → yy.tiltData.T.Corresponds Q τ' →
        τ.LiesOver w → τ'.LiesOver w' → idealNorm yy.tiltData.T.Fb.X Ib w = idealNorm yy.tiltData.T.Fb.X Ib w') →
    (∀ (P : UntiltPoint Vp Λ KV t) (P₁ P₂ : UntiltPoint Vp Λ yy.tiltData.Kh t) (R : Subalgebra Λ yy.tiltData.Kh) (τ₁ τ₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb)
          (w₁ w₂ : LocalSeminorm kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V → UntiltPointRestriction.IsRestriction yy.tiltData.ι P₁ P → UntiltPointRestriction.IsRestriction yy.tiltData.ι P₂ P →
        R ∈ yy.tiltData.T.F.X → HasSameGeometricCenter P₁ P₂ R → yy.tiltData.T.Corresponds P₁ τ₁ → yy.tiltData.T.Corresponds P₂ τ₂ →
        τ₁.LiesOver w₁ → τ₂.LiesOver w₂ → idealNorm yy.tiltData.T.Fb.X Ib w₁ = idealNorm yy.tiltData.T.Fb.X Ib w₂) →
    ∃ (I : IdealSheaf Λ KV) (D : ℕ), 1 ≤ D ∧ IsCoherentIdeal V I ∧ F.G.IsHomogeneousIdeal V I ∧ IsCosupportedIn V I (pullback F.X F.π) ∧
      ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb),
        P ∈ boundaryPoints (Vp := Vp) (t := t) F V → UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → yy.tiltData.T.Corresponds P' τ → τ.LiesOver wb →
        untiltIdealNorm V I P = idealNorm yy.tiltData.T.Fb.X Ib wb ^ D :=
  exists_invariantIdeal_idealNorm_eq_pow_of_tiltFrame hT hstd yy (uniformizerNormPowLeIdealNorm_of_tiltFrame eqv yy) (existsHomogeneousIdealOfNormEqPow_of_homogeneousComponentNormLe hIN yy hHom)
    (homogeneousIdealDescendsAlongProjection_of_normDescent hD yy (restrictTubePointMemBoundaryPoints_tiltFrame eqv yy) (hasTiltPartnerOfSameGeometricCenter eqv yy) (existsTubeRepresentatives_tiltFrame eqv yy))

end

def ForallHomogeneousComponentNormLe (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] :
    Prop := ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
  (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t)
  (yy : TiltFrame Vp Λ kb red F V Tv r₀ om), HomogeneousComponentNormLe eqv yy

theorem existsBaseIdealOfTiltIdeal_of_finiteNormalization (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] (hFN : FiniteNormalization Λ)
    (hH : ForallHomogeneousComponentNormLe p Λ kb) : TiltIdealCorrespondence.ExistsBaseIdealOfTiltIdeal p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy
  obtain ⟨⟨e₀, s₀, φ₀, hW⟩, -, -, -, hF1, -, hAC, -⟩ := id hstd
  exact exists_idealSheaf_untiltIdealNorm_eq_pow_of_tiltIdeal (fun hW' => TiltCorrespondence.normFunctionTransfer_of_monicPolynomialsHaveRoots Vp Λ kb hW' hAC hF1)
    (fun hW' => TiltCorrespondence.normDescentAlongLocallyProductMap_of_finiteNormalization Vp Λ kb hW' hFN) (TiltCorrespondence.homogeneousClosureOfNormBounds_of_finiteNormalization Λ hW hFN) hstd yy
    (hH O Vp red t KV F eqv V Tv r₀ om yy)

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
