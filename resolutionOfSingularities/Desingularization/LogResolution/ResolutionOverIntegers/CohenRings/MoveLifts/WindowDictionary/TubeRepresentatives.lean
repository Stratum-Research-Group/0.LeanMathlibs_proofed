import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RestrictedFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ : Type u} [CommRing Λ] {m : ℕ} {t : Fin m → Λ} {K : Type u} [Field K] [Algebra Λ K]

theorem untiltIdealNorm_eq_idealNorm_of_liesOver {P : UntiltPoint Vp Λ K t} {w : LocalSeminorm Λ K} (h : P.LiesOver w) (W : PointSpace Λ K) (J : IdealSheaf Λ K) :
    untiltIdealNorm W J P = idealNorm W J w := by
  unfold untiltIdealNorm idealNorm IsCenter LocalSeminorm.IsCentredAt
  rw [h.1]
  simp only [h.2]

theorem isRestriction_of_isImageUntiltPoint {Kh : Type u} [Field Kh] [Algebra Λ Kh] [Algebra K Kh] [IsScalarTower Λ K Kh]
    {ι : K →ₐ[Λ] Kh} (c1 : ∀ x : K, algebraMap K Kh x = ι x) {P : UntiltPoint Vp Λ K t} {Ph : UntiltPoint Vp Λ Kh t}
    (hq : IsImageUntiltPoint P Ph) : UntiltPointRestriction.IsRestriction ι Ph P := by
  obtain ⟨h, hR, hη⟩ := hq
  refine ⟨h, ?_, fun x hx hx' => ?_⟩
  · ext x
    rw [Subalgebra.mem_comap, hR, c1]
  · have hx'' : algebraMap K Kh x ∈ Ph.R := by rw [c1]; exact hx'
    have e1 := hη x hx hx''
    have e2 : (⟨ι x, hx'⟩ : Ph.R) = ⟨algebraMap K Kh x, hx''⟩ := Subtype.ext (c1 x).symm
    rw [eq_cast_iff_heq, e2, e1]
    exact (cast_heq _ _).symm

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

def RestrictTubePointMemBoundaryPoints (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : Prop :=
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om →
  ∀ (P : UntiltPoint Vp Λ KV t) (Ph : UntiltPoint Vp Λ yy.tiltData.Kh t) (w : LocalSeminorm Λ yy.tiltData.Kh), IsImageUntiltPoint P Ph → Ph.LiesOver w →
    w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F yy.tiltData.T.F.X → P ∈ boundaryPoints (Vp := Vp) (t := t) F V

def HasTiltPartnerOfSameGeometricCenter (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : Prop :=
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om →
  ∀ (P : UntiltPoint Vp Λ KV t) (Ph Ph' : UntiltPoint Vp Λ yy.tiltData.Kh t) (R' : Subalgebra Λ yy.tiltData.Kh) (w : LocalSeminorm Λ yy.tiltData.Kh),
    IsImageUntiltPoint P Ph → IsImageUntiltPoint P Ph' → R' ∈ yy.tiltData.T.F.X → HasSameGeometricCenter Ph Ph' R' → Ph.LiesOver w →
    w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F yy.tiltData.T.F.X → ∃ τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb, yy.tiltData.T.Corresponds Ph' τ

def ExistsTubeRepresentatives (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : Prop :=
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om →
  ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (J₀ : IdealSheaf Λ KV) (J' : IdealSheaf Λ yy.tiltData.Kh),
    IsCoherentIdeal V J₀ → IsCoherentIdeal yy.tiltData.T.F.X J' → P ∈ boundaryPoints (Vp := Vp) (t := t) F V → UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → yy.tiltData.T.Corresponds P' τ →
    ∃ (P₀ : UntiltPoint Vp Λ KV t) (P₀' : UntiltPoint Vp Λ yy.tiltData.Kh t) (w : LocalSeminorm Λ KV) (w' : LocalSeminorm Λ yy.tiltData.Kh), IsImageUntiltPoint P₀ P₀' ∧
      P₀.LiesOver w ∧ P₀'.LiesOver w' ∧ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.FV V ∧ w' ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F yy.tiltData.T.F.X ∧
      untiltIdealNorm V J₀ P₀ = untiltIdealNorm V J₀ P ∧ untiltIdealNorm yy.tiltData.T.F.X J' P₀' = untiltIdealNorm yy.tiltData.T.F.X J' P'

theorem homogeneousIdealDescendsAlongProjection_of_normDescent {eqv : PointSpace Λ KV → Prop} (hD : ∀ {e : ℕ} {s : Fin e → Λ} {φ : Λ →+* Λ} (hW : FrobeniusLiftBase Λ p kb red s t φ), NormDescentAlongLocallyProductMap Vp Λ kb hW)
    (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (hDn : RestrictTubePointMemBoundaryPoints eqv yy) (hFP : HasTiltPartnerOfSameGeometricCenter eqv yy) (hRep : ExistsTubeRepresentatives eqv yy) : HomogeneousIdealDescendsAlongProjection eqv yy := by
  intro hstd J' hJi hJinv hJc hfib
  obtain ⟨⟨e₀, s₀, φ₀, hW⟩, hsc, -, hFp, hF1, -, hAC, ⟨hmod, -⟩, -⟩ := id hstd
  obtain ⟨c1, -⟩ := yy.tiltData.clauses
  obtain ⟨hOnto, hπ, hOh, hOpen, hInvV, hLiftingProperty, hGenericFibers, φ, hφi, hφ⟩ := tiltData_descentConditions yy
  obtain ⟨J₀, h0i, h0inv, h0c, h0⟩ := hD hW hAC hF1 KV yy.tiltData.Kh j (j + yy.tiltData.r) yy.FV yy.tiltData.T.F V J' φ
    (yy.FV_p.trans hFp) (boundaryContainsParameters_restrictedFrame yy hmod hsc) hφi hφ hInvV
    hOnto hLiftingProperty hGenericFibers hπ hOpen (by rw [hOh]; exact hJi) (by rw [hOh]; exact hJinv) (by rw [hOh]; exact hJc)
    (fun P Ph Ph' R' w w' hq hq' hR' hS hw hw' hwt => by
      rw [hOh] at hwt
      rw [← untiltIdealNorm_eq_idealNorm_of_liesOver hw, ← untiltIdealNorm_eq_idealNorm_of_liesOver hw']
      have hP := hDn hstd P Ph w hq hw hwt
      obtain ⟨τ₁, h1⟩ := exists_corresponds_of_mem_boundaryTube yy.tiltData.T.toSelf hW hAC hw hwt
      obtain ⟨τ₂, h2⟩ := hFP hstd P Ph Ph' R' w hq hq' hR' hS hw hwt
      exact hfib P Ph Ph' R' τ₁ τ₂ hP (isRestriction_of_isImageUntiltPoint c1 hq) (isRestriction_of_isImageUntiltPoint c1 hq') hR' hS h1 h2)
  refine ⟨J₀, h0i, by rw [← yy.FV_G]; exact h0inv, isCosupportedIn_boundaryIdeal_of_restrictedFrame yy h0c, fun P P' τ hP hR hc => ?_⟩
  obtain ⟨P₀, P₀', w, w', hq, hw, hw', hwt, hwt', e1, e2⟩ := hRep hstd P P' τ J₀ J' h0i hJi hP hR hc
  rw [← e1, ← e2, untiltIdealNorm_eq_idealNorm_of_liesOver hw, untiltIdealNorm_eq_idealNorm_of_liesOver hw']
  exact (h0 P₀ P₀' w w' hq hw hw' hwt (by rw [hOh]; exact hwt')).symm

end

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
