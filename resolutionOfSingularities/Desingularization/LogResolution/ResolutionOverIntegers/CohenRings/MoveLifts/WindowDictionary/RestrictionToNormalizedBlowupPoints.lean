import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.DominationOfValuationRings
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.LiftedBlowupPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormAndLiesOver
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace LiftConstOnBlowupTransfer

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ KV Kh : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] [Field Kh] [Algebra Λ Kh] {mt : ℕ} {t : Fin mt → Λ}

def subalgebraMap (ι : KV →ₐ[Λ] Kh) {R : Subalgebra Λ KV} {R' : Subalgebra Λ Kh} (h1 : ∀ x ∈ R, ι x ∈ R') : R →+* R' :=
  (ι.toRingHom.comp (Subalgebra.val R).toRingHom).codRestrict R' (fun x => h1 x x.2)

@[simp] theorem coe_subMap (ι : KV →ₐ[Λ] Kh) {R : Subalgebra Λ KV} {R' : Subalgebra Λ Kh} (h1 : ∀ x ∈ R, ι x ∈ R')
    (x : R) : ((subalgebraMap ι h1 x : R') : Kh) = ι x := rfl

theorem nearAt_of_isRestriction {ι : KV →ₐ[Λ] Kh} {P' Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ Kh t} {P Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t}
    (hrP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P) (hrQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι Q' Q) {π : IdealSheaf Λ KV} {π' : IdealSheaf Λ Kh}
    {R : Subalgebra Λ KV} {R' : Subalgebra Λ Kh} (h1 : ∀ x ∈ R, ι x ∈ R')
    (hπ : ∀ x ∈ R, x ∈ π R → ι x ∈ π' R') (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NearAt π' R' P' Q') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NearAt π R P Q := by
  obtain ⟨ηP', ηQ', cP, cQ, ϖ, hϖ, bP, bQ, hw⟩ := h
  cases P with | mk ξP dP RP ηP kP aP bdP =>
  cases Q with | mk ξQ dQ RQ ηQ kQ aQ bdQ =>
  obtain ⟨hξP, hRP, hηP⟩ := hrP
  obtain ⟨hξQ, hRQ, hηQ⟩ := hrQ
  dsimp only at hξP hRP hηP hξQ hRQ hηQ ⊢
  subst hξP hξQ hRP hRQ
  have hmap : (Ideal.span {x : R | (x : KV) ∈ π R}).map (subalgebraMap ι h1) ≤ Ideal.span {x : R' | (x : Kh) ∈ π' R'} := by
    rw [Ideal.map_span]
    apply Ideal.span_mono
    rintro _ ⟨x, hx, rfl⟩
    exact hπ x x.2 hx
  refine ⟨ηP'.comp (subalgebraMap ι h1), ηQ'.comp (subalgebraMap ι h1), fun x hx => ?_, fun x hx => ?_, ϖ, hϖ, fun x hx => ?_,
    fun x hx => ?_, fun a wP wQ e1 e2 => hw (subalgebraMap ι h1 a) wP wQ e1 e2⟩
  · rw [hηP x hx hx, RingHom.comp_apply, cP (subalgebraMap ι h1 x) hx]; rfl
  · rw [hηQ x hx hx, RingHom.comp_apply, cQ (subalgebraMap ι h1 x) hx]; rfl
  · exact bP _ (hmap (Ideal.mem_map_of_mem _ hx))
  · exact bQ _ (hmap (Ideal.mem_map_of_mem _ hx))

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem embedding_mem_pullback_boundaryIdeal (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    {I : IdealSheaf Λ KV} {P : UntiltPoint Vp Λ KV t} {P' : UntiltPoint Vp Λ yy.tiltData.Kh t} (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P)
    {R' : Subalgebra Λ yy.tiltData.Kh} (hc' : IsCenter P' R') (hR' : R' ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I))
    {R : Subalgebra Λ KV} (hR : R ∈ normalizedBlowup V I)
    (h1 : ∀ x ∈ R, yy.tiltData.ι x ∈ R') (h2 : ∀ x ∈ nonUnitsIn R, yy.tiltData.ι x ∈ nonUnitsIn R') :
    ∀ x ∈ R, x ∈ pullback F.X F.π R → yy.tiltData.ι x ∈ pullback yy.tiltData.T.F.X yy.tiltData.T.F.π R' := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have hsep := eq_of_dominates_of_valuationRing hstd
  have : IsLocalRing R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.PullbackDomination.isLocalRing_of_mem_normalizedBlowup hR
  have hR1 := hR
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, dR⟩ := hR1
  obtain ⟨S₁, hS₁, -, -, -, -, -, -, hdS₁⟩ := hR'
  have hdown := yy.tiltData.clauses.2.2.2.1
  have hpull := yy.tiltData.clauses.2.2.2.2.2.2.2.2.1
  obtain ⟨R₀', hR₀'X, e1, e2⟩ := hdown S₁ hS₁
  have hR₀'V : R₀' ∈ V := by rw [yy.FV_X] at hR₀'X; exact hR₀'X
  have cR : IsCenter P R := LiftNormAndSncPrincipalTransfer.isCenter_of_dominates (LiftNormAndSncPrincipalTransfer.isCenter_comap_of_isRestriction hr hc') (LiftNormAndSncPrincipalTransfer.dominates_comap h1 h2)
  have cR₀ : IsCenter P R₀ := LiftNormAndSncPrincipalTransfer.isCenter_of_dominates cR dR
  have dS₀ : Dominates (R'.comap yy.tiltData.ι) R₀' :=
    LiftNormAndSncPrincipalTransfer.dominates_comap (fun y hy => hdS₁.1 (e1 y hy)) (fun y hy => hdS₁.2 (e2 y hy))
  have cR₀' := LiftNormAndSncPrincipalTransfer.isCenter_of_dominates (LiftNormAndSncPrincipalTransfer.isCenter_comap_of_isRestriction hr hc') dS₀
  obtain rfl : R₀' = R₀ := MoveInvariantSeminorm.center_unique hCy hsep P hR₀'V hR₀ cR₀' cR₀
  have key : ∀ g ∈ {g | ∃ S ∈ F.X, Dominates R S ∧ g ∈ F.π S},
      yy.tiltData.ι g ∈ pullback yy.tiltData.T.F.X yy.tiltData.T.F.π R' := by
    rintro g ⟨S₀, hS₀, hdS₀, hg⟩
    obtain ⟨S₀', hS₀', hd'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.exists_mem_space_dominates yy hR₀'V
    have he : S₀ = S₀' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.PullbackDomination.eq_of_dominates_of_isLocalRing F.var hS₀ hS₀' hdS₀ (dominates_trans dR hd')
    subst he
    have hg1 : g ∈ pullback V (pullback F.X F.π) R₀' :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.PullbackDomination.subset_pullback_pullback_of_mem hR₀'V (Submodule.subset_span ⟨S₀, hS₀, hd', hg⟩)
    have hιg : yy.tiltData.ι g ∈ pullback yy.tiltData.T.F.X yy.tiltData.T.F.π S₁ := by
      have e := hpull S₁ hS₁ R₀' hR₀'X e1 e2
      rw [yy.FV_X, yy.FV_π] at e
      rw [e]; exact Submodule.subset_span ⟨g, hg1, rfl⟩
    exact pullback_subset_of_dominates hdS₁ hιg
  intro x hxR hx
  clear hxR
  change x ∈ Submodule.span R _ at hx
  induction hx using Submodule.span_induction with
  | mem z hz => exact key z hz
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul s a _ ha =>
    have e : yy.tiltData.ι (s • a) = (⟨yy.tiltData.ι s, h1 s s.2⟩ : R') • yy.tiltData.ι a := by
      show yy.tiltData.ι ((s : KV) * a) = yy.tiltData.ι s * yy.tiltData.ι a
      rw [map_mul]
    rw [e]; exact Submodule.smul_mem _ _ ha

theorem exists_isRestriction_inUnitBall_of_inUnitBall (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    {I : IdealSheaf Λ KV} {P : UntiltPoint Vp Λ KV t} {P' : UntiltPoint Vp Λ yy.tiltData.Kh t} (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P)
    (hN : ∀ R' ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P' R' →
      ∃ R ∈ normalizedBlowup V I, (∀ x ∈ R, yy.tiltData.ι x ∈ R') ∧ ∀ x ∈ nonUnitsIn R, yy.tiltData.ι x ∈ nonUnitsIn R')
    (Q' : UntiltPoint Vp Λ yy.tiltData.Kh t)
    (hQ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) (normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I)) P' Q') :
    ∃ Q : UntiltPoint Vp Λ KV t, UntiltPointRestriction.IsRestriction yy.tiltData.ι Q' Q ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (pullback F.X F.π) (normalizedBlowup V I) P Q := by
  obtain ⟨R', hR', hs, hnear, hm⟩ := hQ'
  obtain ⟨R, hR, h1, h2⟩ := hN R' hR' hs.1
  have hrQ := isRestriction_restrictPoint yy.tiltData.ι Q'
  refine ⟨restrictUntiltPoint yy.tiltData.ι Q', hrQ, R, hR, sameGeometricCenter_of_isRestriction hr hrQ h1 h2 hs,
    nearAt_of_isRestriction hr hrQ h1 (embedding_mem_pullback_boundaryIdeal hstd yy hr hs.1 hR' hR h1 h2) hnear, fun m hmR hP hQ => ?_⟩
  obtain ⟨c, hc0, hPc, hQc⟩ := hm _ (embedding_mem_monomial_pullback hstd yy hr hs.1 hR h1 h2 hmR) (mem_of_isRestriction hr hP) (mem_of_isRestriction hrQ hQ)
  refine ⟨c, hc0, ?_, ?_⟩
  · rw [untiltFieldNorm_sub_eq_of_isRestriction hr m hP (mem_of_isRestriction hr hP)]; exact hPc
  · rw [untiltFieldNorm_sub_eq_of_isRestriction hrQ m hQ (mem_of_isRestriction hrQ hQ)]; exact hQc

end

end LiftConstOnBlowupTransfer

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
