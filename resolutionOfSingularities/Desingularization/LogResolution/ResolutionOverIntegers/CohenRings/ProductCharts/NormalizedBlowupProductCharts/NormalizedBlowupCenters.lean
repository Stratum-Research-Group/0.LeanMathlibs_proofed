import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.CosupportedNonvanishing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.DominationOfValuationRings
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NormAndSncPrincipalTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace NormalizedBlowupClosedUnitBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_isNormalAffineChart_mem_spec {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ C : Subalgebra k K, ToricExtension.IsNormalAffineChart C ∧ spec C ⊆ W ∧ R ∈ spec C := by
  obtain ⟨⟨s, -, -, hch, hWs⟩, -⟩ := hW
  have hR' := hR
  rw [hWs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hAs, hRA⟩ := hR'
  refine ⟨A, hch A hAs, ?_, hRA⟩
  rw [hWs]
  intro x hx
  simp only [Set.mem_iUnion]
  exact ⟨A, hAs, hx⟩

theorem mem_of_isIntegral {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∀ x : K, IsIntegral R x → x ∈ R := by
  obtain ⟨A, hA, -, q, hq, rfl⟩ := exists_isNormalAffineChart_mem_spec hW hR
  exact HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_of_isIntegral hq hA.2.2

theorem isLocalSubalgebra_of_mem {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.IsLocalSubalgebra R := by
  obtain ⟨A, -, -, q, hq, rfl⟩ := exists_isNormalAffineChart_mem_spec hW hR
  exact HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.isLocalSubalgebra_localizationAt hq

theorem exists_finite_spanIn_eq_of_isCoherentIdeal {W : PointSpace k K} (hW : IsNormalVariety W) {I : IdealSheaf k K} (hI : IsCoherentIdeal W I) {R : Subalgebra k K}
    (hR : R ∈ W) : ∃ S : Set K, S.Finite ∧ S ⊆ R ∧ I R = spanIn R S := by
  obtain ⟨A, hA, hAW, hRA⟩ := exists_isNormalAffineChart_mem_spec hW hR
  obtain ⟨S, hSf, hSA, -, hIS⟩ := hI A hA hAW
  obtain ⟨q, hq, rfl⟩ := hRA
  exact ⟨S, hSf, fun x hx => HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt A q (hSA hx), hIS _ ⟨q, hq, rfl⟩⟩

end

section
variable {Λ KV Kh : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] [Field Kh] [Algebra Λ Kh]

theorem map_mem_spanIn_of_mem_spanIn (ι : KV →ₐ[Λ] Kh) {R : Subalgebra Λ KV} {R' : Subalgebra Λ Kh} (h : ∀ x ∈ R, ι x ∈ R')
    {S : Set KV} {T : Set Kh} (hT : ∀ s ∈ S, ι s ∈ spanIn R' T) {f : KV} (hf : f ∈ spanIn R S) :
    ι f ∈ spanIn R' T := by
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => rw [map_zero]; exact (Submodule.span R' T).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (Submodule.span R' T).add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (r : KV) * x := rfl
    rw [e, map_mul]
    have e2 : ι (r : KV) * ι x = (⟨ι r, h r r.2⟩ : R') • ι x := rfl
    rw [e2]
    exact (Submodule.span R' T).smul_mem _ hx

theorem isLocalSubalgebra_comap (ι : KV →ₐ[Λ] Kh) {R : Subalgebra Λ Kh} (hR : HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.IsLocalSubalgebra R) : HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.IsLocalSubalgebra (R.comap ι) := by
  intro x hx
  rcases hR (ι x) hx with h | h
  · exact Or.inl ((LiftNormAndSncPrincipalTransfer.isUnitIn_comap_iff ι R x).2 h)
  · right
    rw [LiftNormAndSncPrincipalTransfer.isUnitIn_comap_iff, map_sub, map_one]
    exact h

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem exists_finite_spanIn_eq_seminorm_ne_zero (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    {I : IdealSheaf Λ KV} (hI : IsMonomialRadiusStable F om V Tv V I) {P : UntiltPoint Vp Λ KV t} (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V)
    {R₀ : Subalgebra Λ KV} (hR₀ : R₀ ∈ V) (hc : IsCenter P R₀) :
    ∃ S : Set KV, S.Finite ∧ S ⊆ R₀ ∧ I R₀ = spanIn R₀ S ∧ ∃ s ∈ S, P.seminorm s ≠ 0 := by
  have hVv : IsNormalVariety V := by rw [← yy.FV_X]; exact yy.FV.var
  obtain ⟨S, hSf, hSR, hIS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hVv hI.1 hR₀
  obtain ⟨-, -, -, -, -, -, -, ⟨⟨W, ⟨J, -, hWeq⟩, hVW⟩, -⟩, -⟩ := hstd
  have hVn : V ⊆ normalizedBlowup F.X J := by rw [← hWeq]; exact hVW.1
  obtain ⟨⟨hPX, hP1, -, -⟩, -⟩ := hP
  exact ⟨S, hSf, hSR, hIS, exists_toFun_ne_zero_of_isCosupportedIn F hVn hI.2.2.1
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) P) hPX hP1 hR₀ hc hSR hIS⟩

theorem exists_isCenter_normalizedBlowup_and_liftIdeal (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    {I : IdealSheaf Λ KV} (hI : IsMonomialRadiusStable F om V Tv V I) {P : UntiltPoint Vp Λ KV t} {P' : UntiltPoint Vp Λ yy.tiltData.Kh t}
    (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V) (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P)
    (hP' : P' ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X) :
    (∃ R ∈ normalizedBlowup V I, IsCenter P R) ∧ ∃ R ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P' R := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have hsep := LiftConstOnBlowupTransfer.eq_of_dominates_of_valuationRing hstd
  refine ⟨?_, ?_⟩
  · have hP0 := hP
    obtain ⟨⟨hPX, -, ⟨R₀, hR₀, hc⟩, -⟩, -⟩ := hP0
    obtain ⟨S, hSf, hSR, hIS, hne⟩ := exists_finite_spanIn_eq_seminorm_ne_zero hstd yy hI hP hR₀ hc
    exact exists_isCentredAt_mem_normalizedBlowup V I (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hCy P) R₀ S hR₀ hc hSf hSR hIS hne (mem_of_isIntegral F.var hPX)
  · obtain ⟨⟨hP'X, -, ⟨Rh, hRh, hc'⟩, -⟩, -⟩ := hP'
    obtain ⟨R₀, hR₀V, h1, h2⟩ := yy.tiltData.clauses.2.2.2.1 Rh hRh
    have hR₀ : R₀ ∈ V := by rw [← yy.FV_X]; exact hR₀V
    have dC : Dominates (Rh.comap yy.tiltData.ι) R₀ := LiftNormAndSncPrincipalTransfer.dominates_comap h1 h2
    have hcC : IsCenter P (Rh.comap yy.tiltData.ι) := LiftNormAndSncPrincipalTransfer.isCenter_comap_of_isRestriction hr hc'
    have hc : IsCenter P R₀ := LiftNormAndSncPrincipalTransfer.isCenter_of_dominates hcC dC
    obtain ⟨S, hSf, hSR, hIS, s, hsS, hsv⟩ := exists_finite_spanIn_eq_seminorm_ne_zero hstd yy hI hP hR₀ hc
    obtain ⟨Ov, hOv, dOv⟩ := HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.exists_valuation_dominates (isLocalSubalgebra_comap yy.tiltData.ι (isLocalSubalgebra_of_mem yy.tiltData.T.F.var hRh))
    have huniq : ∀ R ∈ V, Dominates (Rh.comap yy.tiltData.ι) R → R = R₀ := fun R hR d =>
      hsep R hR R₀ hR₀ Ov hOv (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.dominates_trans dOv d) (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.dominates_trans dOv dC)
    have hJ : liftIdeal yy I Rh = spanIn Rh (yy.tiltData.ι '' S) := by
      unfold liftIdeal spanIn
      congr 1
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨f, hf, rfl⟩
        refine map_mem_spanIn_of_mem_spanIn yy.tiltData.ι (R := Rh.comap yy.tiltData.ι) (fun x hx => hx) ?_ hf
        rintro g ⟨R, hR, d, hg⟩
        rw [huniq R hR d, hIS] at hg
        refine map_mem_spanIn_of_mem_spanIn yy.tiltData.ι (R := R₀) h1 ?_ hg
        intro s hs
        exact Submodule.subset_span ⟨s, hs, rfl⟩
      · apply Submodule.span_mono
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨s, ?_, rfl⟩
        unfold pullback spanIn
        refine Submodule.subset_span ⟨R₀, hR₀, dC, ?_⟩
        rw [hIS]
        exact Submodule.subset_span hs
    refine exists_isCentredAt_mem_normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hCy P') Rh (yy.tiltData.ι '' S) hRh hc'
      (hSf.image _) ?_ hJ ⟨yy.tiltData.ι s, ⟨s, hsS, rfl⟩, ?_⟩ (mem_of_isIntegral yy.tiltData.T.F.var hP'X)
    · rintro _ ⟨s, hs, rfl⟩
      exact h1 s (hSR hs)
    · show P'.seminorm (yy.tiltData.ι s) ≠ 0
      rw [← LiftNormAndSncPrincipalTransfer.seminorm_apply_of_isRestriction hr]
      exact hsv

end

end NormalizedBlowupClosedUnitBall

namespace NormalizedBlowupPolynomialLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

theorem exists_isCenter_normalizedBlowup_of_corresponds {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
    {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}
    (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    {I : IdealSheaf Λ KV} (hI : IsMonomialRadiusStable F om V Tv V I) {P : UntiltPoint Vp Λ KV t} {P' : UntiltPoint Vp Λ yy.tiltData.Kh t}
    (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V) (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P)
    (_hτ : ∃ τ : TiltPoint Vp kb yy.tiltData.Kb, yy.tiltData.T.Corresponds P' τ) (hP' : P' ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X) :
    (∃ R ∈ normalizedBlowup V I, IsCenter P R) ∧ ∃ R ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P' R :=
  NormalizedBlowupClosedUnitBall.exists_isCenter_normalizedBlowup_and_liftIdeal hstd yy hI hP hr hP'

end NormalizedBlowupPolynomialLocalization
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
