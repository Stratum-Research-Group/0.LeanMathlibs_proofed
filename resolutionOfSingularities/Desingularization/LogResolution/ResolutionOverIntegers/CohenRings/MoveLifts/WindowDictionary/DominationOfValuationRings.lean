import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.DominationAndRadical
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RestrictionOfUntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace LiftConstOnBlowupTransfer

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem eq_of_dominates_of_valuationRing (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) :
    ∀ R ∈ V, ∀ R' ∈ V, ∀ Ov : Subalgebra Λ KV, (∀ x : KV, x ∈ Ov ∨ x⁻¹ ∈ Ov) → Dominates Ov R →
      Dominates Ov R' → R = R' := by
  obtain ⟨-, -, -, -, -, -, -, hW, -⟩ := hstd
  obtain ⟨⟨W, hWm, hVW⟩, -⟩ := hW
  intro R hR R' hR'
  exact modelsSeparated Λ KV j F W hWm R (hVW.1 hR) R' (hVW.1 hR')

theorem embedding_mem_monomial_pullback (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    {I : IdealSheaf Λ KV} {P : UntiltPoint Vp Λ KV t} {P' : UntiltPoint Vp Λ yy.tiltData.Kh t} (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P)
    {R' : Subalgebra Λ yy.tiltData.Kh} (hc' : IsCenter P' R') {R : Subalgebra Λ KV} (hR : R ∈ normalizedBlowup V I)
    (h1 : ∀ x ∈ R, yy.tiltData.ι x ∈ R') (h2 : ∀ x ∈ nonUnitsIn R, yy.tiltData.ι x ∈ nonUnitsIn R')
    {m : KV} (hm : m ∈ boundaryMonoid (pullback F.X F.π) R) :
    yy.tiltData.ι m ∈ boundaryMonoid (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) R' := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have hsep := eq_of_dominates_of_valuationRing hstd
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, dR⟩ := hR
  have cR : IsCenter P R := LiftNormAndSncPrincipalTransfer.isCenter_of_dominates (LiftNormAndSncPrincipalTransfer.isCenter_comap_of_isRestriction hr hc') (LiftNormAndSncPrincipalTransfer.dominates_comap h1 h2)
  have cR₀ : IsCenter P R₀ := LiftNormAndSncPrincipalTransfer.isCenter_of_dominates cR dR
  have hdown := yy.tiltData.clauses.2.2.2.1
  have hpull := yy.tiltData.clauses.2.2.2.2.2.2.2.2.1
  have hmR' : yy.tiltData.ι m ∈ R' := h1 m hm.1
  refine ⟨hmR', fun h => hm.2.1 ((map_eq_zero yy.tiltData.ι).1 h), ?_⟩
  apply spanIn_subset_radicalIn le_rfl hmR'
  rintro f ⟨S', hS', dS', hf⟩
  obtain ⟨S₀, hS₀, e1, e2⟩ := hdown S' hS'
  have hf' : f ∈ pullback yy.tiltData.T.F.X yy.tiltData.T.F.π S' := Submodule.subset_span ⟨S', hS', dominates_refl S', hf⟩
  rw [hpull S' hS' S₀ hS₀ e1 e2] at hf'
  refine spanIn_subset_radicalIn dS'.1 hmR' ?_ hf'
  rintro _ ⟨g, hg, rfl⟩
  rw [yy.FV_X, yy.FV_π] at hg
  rw [yy.FV_X] at hS₀
  have dS₀ : Dominates (R'.comap yy.tiltData.ι) S₀ :=
    LiftNormAndSncPrincipalTransfer.dominates_comap (fun x hx => dS'.1 (e1 x hx)) (fun x hx => dS'.2 (e2 x hx))
  have cS₀ := LiftNormAndSncPrincipalTransfer.isCenter_of_dominates (LiftNormAndSncPrincipalTransfer.isCenter_comap_of_isRestriction hr hc') dS₀
  obtain rfl : S₀ = R₀ := MoveInvariantSeminorm.center_unique hCy hsep P hS₀ hR₀ cS₀ cR₀
  have hgR : g ∈ radicalIn R {m} := by
    refine spanIn_subset_radicalIn dR.1 hm.1 ?_ hg
    rintro h ⟨T, hT, dT, hh⟩
    exact hm.2.2 (pullback_subset_of_dominates (dominates_trans dR dT) hh)
  obtain ⟨hgR, n, hn⟩ := hgR
  refine ⟨h1 g hgR, n, ?_⟩
  change g ^ n ∈ Submodule.span R {m} at hn
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
  change yy.tiltData.ι g ^ n ∈ Submodule.span R' {yy.tiltData.ι m}
  refine Submodule.mem_span_singleton.2 ⟨⟨yy.tiltData.ι c, h1 c c.2⟩, ?_⟩
  have e : c • m = (c : KV) * m := rfl
  rw [e] at hc
  change yy.tiltData.ι c * yy.tiltData.ι m = yy.tiltData.ι g ^ n
  rw [← map_mul, hc, map_pow]

end

end LiftConstOnBlowupTransfer

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
