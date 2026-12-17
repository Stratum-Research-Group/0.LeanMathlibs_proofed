import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.FractionNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UnitBallSubalgebraSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RestrictionOfUntiltPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm
namespace IntegralClosureIdealNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om omD : UntiltPointRel Vp Λ KV t}

theorem untiltIdealNorm_liftIdeal_twist_eq (hstd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD) (yy : TiltFrame Vp Λ kb red F V Tv r₀ omD)
    (J : IdealSheaf Λ KV) (hI : IsCoherentIdeal V J) (hJinv : F.G.IsHomogeneousIdeal V J) (P P'' : UntiltPoint Vp Λ yy.tiltData.Kh t) (h'' : P''.ξ = P.ξ)
    (θ : Fin (j + yy.tiltData.r) → Oˣ)
    (heig : ∀ u (x : yy.tiltData.Kh) (hx : x ∈ P.R), x ∈ yy.tiltData.T.F.G.pc u → ∃ hx'' : x ∈ P''.R,
      cast (congrArg (UntiltField Vp) h'') (P''.η ⟨x, hx''⟩) = teichmullerCharValue Vp P.ξ θ u * P.η ⟨x, hx⟩)
    (hcP : ∃ R' ∈ yy.tiltData.T.F.X, IsCenter P R') (hcP'' : ∃ R' ∈ yy.tiltData.T.F.X, IsCenter P'' R') :
    untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) P'' = untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) P := by
  classical
  obtain ⟨⟨e₀, s₀, φ₀, hW⟩, -, ⟨hC, -⟩, -⟩ := id hstd
  have hPt := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hW
  have hN := LiftedIdealNormBounds.untiltIdealNorm_liftIdeal_eq (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hW) hC yy J hI
  let P0 := LiftConstOnBlowupTransfer.restrictUntiltPoint yy.tiltData.ι P
  let P0'' := LiftConstOnBlowupTransfer.restrictUntiltPoint yy.tiltData.ι P''
  have hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P P0 := LiftConstOnBlowupTransfer.isRestriction_restrictPoint yy.tiltData.ι P
  have hr'' : UntiltPointRestriction.IsRestriction yy.tiltData.ι P'' P0'' := LiftConstOnBlowupTransfer.isRestriction_restrictPoint yy.tiltData.ι P''
  rw [hN P'' P0'' hr'' hcP'', hN P P0 hr hcP]
  obtain ⟨R', hR'X, hc'⟩ := hcP
  obtain ⟨-, -, -, hdom, -⟩ := yy.tiltData.clauses
  obtain ⟨R₀, hR₀, hsub, hnon⟩ := hdom R' hR'X
  have hd := LiftedIdealNormBounds.dominates_comap yy.tiltData.ι hsub hnon
  have hcomap : IsCenter P0 (R'.comap yy.tiltData.ι) := by
    refine LiftedIdealNormBounds.isCenter_of_isRestriction hr hc' (fun x hx => hx) ?_
    rintro x ⟨hx, hnu⟩
    refine ⟨hx, fun hU => hnu ⟨hx, fun h0 => hU.2.1 (by rw [h0, map_zero]), ?_⟩⟩
    change yy.tiltData.ι x⁻¹ ∈ R'
    rw [map_inv₀]; exact hU.2.2
  have hc₀ : IsCenter P0 R₀ := LiftedIdealNormBounds.isCenter_of_dominates hcomap hd
  obtain ⟨A, hAc, hAi, hR₀A, hAV⟩ := yy.FV.inv R₀ hR₀
  have hAR₀ : A ≤ R₀ := by
    obtain ⟨q, -, rfl⟩ := hR₀A
    exact HomogeneousIdealNorm.le_localizationAt A q
  obtain ⟨w0, hw0⟩ := untiltPointHasSeminorm Λ t KV p O Vp hC P0
  obtain ⟨w0'', hw0''⟩ := untiltPointHasSeminorm Λ t KV p O Vp hC P0''
  have hwOld := yy.tiltData.clauses.2.2.2.2.2.2.2.2.2.1
  have h1 : ∀ a ∈ A, a ∈ w0.R ∧ w0.v a ≤ 1 := fun a ha => by
    rw [hw0.1, hw0.2]; exact ⟨hc₀.1 (hAR₀ ha), (hc₀.2 a (hAR₀ ha)).1⟩
  have hhom : ∀ e, ∀ a ∈ A, a ∈ yy.FV.G.pc e → a ∈ w0''.R ∧ w0''.v a = w0.v a := by
    intro e a ha hae
    have haP : yy.tiltData.ι a ∈ P.R := hc₀.1 (hAR₀ ha)
    obtain ⟨hx'', eη⟩ := heig _ (yy.tiltData.ι a) haP (hwOld e a hae)
    refine ⟨by rw [hw0''.1]; exact hx'', ?_⟩
    rw [hw0''.2, hw0.2, LiftedIdealNormBounds.seminorm_eq_of_isRestriction hr'' a, LiftedIdealNormBounds.seminorm_eq_of_isRestriction hr a]
    exact HomogeneousIdealNorm.seminorm_eq_of_eval_eq_teichmullerCharValue_mul h'' haP hx'' eη
  have h1'' : ∀ a ∈ A, a ∈ w0''.R ∧ w0''.v a ≤ 1 := by
    refine Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.homogeneous_induction yy.FV.G hAi (fun b => b ∈ w0''.R ∧ w0''.v b ≤ 1) ?_ ?_ ?_
    · intro e b hb hbe
      obtain ⟨hm, hv⟩ := hhom e b hb hbe
      exact ⟨hm, by rw [hv]; exact (h1 b hb).2⟩
    · exact ⟨w0''.R.zero_mem, by rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.localSeminorm_apply_zero]; exact zero_le_one⟩
    · intro x y hx hy
      exact ⟨w0''.R.add_mem hx.1 hy.1, (w0''.add x hx.1 y hy.1).trans (max_le hx.2 hy.2)⟩
  have hJinv' : yy.FV.G.IsHomogeneousIdeal yy.FV.X J := by rw [yy.FV_G, yy.FV_X]; exact hJinv
  have hAV' : spec A ⊆ yy.FV.X := hAV
  have key := HomogeneousIdealNorm.idealNorm_eq_of_seminorm_eq_on_homogeneous hPt yy.FV hAc hAi hAV' hJinv' h1 h1'' (fun u a ha hau => (hhom u a ha hau).2)
  rw [yy.FV_X] at key
  rw [ExistsDescentOfBallConstTiltIdeal.untiltIdealNorm_eq_idealNorm_of_liesOver hw0'' V J, ExistsDescentOfBallConstTiltIdeal.untiltIdealNorm_eq_idealNorm_of_liesOver hw0 V J, key]

end IntegralClosureIdealNorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm
