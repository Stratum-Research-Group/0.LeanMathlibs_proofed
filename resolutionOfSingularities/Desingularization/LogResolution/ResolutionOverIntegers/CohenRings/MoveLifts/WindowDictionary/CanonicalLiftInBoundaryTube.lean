import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CanonicalLiftUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace CanonicalLift
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow in
theorem existsCanonicalLiftInBoundaryTube (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] :
    TiltIdealCorrespondence.ExistsCanonicalLiftInBoundaryTube p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy P P' τ hPz h1 h3 _hk
  haveI : FaithfulSMul Λ yy.tiltData.Kh := by
    rw [faithfulSMul_iff_algebraMap_injective]
    have e : algebraMap Λ yy.tiltData.Kh = (yy.tiltData.ι : KV →+* yy.tiltData.Kh).comp (algebraMap Λ KV) := by
      ext a; simp
    rw [e]
    exact (yy.tiltData.ι : KV →+* yy.tiltData.Kh).injective.comp (FaithfulSMul.algebraMap_injective Λ KV)
  have hC : UntiltFieldIsValued Vp := hstd.2.2.1.1
  obtain ⟨D, hD, jl, τc, hL, hT, hCr⟩ := h3
  obtain ⟨hsub, hL1, hL2, hL3, hL4⟩ := id hL
  have hDR : D.R ≤ P'.R := fun x hx => hsub ⟨x, hx⟩
  obtain ⟨hDch, hDX, hDπ⟩ := yy.tiltData.T.chR D hD
  have hRRs : localizedSupport P' hDR ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R := ⟨vanishingPrime P' hDR, vanishingPrime_isPrime P' hDR, rfl⟩
  have hX0 : (shadow P' hDR).R ∈ yy.tiltData.T.F.X := hDX hRRs
  have hpi := NormFunctionTransfer.seminorm_uniformizer_of_isChartLift Vp D P' jl hL
  have hπU' : IsUnitIn P'.R ((D.πR : D.R) : yy.tiltData.Kh) :=
    isUnitIn_of_seminorm_ne_zero P' (hsub D.πR) (by rw [hpi.1]; exact ne_of_gt hpi.2.1)
  have hπRR : ((D.πR : D.R) : yy.tiltData.Kh) ∈ localizedSupport P' hDR := le_localizedSupport P' hDR D.πR.2
  have hπU : IsUnitIn (shadow P' hDR).R ((D.πR : D.R) : yy.tiltData.Kh) := (isUnitIn_support_iff_isUnitIn_localizedSupport P' hDR hπRR).1 hπU'
  have h1π : (1 : yy.tiltData.Kh) ∈ yy.tiltData.T.F.π (shadow P' hDR).R := by
    show (1 : yy.tiltData.Kh) ∈ yy.tiltData.T.F.π (localizedSupport P' hDR)
    rw [← pullback_eq_boundaryIdeal yy.tiltData.T.F hDch hDX hRRs (isUnitIn_or_isUnitIn_of_add (shadow P' hDR))]
    rw [hDπ _ hRRs]
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.one_mem_spanIn_of_isUnitIn (Submodule.subset_span rfl) hπU
  obtain ⟨Rc, hRc, hcc⟩ := exists_isCenter_of_le_one (shadow P' hDR) D.R (fun a =>
    ⟨le_localizedSupport P' hDR a.2, by rw [shadow_seminorm P' hDR (le_localizedSupport P' hDR a.2)]; exact NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift Vp D P' jl hL a⟩)
  have hRcX : Rc ∈ yy.tiltData.T.F.X := hDX hRc
  have hvπ : (shadow P' hDR).seminorm ((D.πR : D.R) : yy.tiltData.Kh) < 1 := by
    rw [shadow_seminorm P' hDR hπRR, hpi.1]; exact hpi.2.2
  have hπRc : ((D.πR : D.R) : yy.tiltData.Kh) ∈ Rc := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hRc D.πR.2
  have huin : untiltIdealNorm yy.tiltData.T.F.X yy.tiltData.T.F.π (shadow P' hDR) < 1 := by
    obtain ⟨q, hq, rfl⟩ := id hRc
    refine lt_of_le_of_lt (MoveInvariantSeminorm.untiltIdealNorm_le_of_valuation_le_generators hC _ hRcX hcc (fun R' hR' hc' =>
      MoveInvariantSeminorm.center_unique hC yy.tiltData.T.F.var.2 _ hR' hRcX hc' hcc) (S := {((D.πR : D.R) : yy.tiltData.Kh)})
      (Set.singleton_subset_iff.2 hπRc) ?_ _ ?_ (fun s hs => le_of_eq (congrArg _ hs))) hvπ
    · rw [← hDπ _ hRc]
      refine (pullback_eq_boundaryIdeal _ hDch hDX hRc fun x hx y hy hxy => ?_).symm
      by_contra hn
      rw [not_or] at hn
      obtain ⟨w, hwR, hwv⟩ := exists_localSeminorm_eq (shadow P' hDR)
      have h1 := (hcc.2 x hx).2.2 hn.1
      have h2 := (hcc.2 y hy).2.2 hn.2
      have h3 := w.add x (hwR ▸ hcc.1 hx) y (hwR ▸ hcc.1 hy)
      simp only [hwv] at h3
      exact (hcc.2 _ hxy.1).2.1 (lt_of_le_of_lt h3 (max_lt h1 h2)) hxy
    · rw [shadow_seminorm P' hDR hπRR, hpi.1]; exact hpi.2.1.le
  have hpts : shadow P' hDR ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X :=
    ⟨⟨hX0, h1π, ⟨Rc, hRcX, hcc⟩, huin⟩, huin⟩
  obtain ⟨w, hw⟩ := exists_localSeminorm_eq (shadow P' hDR)
  have htube : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F yy.tiltData.T.F.X := by
    refine ⟨by rw [hw.1]; exact hX0, by rw [hw.1]; exact h1π, Rc, ⟨hRcX, ?_⟩, (isCenteredAt_iff_isCenter hw Rc).2 hcc⟩
    rw [hDπ Rc hRc, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.one_mem_spanIn_singleton_iff hπRc]
    exact ((hcc.2 _ hπRc).2).1 hvπ
  obtain ⟨hξ, hRP, hη⟩ := h1
  obtain ⟨R₂, hR₂, hι₂, hιN₂⟩ := yy.tiltData.clauses.2.2.2.1 _ hX0
  have hR₂V : R₂ ∈ V := by rw [← yy.FV_X]; exact hR₂
  obtain ⟨⟨W, ⟨J, -, rfl⟩, hVW⟩, -⟩ := hstd.2.2.2.2.2.2.2.1
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd₀⟩ := hVW.1 hR₂V
  have hPX : P.R ∈ F.X := hPz.1.1
  have hmemP : ∀ x ∈ R₂, x ∈ P.R := fun x hx => by
    rw [hRP]; exact localizedSupport_le_support P' hDR (hι₂ x hx)
  have hdP : Dominates P.R R₂ := by
    refine ⟨hmemP, fun x hx => ⟨hmemP x hx.1, fun hu => ?_⟩⟩
    have hne : P.η ⟨x, hmemP x hx.1⟩ ≠ 0 := (eval_ne_zero_iff_isUnitIn P ⟨x, hmemP x hx.1⟩).2 hu
    have hιx := hιN₂ x hx
    rw [hη x (hmemP x hx.1) (localizedSupport_le_support P' hDR hιx.1), Ne, cast_eq_zero_iff hξ] at hne
    have hu' : IsUnitIn P'.R (yy.tiltData.ι x) := (eval_ne_zero_iff_isUnitIn P' ⟨_, localizedSupport_le_support P' hDR hιx.1⟩).1 hne
    exact hιx.2 ((isUnitIn_support_iff_isUnitIn_localizedSupport P' hDR hιx.1).1 hu')
  have eP : R₀ = P.R := eq_of_dominates_of_mem_space F hPX hR₀ (isUnitIn_or_isUnitIn_of_add P) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.dominates_trans hdP hd₀)
  have hR₂eq : R₂ = P.R := le_antisymm hdP.1 (eP ▸ hd₀.1)
  have hRestr : UntiltPointRestriction.IsRestriction yy.tiltData.ι (shadow P' hDR) P := by
    refine ⟨hξ, ?_, fun x hx hx' => hη x hx (localizedSupport_le_support P' hDR hx')⟩
    ext x
    constructor
    · intro hx
      rw [← hR₂eq] at hx
      exact hι₂ x hx
    · intro hx
      rw [hRP]
      exact localizedSupport_le_support P' hDR hx
  have hCorr : yy.tiltData.T.Corresponds (shadow P' hDR) τ :=
    ⟨D, hD, jl, τc, ⟨fun x => le_localizedSupport P' hDR x.2, hL1, hL2, hL3, hL4⟩, hT, hCr⟩
  exact ⟨shadow P' hDR, w, hRestr, hCorr, hpts, hw, htube⟩

end CanonicalLift
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
