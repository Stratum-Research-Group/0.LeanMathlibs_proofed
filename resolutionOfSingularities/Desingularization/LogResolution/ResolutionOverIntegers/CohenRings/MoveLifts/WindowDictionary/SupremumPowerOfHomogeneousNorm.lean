import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UntiltIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UntiltCenterHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FiniteNormalizationCase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
namespace SupremumPowerHomogeneousNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallSupremumNorm

universe u

theorem boundaryContainsParameters_of_isOpenSubspace {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j m : ℕ} {t : Fin m → Λ} {F : EquivariantBoundaryVariety Λ K j}
    {W V : PointSpace Λ K} (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W) (hsc : BoundaryContainsParameters F t) (F' : EquivariantBoundaryVariety Λ K j) (hX : F'.X = V)
    (hπ : F'.π = pullback F.X F.π) : BoundaryContainsParameters F' t := by
  intro R hR i
  rw [hπ]
  rw [hX] at hR
  obtain ⟨J, -, rfl⟩ := hW
  obtain ⟨R0, hR0X, -, -, -, -, -, -, hdom⟩ := hVW.1 hR
  exact Submodule.subset_span ⟨R0, hR0X, hdom, hsc R0 hR0X i⟩

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem hasSupremumPowOfHomogeneousIdealNorm_of_finiteNormalization (hA0 : SupremumOnChart Λ p κ red s t φ) (hTw : SupremumInvariantUnderTorusTwist Λ p κ red s t φ) (hFN : FiniteNormalization Λ) :
    HasSupremumPowOfHomogeneousIdealNorm Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ Vp j F eqv V T r₀ hP hW _hZ I hI hI' hI''
  have : IsNoetherianRing Λ := hB.noeth
  have hPt : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB
  have hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hVar : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
  have hFO : FrameOfHomogeneousOpen Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.frameOfHomogeneousOpen Λ hB hFN
  have hFrameOfOpenTubeEq : FrameOfOpenTubeEq Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.frameOfOpenTubeEq Λ hB hFN
  have hIcl : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties Λ hB
  have hGl : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.existsIdealOfLocalRootsOfMaxNorm Λ
  have hBE : TubeCoveredByUntiltPoints Vp t F := hP.2.2.2.2.2.1
  have hAC : MonicPolynomialsHaveRoots Vp := hP.2.2.2.2.2.2
  obtain ⟨d, J0, hd, hJ0, hJ0c, hJ0eq⟩ := idealOfLocalChartData_of_existsIdealOfLocalRootsOfMaxNorm Λ hPt hM hVar hFO hFrameOfOpenTubeEq hGl K Vp t F V
    (fun P => ballSupNorm F V T I P) hBE hW.1 hW.2.2.1 (fun P _ => ballSupNorm_nonneg Λ F V T I P)
    (hA0 hB K Vp F eqv V T r₀ hP hW I hI hI' hI'')
  obtain ⟨W, hWm, hVW⟩ := hW.1
  have hsub : ∀ R, J0 R ⊆ idealIntegralClosure R (J0 R) := fun R x hx => (hIcl.span (R := R) (I := J0 R)).2.2.1
    (Submodule.subset_span hx)
  refine ⟨d, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureIdeal J0, hd, hIcl.idl hJ0, ?_, fun R hR f hf => ?_, fun P hP' => ?_⟩
  rotate_left
  · obtain ⟨hfR, n, hn⟩ := hJ0c R hR hf
    exact ⟨hfR, n, SetLike.coe_subset_coe.mpr (Submodule.span_mono (hsub R)) hn⟩
  · obtain ⟨⟨-, -, ⟨R, hR, hc⟩, -⟩, -⟩ := id hP'
    have hVv : IsNormalVariety V := hVar.openVar K V W (hM.var hWm).1 hVW ⟨R, hR⟩
    rw [untiltIdealNorm_integralClosureIdeal hPt hVv hJ0 hR hc, hJ0eq P hP']
  rcases V.eq_empty_or_nonempty with rfl | hne
  · intro A _ _ hAV
    obtain ⟨R, hR⟩ := spec_nonempty A
    exact absurd (hAV hR) (Set.notMem_empty R)
  obtain ⟨F', hX, hGG, hπ, hFp'⟩ := hFO K j F W V hWm hVW hne hW.2.2.1
  have hsc' : BoundaryContainsParameters F' t := boundaryContainsParameters_of_isOpenSubspace hWm hVW hP.2.1 F' hX hπ
  subst hX
  have hInv' : F'.G.IsCoveredByHomogeneousCharts F'.X := by rw [hGG]; exact hW.2.2.1
  have hcos' : IsCosupportedIn F'.X J0 (pullback F'.X F'.π) :=
    fun R' hR' f hf => hJ0c R' hR' (pullback_pullback_subset _ _ _ _ (by rw [hπ] at hf; exact hf))
  have key := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.integralClosureInvariantOfNormBound_of_finiteNormalization (V := Vp) (Λ := Λ) (κ := κ) (hB := hB) (hFN := hFN) hAC hP.2.2.1 K j F' F'.X J0
    (hFp'.trans hP.1) hsc' ⟨subset_rfl, hVW.2⟩ hInv' hJ0 hcos'
  rw [hGG] at key
  apply key
  intro Ach L fl P w g hch hinv hAV hfl hsum hov hw hg hR
  obtain ⟨-, P', hov', hP', R, hRA, -, hcw, -⟩ := exists_untiltPoint_mem_boundaryPoints_of_mem_boundaryTube hPt hM hVar hFrameOfOpenTubeEq F' hWm hVW hπ hBE hAV hw
  have hz := GaussPoint.mem_boundaryTube_of_mem_untiltTube hov' hP'.1
  have hPpts : P ∈ boundaryPoints (Vp := Vp) (t := t) F F'.X :=
    ⟨GaussPoint.mem_untiltTube_of_mem_boundaryTube hov hz, (GaussPoint.untiltIdealNorm_eq_idealNorm hov _ _).trans_lt ((GaussPoint.untiltIdealNorm_eq_idealNorm hov' _ _).symm.trans_lt hP'.2)⟩
  have hc : IsCenter P R := (GaussPoint.isCenter_iff_isCenteredAt hov).2 hcw
  have hVv : IsNormalVariety F'.X := hVar.openVar K F'.X W (hM.var hWm).1 hVW ⟨R, hAV hRA⟩
  obtain ⟨Pg, hPg, hcg, hsup, hval⟩ := hTw hB K Vp F eqv F'.X T r₀ hP hW I hI hI' hI'' Ach hch
    hinv hAV P hPpts R hRA hc g hg
  rw [← hval L fl hR hfl]
  calc Pg.seminorm (∑ l ∈ L, fl l) ≤ untiltIdealNorm F'.X J0 Pg :=
        le_untiltIdealNorm_of_mem hPt hVv hVW.2 hJ0 (hAV hRA) hcg (hsum R hRA)
    _ = ballSupNorm F F'.X T I Pg ^ d := (hJ0eq Pg hPg).symm
    _ = ballSupNorm F F'.X T I P ^ d := by rw [hsup]
    _ = untiltIdealNorm F'.X J0 P := hJ0eq P hPpts
    _ = idealNorm F'.X J0 w := GaussPoint.untiltIdealNorm_eq_idealNorm hov _ _

end SupremumPowerHomogeneousNorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
