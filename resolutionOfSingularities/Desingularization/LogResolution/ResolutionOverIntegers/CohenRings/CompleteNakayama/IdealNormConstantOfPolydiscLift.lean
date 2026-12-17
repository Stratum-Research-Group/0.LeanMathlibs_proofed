import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.BoundaryTubeMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem UntiltFieldNorm.false_of_ringHom_of_subsingleton (V : PerfectCompleteValuation p O) {S : Type u} [CommRing S] [Subsingleton S]
    (j : S →+* WittVector p O) : False := by
  have e : (WittVector.constantCoeff.comp j) 1 = (WittVector.constantCoeff.comp j) 0 := by
    rw [Subsingleton.elim (1 : S) 0]
  rw [map_one, map_zero] at e
  have h := congrArg V.v e
  rw [map_one, map_zero] at h
  exact one_ne_zero h

theorem idealNormConstantOnPolydisc_of_existsPolydiscLift (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ)
    (hBΛ : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hPF : ValuativePointProperties Λ) (hMid : ExistsPolydiscLiftAgreeingOnBase V Λ kb hB) :
    IdealNormConstantOnPolydisc V Λ kb hB := by
  intro hAC K Kh Kb _ _ _ _ _ _ _ _ _ jj r F T ι X Th r₀ O' J D zc x γ hD hzc hprod hr₁ hr₀ hx hα hTh hO' _hJ hH2
  by_cases hS : Nontrivial D.S
  swap
  · have : Subsingleton D.S := not_nontrivial_iff_subsingleton.1 hS
    refine ⟨∅, by simpa using hr₁, fun P Q j _ _ _ _ _ _ _ _ _ => ?_⟩
    exact (UntiltFieldNorm.false_of_ringHom_of_subsingleton V j).elim
  obtain ⟨I, hI, hmid⟩ := hMid hAC K Kh Kb jj r F T ι X Th r₀ D zc x γ hD hzc hprod (hr₀ hS) hx hα hTh
  refine ⟨I, hI, ?_⟩
  intro P Q j j' w w' hP hQ hPw hQw hwt hpoly
  have hr : 0 < r₀ := by omega
  obtain ⟨-, hAX, hg⟩ := T.chR D hD
  obtain ⟨Q0, w0, hQ0, hQ0w, hw0D⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TiltPolydiscConstOfUntiltPolydiscConst.exists_isChartLift_liesOver_boundaryTube V hBΛ hVa hId hPF T hD hQ
  have hQ0R : Q0.R ∈ spec D.R := by
    rw [← hQ0w.1]; exact (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.mem_spec_and_v_lt_one_of_mem_boundaryTube hBΛ hVa hId T.F D.R _ hAX hg (D.πR).2 w0 hw0D).1
  have hw0 : w0 ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' :=
    UntiltFieldNorm.mem_boundaryTube_of_isNear V hBΛ hVa hId hPF T hD hO' hP hQ0 hpoly.1 hQ0R hPw hQ0w hwt
  obtain ⟨τ₀', hL'⟩ := hQ.2.1
  have e1 : idealNorm O' J w' = idealNorm O' J w0 := by
    refine hH2.1 D hD Q0 Q j' j' w0 w' hQ0 hQ hQ0w hQw hw0 ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.isNear_self V D.C j', fun i => ?_⟩
    rw [sub_self, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.untiltNorm_zero, NNReal.coe_zero]
    exact mul_pos (UntiltFieldNorm.seminorm_pos_of_unit_mul_monomial V hQ0 hQ0w hr hx hα hTh)
      (by exact_mod_cast UntiltFieldNorm.untiltNorm_logFactor_pos V hQ.2.2.1 D.C j' τ₀' hL' i)
  obtain ⟨P'', j'', hP'', hP''R, hpoly'', hξ, hsupp, hval⟩ := hmid P Q0 j j' hP hQ0 hQ0R hpoly
  obtain ⟨w'', hw''⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm Λ t Kh p O V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P''
  have hw''O : w'' ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' :=
    UntiltFieldNorm.mem_boundaryTube_of_isNear V hBΛ hVa hId hPF T hD hO' hP hP'' hpoly''.1 hP''R hPw hw'' hwt
  have e2 : idealNorm O' J w'' = idealNorm O' J w := hH2.1 D hD P P'' j j'' w w'' hP hP'' hPw hw'' hwt hpoly''
  have e3 : idealNorm O' J w0 = idealNorm O' J w'' := hH2.2 P'' Q0 w'' w0 hξ hsupp hval hw'' hQ0w hw''O hw0
  rw [e1, e3, e2]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
