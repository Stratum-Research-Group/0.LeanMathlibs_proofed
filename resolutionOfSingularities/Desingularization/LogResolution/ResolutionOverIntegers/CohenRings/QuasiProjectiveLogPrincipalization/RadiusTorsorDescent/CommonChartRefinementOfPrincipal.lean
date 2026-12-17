import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LogLiftAtCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
universe u
namespace CommonChartRefinement
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem existsCommonChartRefinement_of_principal (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hX : ChartPointExtendsAlongChartMap.{u}) (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ)
    (hFp : F.p = p) (hsc : BoundaryContainsParameters F t) (hpinv : ∀ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPrincipalAt F.π R) (hMono : LogCoordinatesMonomialUnderDomination (p := p) F) :
    ExistsCommonChartRefinement (Vp := Vp) (κ := κ) (red := red) (s := s) (t := t) (φ := φ) F := by
  intro hB hAC W T Ua Ub hW hT hUa hUb hRefinesChart hTa hTb P hP ca cb hca hcb
  have hFN : FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  have hM : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hδ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.dimAddPDegreeEqOfDominatesAllFrames_of_finiteNormalization Λ p κ red s t φ hFN hB K j F hsc
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  subst hFp
  obtain ⟨⟨hPX, hP1, ⟨R', hR'W, hc⟩, hlt⟩, -⟩ := id hP
  obtain ⟨⟨T0, hT0m, hTT0⟩, -, hsncT, -⟩ := id hT
  obtain ⟨RT, hPointMem, hdT⟩ := hRefinesChart R' hR'W
  have hcT := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.isCenter_of_dominates hc hdT
  have h1T : (1 : K) ∉ pullback F.X F.π RT := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianElements.one_not_mem_pullback_of_isCenter F hM hT0m P hlt (hTT0.1 hPointMem) hcT
  let FF : InvertibleBoundaryVariety Λ K j F.p t := { toEquivariantBoundaryVariety := F, pe := rfl, algebraMap_mem_boundaryIdeal := hsc, pinv := hpinv }
  obtain ⟨c₀, hRTc0, -⟩ := hZ F.p κ red e m s t φ hB K j FF T0 T RT hT0m hTT0 hPointMem (hsncT RT hPointMem) h1T
  obtain ⟨c₁, La, -, hRTc1, hA1, hσa, -, -, -, Ra, hRa, hRaU, hdRa, h1a⟩ :=
    exists_zariskiChart_logLift_at_center Vp F hB hMono hT hUa hTa P hPX hP1 hlt RT hPointMem hcT ca hca c₀ hRTc0
  obtain ⟨c₂, Lb, Lr, hRTc2, hA2, hσb, hA12, hn12, hσr, Rb, hRb, hRbU, hdRb, h1b⟩ :=
    exists_zariskiChart_logLift_at_center Vp F hB hMono hT hUb hTb P hPX hP1 hlt RT hPointMem hcT cb hcb c₁ hRTc1
  have hp0 : (F.p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap Λ K)]
    exact fun h0 => hB.p_ne_zero ((FaithfulSMul.algebraMap_injective Λ K) (h0.trans (map_zero _).symm))
  have n2 := hRk F.p κ red e m s t φ hB K hp0 (pullback F.X F.π) T c₂ RT hRTc2 h1T
  have hna : ca.n = c₂.n := hδ Ua T hUa hT hTa Ra hRaU RT hPointMem hdRa h1T ca.n c₂.n
    (hRk F.p κ red e m s t φ hB K hp0 (pullback F.X F.π) Ua ca Ra hRa h1a) n2
  have hnb : cb.n = c₂.n := hδ Ub T hUb hT hTb Rb hRbU RT hPointMem hdRb h1T cb.n c₂.n
    (hRk F.p κ red e m s t φ hB K hp0 (pullback F.X F.π) Ub cb Rb hRb h1b) n2
  obtain ⟨N, hN, -⟩ := jacobianNorm_comp Vp t F hAC Ua T T ca c₁ c₂ (hna.trans hn12.symm) hn12 La Lr hA1 hσa hA12 hσr
  have hcN := JacobianNormOne.logLift_compatible_comp hN hA1 hσa hσr
  set mm : K := ((∏ i, c₂.xA i ^ c₂.C.α i : c₂.A) : K) with hmm
  have hpi : pullback F.X F.π RT = spanIn RT {mm} := c₂.pi RT hRTc2
  have hmR : mm ∈ RT := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hRTc2 (Subtype.property _)
  have hmπ : mm ∈ pullback F.X F.π RT := by rw [hpi]; exact Submodule.subset_span rfl
  have hlt1 : P.seminorm mm < 1 := (hcT.2 mm hmR).2.2 fun hu => h1T (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.one_mem_spanIn_of_isUnitIn hmπ hu)
  let w := UntiltPointSubalgebra.toLocalSeminorm hCy P
  have hvar := hM.var hT0m
  have hIT : IsCoherentIdeal T0 (pullback F.X F.π) := hvar.2.2.2.1.1
  have hIT' : IsCoherentIdeal T (pullback F.X F.π) := fun A hA hAV => hIT A hA (hAV.trans hTT0.1)
  have hCo : IsCosupportedIn T (pullback F.X F.π) (pullback F.X F.π) := by
    intro R₂ hR₂ f hf
    exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.mem_of_mem_coherentIdeal_of_chartCover hTT0.2 hIT' hR₂ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hwV : w ∈ F.tube T := ⟨hPX, hP1, RT, hPointMem, hcT⟩
  have hwX : w ∈ F.tube F.X := by rw [← hvar.2.2.2.2.1]; exact ⟨hPX, hP1, RT, hTT0.1 hPointMem, hcT⟩
  have hpos0 := hM.pos hT0m hTT0 hIT' hCo hwV
  have hpos : 0 < P.seminorm mm := by
    rcases (w.nonneg mm).lt_or_eq with h | h
    · exact h
    exfalso
    obtain ⟨R₃, -, huniq⟩ := hM.centre hT0m hwX
    have hle : idealNorm T (pullback F.X F.π) w ≤ 0 := by
      refine csSup_le ⟨w.v 0, RT, hPointMem, hcT, 0, zero_mem _, rfl⟩ ?_
      rintro r ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
      have e : R₁ = RT := (huniq R₁ ⟨hTT0.1 hR₁, hc₁⟩).trans (huniq RT ⟨hTT0.1 hPointMem, hcT⟩).symm
      subst e
      rw [hpi] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
      rw [show r • mm = (r : K) * mm from rfl, w.mul _ (hcT.1 r.2) _ (hcT.1 hmR), ← h, mul_zero]
    linarith
  obtain ⟨jj, τ, hl⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.exists_isChartLift_of_isCenter_of_monomial_lt_one hX hAC hCy c₂ P RT hcT hRTc2 hpos hlt1
  exact ⟨c₂, hna, hnb, N, Lb, jj, τ, hA1.trans hA12, hcN, hA2, hσb, hl⟩
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem commonChartRefinementOfBaseGermOfPrincipal_of_chartExists (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hX : ChartPointExtendsAlongChartMap.{u})
    (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ) (gM : LogCoordinatesMonomialAtAllTowerLevels Λ p κ red s t φ) : CommonChartRefinementOfBaseGermOfPrincipal Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ V B T hG hGood hOK hPB i hF
  have hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  let F₀ : InvertibleBoundaryVariety Λ K 0 p t := { toEquivariantBoundaryVariety := B.F, pe := hOK.1, algebraMap_mem_boundaryIdeal := hOK.2.1, pinv := hPB }
  have hsc : BoundaryContainsParameters (T.X' i).F t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.boundaryContainsParameters_of_frameOverBase hBase F₀ (T.X' i)
  have hpinv : ∀ R ∈ (T.X' i).F.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPrincipalAt (T.X' i).F.π R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase hBase hPB (T.X' i)
  exact existsCommonChartRefinement_of_principal V (T.X' i).F hZ hX hRk ((T.X' i).pEq.trans hOK.1) hsc hpinv (gM hB K O V B T hG hGood hOK i)

theorem jacobianChartIndependentOfBaseGermOfPrincipal_of_refinement (h1 : CommonChartRefinementOfBaseGermOfPrincipal Λ p κ red s t φ) (hI : JacobianNormEqOneOfBaseGerm Λ p κ red s t φ) :
    JacobianChartIndependentOfBaseGermOfPrincipal Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ V B T hG hGood hOK hPB i hF
  exact JacobianNormOne.jacobianNormIndependentOfCharts_of_commonRefinement V (T.X' i).F hB (h1 hB K O V B T hG hGood hOK hPB i hF)
    (hI hB K O V B T hG hGood hOK i hF)
end

end CommonChartRefinement
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
