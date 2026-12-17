import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CenterComparisonOnCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.BoundaryIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CoherentTiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfTubePoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.NormalizedBlowupCenter
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.PointAtCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem boundaryHomeomorphismCoherent_of_chart (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ)
    (hTC : CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ κ hB) (hOf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.SeminormPointLiftsToUntiltPoint Λ t κ p)
    (hEveryPointCorrespondsToTilt : ∀ (n : ℕ) (S : Type u) [CommRing S], EveryPointCorrespondsToTilt V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S)
    (hUL : ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [Field Kb] [Algebra κ Kb], ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K κ Kb hB)
    (hNormBlowupValCriterion : NormalizedBlowupValuativeCriterion Λ) (hNCb : NormalizedBlowupValuativeCriterion κ) (hPA : ExistsSeminormCentredWithBoundaryNorm Λ) (hPAb : ExistsSeminormCentredWithBoundaryNorm κ)
    (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hNΛ : NormalizedBlowupProperties Λ)
    (hBk : ChartAxioms κ) (hVk : VarietyProperties κ) (hIk : IdealSheafProperties κ) (hPk : ValuativePointProperties κ) (hNk : NormalizedBlowupProperties κ) : BoundaryHomeomorphismCoherent V Λ κ hB := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj T O' Ob J Jb hM hPo
  classical
  have hCoh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.IsCoherentTiltPair T.toTiltPairWithChartBasis := ⟨T.cohere, T.basis2⟩
  have hTL : ∀ (n : ℕ) (S : Type u) [CommRing S], ExistsUniqueTeichmullerLift (p := p) (O := O) n S :=
    fun n S _ => existsUniqueTeichmullerLift n S
  have hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], TeichmullerLiftIsChartLift V n S := fun n S _ => teichmullerLiftIsChartLift V n S
  have hTPt : ExistsTiltPointOfChartPoint V Λ K κ Kb := existsTiltPointOfChartPoint V Λ K κ Kb
  have hTP : ExistsTiltPointOfTubePoint V κ := existsTiltPointOfTubePoint V κ
  have hf : ∀ R : {R // R ∈ normalizedBlowup O' J ∧ (1 : K) ∉ pullback T.F.X T.F.π R},
      ∃ Rb : {R // R ∈ normalizedBlowup Ob Jb ∧ (1 : Kb) ∉ pullback T.Fb.X T.Fb.π R}, ∃ (P : UntiltPoint V Λ K t) (τP : TiltPoint V κ Kb),
        T.Corresponds P τP ∧ IsCenterOfUntiltPointIn (normalizedBlowup O' J) P R.1 ∧ IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τP Rb.1 := by
    intro R
    obtain ⟨P, τP, Rb, hRb, hc, hu, ht⟩ :=
      BoundaryHomeomorphismCoherent.exists_corresponds_of_mem_boundary V T.toTiltPairWithChartBasis hB hAC hF1 hOf hEveryPointCorrespondsToTilt hTPt hNCb hPA hBΛ hVΛ hIΛ hPΛ hNΛ hVk hIk hPk hM
        R.2.1 R.2.2
    exact ⟨⟨Rb, hRb⟩, P, τP, hc, hu, ht⟩
  have hg : ∀ Rb : {R // R ∈ normalizedBlowup Ob Jb ∧ (1 : Kb) ∉ pullback T.Fb.X T.Fb.π R},
      ∃ R : {R // R ∈ normalizedBlowup O' J ∧ (1 : K) ∉ pullback T.F.X T.F.π R}, ∃ (P : UntiltPoint V Λ K t) (τP : TiltPoint V κ Kb),
        T.Corresponds P τP ∧ IsCenterOfUntiltPointIn (normalizedBlowup O' J) P R.1 ∧ IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τP Rb.1 := by
    intro Rb
    obtain ⟨P, τP, R, hR, hc, hu, ht⟩ :=
      BoundaryHomeomorphismCoherent.exists_corresponds_of_mem_tilt_boundary V T.toTiltPairWithChartBasis hB hAC hF1 hTP hTL hTeichmullerLiftIsChartLift hCB (hUL K Kb) hNormBlowupValCriterion hPAb hVΛ hIΛ hPΛ
        hBk hVk hIk hPk hNk hM Rb.2.1 Rb.2.2
    exact ⟨⟨R, hR⟩, P, τP, hc, hu, ht⟩
  choose f hfs using hf
  choose g hgs using hg
  have ord : ∀ {P₁ P₂ : UntiltPoint V Λ K t} {τ₁ τ₂ : TiltPoint V κ Kb} {R₁ R₂ : Subalgebra Λ K}
      {Rb₁ Rb₂ : Subalgebra κ Kb},
      T.Corresponds P₁ τ₁ → T.Corresponds P₂ τ₂ → IsCenterOfUntiltPointIn (normalizedBlowup O' J) P₁ R₁ → IsCenterOfUntiltPointIn (normalizedBlowup O' J) P₂ R₂ →
      IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τ₁ Rb₁ → IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τ₂ Rb₂ → (R₁ ≤ R₂ ↔ Rb₁ ≤ Rb₂) :=
    fun hc₁ hc₂ hu₁ hu₂ ht₁ ht₂ => BoundaryHomeomorphismCoherent.center_le_iff_tiltCenter_le_of_corresponds V T.toTiltPairWithChartBasis hB hTC hCoh hAC hBΛ hVΛ hIΛ hPΛ hNΛ
      hBk hVk hIk hPk hNk hM hPo hc₁ hc₂ hu₁ hu₂ ht₁ ht₂
  have eqv : ∀ {P₁ P₂ : UntiltPoint V Λ K t} {τ₁ τ₂ : TiltPoint V κ Kb} {R₁ R₂ : Subalgebra Λ K}
      {Rb₁ Rb₂ : Subalgebra κ Kb},
      T.Corresponds P₁ τ₁ → T.Corresponds P₂ τ₂ → IsCenterOfUntiltPointIn (normalizedBlowup O' J) P₁ R₁ → IsCenterOfUntiltPointIn (normalizedBlowup O' J) P₂ R₂ →
      IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τ₁ Rb₁ → IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τ₂ Rb₂ → (R₁ = R₂ ↔ Rb₁ = Rb₂) := by
    intro P₁ P₂ τ₁ τ₂ R₁ R₂ Rb₁ Rb₂ hc₁ hc₂ hu₁ hu₂ ht₁ ht₂
    constructor
    · intro h
      exact le_antisymm ((ord hc₁ hc₂ hu₁ hu₂ ht₁ ht₂).1 h.le) ((ord hc₂ hc₁ hu₂ hu₁ ht₂ ht₁).1 h.ge)
    · intro h
      exact le_antisymm ((ord hc₁ hc₂ hu₁ hu₂ ht₁ ht₂).2 h.le) ((ord hc₂ hc₁ hu₂ hu₁ ht₂ ht₁).2 h.ge)
  refine ⟨⟨f, g, fun R => ?_, fun Rb => ?_⟩, fun P τP R Rb hR hRb hc hu ht => ?_, fun R₁ R₂ => ?_⟩
  · obtain ⟨P, τP, hc, hu, ht⟩ := hfs R
    obtain ⟨P', τP', hc', hu', ht'⟩ := hgs (f R)
    exact Subtype.ext ((eqv hc' hc hu' hu ht' ht).2 rfl)
  · obtain ⟨P, τP, hc, hu, ht⟩ := hgs Rb
    obtain ⟨P', τP', hc', hu', ht'⟩ := hfs (g Rb)
    exact Subtype.ext ((eqv hc' hc hu' hu ht' ht).1 rfl)
  · obtain ⟨P', τP', hc', hu', ht'⟩ := hfs ⟨R, hR⟩
    exact Subtype.ext ((eqv hc' hc hu' hu ht' ht).1 rfl)
  · obtain ⟨P₁, τ₁, hc₁, hu₁, ht₁⟩ := hfs R₁
    obtain ⟨P₂, τ₂, hc₂, hu₂, ht₂⟩ := hfs R₂
    exact ord hc₁ hc₂ hu₁ hu₂ ht₁ ht₂

theorem boundaryHomeomorphismCoherent_of_valuativeCriterion (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ)
    (hTC : CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ κ hB) (hOf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.SeminormPointLiftsToUntiltPoint Λ t κ p)
    (hEveryPointCorrespondsToTilt : ∀ (n : ℕ) (S : Type u) [CommRing S], EveryPointCorrespondsToTilt V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S)
    (hUL : ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [Field Kb] [Algebra κ Kb], ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K κ Kb hB)
    (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hNΛ : NormalizedBlowupProperties Λ) (hTΛ : ValuativeCriterion Λ)
    (hBk : ChartAxioms κ) (hVk : VarietyProperties κ) (hIk : IdealSheafProperties κ) (hPk : ValuativePointProperties κ) (hNk : NormalizedBlowupProperties κ) (hTk : ValuativeCriterion κ) :
    BoundaryHomeomorphismCoherent V Λ κ hB :=
  boundaryHomeomorphismCoherent_of_chart V Λ κ hB hTC hOf hEveryPointCorrespondsToTilt hCB hUL (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.normalizedBlowupValuativeCriterion_of_properties Λ hBΛ hVΛ hNΛ hPΛ)
    (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.normalizedBlowupValuativeCriterion_of_properties κ hBk hVk hNk hPk) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsSeminormCentredWithBoundaryNorm_of_valuativeCriterion Λ hTΛ hPΛ hIΛ)
    (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsSeminormCentredWithBoundaryNorm_of_valuativeCriterion κ hTk hPk hIk) hBΛ hVΛ hIΛ hPΛ hNΛ hBk hVk hIk hPk hNk

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
