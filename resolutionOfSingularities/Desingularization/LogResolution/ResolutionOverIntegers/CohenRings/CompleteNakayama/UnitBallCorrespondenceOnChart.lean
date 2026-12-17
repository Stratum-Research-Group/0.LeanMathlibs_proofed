import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UnitBallCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CenteredPointCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CenterComparisonOnCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.BoundaryIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.MaxNormOfGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CenteredSeminormOnNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CosupportedIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.NormalizedBlowupCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace NormalizedBlowupBall

theorem normalizedBlowup_subset_of_subset {k K : Type u} [CommRing k] [Field K] [Algebra k K] {W0 W : PointSpace k K} {J0 J : IdealSheaf k K}
    (hW : W0 ⊆ W) (hJ : ∀ R ∈ W0, J0 R = J R) : normalizedBlowup W0 J0 ⊆ normalizedBlowup W J := by
  rintro R' ⟨R, hR, j, hj, hj0, A, hA, hRA, hdom⟩
  refine ⟨R, hW hR, j, hJ R hR ▸ hj, hj0, A, ?_, hRA, hdom⟩
  rw [hA, hJ R hR]

end NormalizedBlowupBall

theorem unitBallCorrespondenceInTiltPair_of_onChart (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ)
    (hCh : UnitBallCorrespondenceOnChart V Λ κ hB)
    (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hNΛ : NormalizedBlowupProperties Λ)
    (hBk : ChartAxioms κ) (hVk : VarietyProperties κ) (hIk : IdealSheafProperties κ) (hPk : ValuativePointProperties κ) (hNk : NormalizedBlowupProperties κ) : UnitBallCorrespondenceInTiltPair V Λ κ hB := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj T O' Ob J Jb hCoh hM hPo P τP R hCorr hR h1 hsnc D hD hCD hsub hsubb Q τQ hCQ
  have hNCb : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizedBlowupValuativeCriterion κ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.normalizedBlowupValuativeCriterion_of_properties κ hBk hVk hNk hPk
  have hO : IsOpenSubspace O' T.F.X := hM.1.1
  have hOb : IsOpenSubspace Ob T.Fb.X := hM.1.2.1
  have hJi : IsCoherentIdeal O' J := hM.2.1
  have hJbi : IsCoherentIdeal Ob Jb := hM.2.2.2.1
  have hcosb : IsCosupportedIn Ob Jb (pullback T.Fb.X T.Fb.π) := hM.2.2.2.2.1
  obtain ⟨S, hSf, hSD, hS0, hJS⟩ := hJi D.R (T.chR D hD).1 hsub
  obtain ⟨Sb, hSbf, hSbD, hSb0, hJSb⟩ := hJbi D.Rb (T.chRb D hD).1 hsubb
  lift S to Finset K using hSf
  lift Sb to Finset Kb using hSbf
  have hMP : D.IsMatchedWithPolyCondition V t S Sb :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.MaxNormIdealNorm.isMatchedWithPolyCondition_of_generators V T hBΛ hVΛ hIΛ hPΛ hBk hVk hIk hPk hM hPo hD hsub hsubb
      (fun f hf => hSD hf) (fun f hf => hSbD hf) hS0 hSb0 hJS hJSb
  obtain ⟨j, τ, hj, hτ, -⟩ := id hCD
  obtain ⟨wb, hτw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_liesOver_of_seminorm_le_one V τP (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_algebraMap_le_one_of_isChartForm V D τP τ hτ)
  obtain ⟨Rb₀, hRb₀D, cb₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.exists_isCentredAt_of_isChartForm V hPk hτ hτw
  have hRb₀O : Rb₀ ∈ Ob := hsubb hRb₀D
  have hWOb : IsNormalVariety Ob := hVk.openVar Kb Ob T.Fb.X T.Fb.var hOb ⟨Rb₀, hRb₀O⟩
  obtain ⟨-, htp, -⟩ := id hτ
  have hvb0 : 0 < wb.v ((D.πRb : D.Rb) : Kb) := by
    rw [hτw.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltUniformizer_of_isChartForm V D τP τ hτ]
    exact_mod_cast (pos_iff_ne_zero.2 (fun h0 => htp.1 (V.eq_zero _ h0)))
  obtain ⟨Rb, hRbn, hcb⟩ := hNCb Kb Ob Jb wb hWOb hJbi ⟨Rb₀, hRb₀O, cb₀⟩
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.idealNorm_pos_of_tiltUniformizer_pos V T hIk hPk hWOb hOb hJbi hcosb hD hRb₀D hRb₀O cb₀ hvb0)
  have hTC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.isCenterOfTiltPointIn_restrict_chart V T hVk hNk hPk hOb hJbi hD hsubb hJSb hτ ⟨hRbn, wb, hτw, hcb⟩
  have hUC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.isCenterOfUntiltPointIn_restrict_chart V T hVΛ hNΛ hPΛ hO hJi hD hsub hJS hj hR
  have key := hCh hAC hF1 K Kb jj T.F T.Fb T.red D S Sb (T.chR D hD).1 (T.chR D hD).2.1 (T.chRb D hD).1
    (T.chRb D hD).2.1 T.red_onto (T.compat D hD) (T.chR D hD).2.2 (T.chRb D hD).2.2
    (fun R' hR' => T.snc R' ((T.chR D hD).2.1 hR')) (fun R' hR' => T.sncb R' ((T.chRb D hD).2.1 hR'))
    hMP P τP R Rb hCD hUC hTC h1 hsnc Q τQ hCQ
  have hsubN : normalizedBlowup (spec D.R) (fun R' => spanIn R' (S : Set K)) ⊆ normalizedBlowup O' J :=
    NormalizedBlowupBall.normalizedBlowup_subset_of_subset hsub (fun R' hR' => (hJS R' hR').symm)
  have hsubNb : normalizedBlowup (spec D.Rb) (fun R' => spanIn R' (Sb : Set Kb)) ⊆ normalizedBlowup Ob Jb :=
    NormalizedBlowupBall.normalizedBlowup_subset_of_subset hsubb (fun R' hR' => (hJSb R' hR').symm)
  obtain ⟨-, wP, hPw, -⟩ := id hR
  obtain ⟨hjR, -⟩ := id hj
  obtain ⟨hτR, -⟩ := id hτ
  have eU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (Vp := V) (pullback T.F.X T.F.π) (normalizedBlowup O' J) P Q ↔
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (Vp := V) (pullback T.F.X T.F.π) (normalizedBlowup (spec D.R) (fun R' => spanIn R' (S : Set K))) P Q := by
    constructor
    · rintro ⟨R', hR', hsg, hm⟩
      refine ⟨R', Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.mem_normalizedBlowup_spec_of_isCentredAt hVΛ hNΛ hPΛ T.F.var hO hJi (T.chR D hD).1 hsub hJS hR'
        (BoundaryTubeSeminorm.isCenteredAt_of_liesOver_of_isCenter V hPw hsg.1)
        (fun x hx => by rw [hPw.1]; exact hjR ⟨x, hx⟩)
        (fun f hf => by rw [hPw.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift V D P j hj ⟨f, hf⟩), hsg, hm⟩
    · rintro ⟨R', hR', hsg, hm⟩
      exact ⟨R', hsubN hR', hsg, hm⟩
  have eT : InTiltUnitBall (V := V) (pullback T.Fb.X T.Fb.π) (normalizedBlowup Ob Jb) τP τQ ↔
      InTiltUnitBall (V := V) (pullback T.Fb.X T.Fb.π) (normalizedBlowup (spec D.Rb) (fun R' => spanIn R' (Sb : Set Kb))) τP τQ := by
    constructor
    · rintro ⟨R', hR', ⟨w1, hw1, hc1⟩, h2, h3, h4⟩
      refine ⟨R', Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.mem_normalizedBlowup_spec_of_isCentredAt hVk hNk hPk T.Fb.var hOb hJbi (T.chRb D hD).1 hsubb hJSb hR' hc1
        (fun x hx => by rw [hw1.1]; exact hτR ⟨x, hx⟩) (fun f hf => ?_), ⟨w1, hw1, hc1⟩, h2, h3, h4⟩
      obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨f, hf⟩)
      rw [hw1.2]
      exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm V D τP τ hτ ⟨f, hf⟩ s' hs').le.trans (by exact_mod_cast V.le_one _)
    · rintro ⟨R', hR', h1', h2, h3, h4⟩
      exact ⟨R', hsubNb hR', h1', h2, h3, h4⟩
  rw [eU, eT]
  exact key

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
