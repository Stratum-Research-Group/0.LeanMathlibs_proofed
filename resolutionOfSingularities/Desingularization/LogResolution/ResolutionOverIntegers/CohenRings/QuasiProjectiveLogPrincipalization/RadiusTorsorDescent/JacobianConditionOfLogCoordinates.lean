import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianInvertibleMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BallRestrictionToOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogRegularBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SncCenterOpenUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftAtBoundaryPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryIdealNormPositivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization (IsJacobianElement ChartPairWithLogLiftExists JacobianIdealWithNormExists LogCoordinatesMonomialUnderDomination LogCoordinatesMonomialAtAllTowerLevels JacobianIdealWithNormExistsAtAllTowerLevels)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

namespace JacobianElements
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

theorem one_not_mem_pullback_of_isCenter (hM : ModelProperties Λ) {W0 : PointSpace Λ K} (hW0m : F.IsBlowupModel W0) (P : UntiltPoint Vp Λ K t)
    (hlt : untiltIdealNorm F.X F.π P < 1) {R : Subalgebra Λ K} (hR : R ∈ W0) (hc : IsCenter P R) :
    (1 : K) ∉ pullback F.X F.π R := by
  intro h1
  have hvar := hM.var hW0m
  have hmemR : ∀ R ∈ F.X, ∀ f ∈ F.π R, f ∈ R := fun R hR f hf => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.idealSheaf_subset F.inv F.idl hR hf
  obtain ⟨hX, hπ⟩ := (hvar.2.2.2.2.2 R).1 ⟨hR, h1⟩
  have hbdd : BddAbove {t | ∃ R ∈ F.X, IsCenter P R ∧ ∃ f ∈ F.π R, t = P.seminorm f} :=
    ⟨1, by rintro t ⟨R, hR, hcR, f, hf, rfl⟩; exact (hcR.2 f (hmemR R hR f hf)).1⟩
  have := le_csSup hbdd ⟨R, hX, hc, 1, hπ, rfl⟩
  have hv1 : P.seminorm 1 = 1 := (UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P).one
  change P.seminorm 1 ≤ untiltIdealNorm F.X F.π P at this
  linarith

end
end JacobianElements

namespace JacobianElements
section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem chartPairWithLogLiftExists_of_logCoordinatesMonomial (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hX : ChartPointExtendsAlongChartMap.{u})
    (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ) (hFp : F.p = p) (hsc : BoundaryContainsParameters F t)
    (hpinv : ∀ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPrincipalAt F.π R)
    (hMono : LogCoordinatesMonomialUnderDomination (p := p) F) : ChartPairWithLogLiftExists Vp κ red s t φ F := by
  intro hB hAC V W hV hW hWV P hP
  have hFN : FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  have hM : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hδ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.dimAddPDegreeEqOfDominatesAllFrames_of_finiteNormalization Λ p κ red s t φ hFN hB K j F hsc
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  subst hFp
  obtain ⟨⟨hPX, hP1, ⟨R', hR'W, hc⟩, hlt⟩, -⟩ := id hP
  obtain ⟨⟨W0, hW0m, hWW0⟩, -, hsncW, -⟩ := id hW
  obtain ⟨⟨V0, hV0m, hVV0⟩, -, hsncV, -⟩ := id hV
  have h1' := one_not_mem_pullback_of_isCenter F hM hW0m P hlt (hWW0.1 hR'W) hc
  obtain ⟨R, hRV, hdom⟩ := hWV R' hR'W
  have hcR : IsCenter P R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.isCenter_of_dominates hc hdom
  have h1R := one_not_mem_pullback_of_isCenter F hM hV0m P hlt (hVV0.1 hRV) hcR
  let FF : InvertibleBoundaryVariety Λ K j F.p t := { toEquivariantBoundaryVariety := F, pe := rfl, algebraMap_mem_boundaryIdeal := hsc, pinv := hpinv }
  obtain ⟨c, hRc, hδc⟩ := hZ F.p κ red e m s t φ hB K j FF V0 V R hV0m hVV0 hRV (hsncV R hRV) h1R
  obtain ⟨c0, hR'c0, -⟩ := hZ F.p κ red e m s t φ hB K j FF W0 W R' hW0m hWW0 hR'W (hsncW R' hR'W) h1'
  have hAR' : c.A ≤ R' := fun a ha => hdom.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hRc ha)
  obtain ⟨c', L, hAA, hR'c', hσ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.existsLogLiftAtBoundaryPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian Λ K j F V W c c0 R R'
    hRc hR'c0 hdom.1 (fun x hx _ hu => by_contra fun hn => (hdom.2 ⟨hx, hn⟩).2 hu) hAR' h1'
    (hMono V W hV hW hWV c c0 R R' hRc hR'c0 hR'W hdom h1')
  have hp0 : (F.p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap Λ K)]
    exact fun h0 => hB.p_ne_zero ((FaithfulSMul.algebraMap_injective Λ K) (h0.trans (map_zero _).symm))
  have hn : c.n = c'.n := hδ V W hV hW hWV R hRV R' hR'W hdom h1' c.n c'.n (hδc R hRc h1R)
    (hRk F.p κ red e m s t φ hB K hp0 (pullback F.X F.π) W c' R' hR'c' h1')
  set mm : K := ((∏ i, c'.xA i ^ c'.C.α i : c'.A) : K) with hmm
  have hpi : pullback F.X F.π R' = spanIn R' {mm} := c'.pi R' hR'c'
  have hmR : mm ∈ R' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR'c' (Subtype.property _)
  have hmπ : mm ∈ pullback F.X F.π R' := by rw [hpi]; exact Submodule.subset_span rfl
  have hlt1 : P.seminorm mm < 1 := (hc.2 mm hmR).2.2 fun hu => h1' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.one_mem_spanIn_of_isUnitIn hmπ hu)
  let w := UntiltPointSubalgebra.toLocalSeminorm hCy P
  have hvar := hM.var hW0m
  have hIW : IsCoherentIdeal W0 (pullback F.X F.π) := hvar.2.2.2.1.1
  have hIV : IsCoherentIdeal W (pullback F.X F.π) := fun A hA hAV => hIW A hA (hAV.trans hWW0.1)
  have hCo : IsCosupportedIn W (pullback F.X F.π) (pullback F.X F.π) := by
    intro R₂ hR₂ f hf
    exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.mem_of_mem_coherentIdeal_of_chartCover hWW0.2 hIV hR₂ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hwV : w ∈ F.tube W := ⟨hPX, hP1, R', hR'W, hc⟩
  have hwX : w ∈ F.tube F.X := by rw [← hvar.2.2.2.2.1]; exact ⟨hPX, hP1, R', hWW0.1 hR'W, hc⟩
  have hpos0 := hM.pos hW0m hWW0 hIV hCo hwV
  have hpos : 0 < P.seminorm mm := by
    rcases (w.nonneg mm).lt_or_eq with h | h
    · exact h
    exfalso
    obtain ⟨R₃, -, huniq⟩ := hM.centre hW0m hwX
    have hle : idealNorm W (pullback F.X F.π) w ≤ 0 := by
      refine csSup_le ⟨w.v 0, R', hR'W, hc, 0, zero_mem _, rfl⟩ ?_
      rintro r ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
      have e : R₁ = R' := (huniq R₁ ⟨hWW0.1 hR₁, hc₁⟩).trans (huniq R' ⟨hWW0.1 hR'W, hc⟩).symm
      subst e
      rw [hpi] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
      rw [show r • mm = (r : K) * mm from rfl, w.mul _ (hc.1 r.2) _ (hc.1 hmR), ← h, mul_zero]
    linarith
  obtain ⟨jj, τ, hl⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.exists_isChartLift_of_isCenter_of_monomial_lt_one hX hAC hCy c' P R' hc hR'c' hpos hlt1
  exact ⟨c, c', hn, L, jj, τ, hAA, fun a ha ha' s hs => hσ ⟨a, ha⟩ s hs, hl⟩

end
end JacobianElements

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem jacobianIsInvertibleMonomialIdeal_of_logCoordinatesMonomial (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hB : FrobeniusLiftBase Λ p κ red s t φ)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hX : ChartPointExtendsAlongChartMap.{u}) (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ) (hFp : F.p = p)
    (hsc : BoundaryContainsParameters F t) (hpinv : ∀ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPrincipalAt F.π R) (hMono : LogCoordinatesMonomialUnderDomination (p := p) F)
    (g2 : JacobianIdealWithNormExists Vp κ red s t φ F) : StablePrincipalization.JacobianIsInvertibleMonomialIdeal Vp t F :=
  jacobianIsInvertibleMonomialIdeal_of_chartPair Vp F hB (JacobianElements.chartPairWithLogLiftExists_of_logCoordinatesMonomial Vp F hZ hX hRk hFp hsc hpinv hMono) g2
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def JacobianConditionOfPrincipalBoundary : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B →
    (∀ R ∈ B.F.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPrincipalAt B.F.π R) → ∀ i, StablePrincipalization.JacobianIsInvertibleMonomialIdeal V t (T.X' i).F

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
