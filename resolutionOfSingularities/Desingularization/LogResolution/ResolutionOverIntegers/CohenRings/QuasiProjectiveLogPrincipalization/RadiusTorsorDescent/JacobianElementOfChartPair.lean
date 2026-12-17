import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianMonomialNeighborhood
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LogCoordinatesUnderDomination
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SupNormSpanEquality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorUnit
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

namespace JacobianIdeal

theorem ciSup_mem_singleton_of_nonneg {K : Type u} [Nonempty K] (w : K → ℝ) (hw : ∀ x, 0 ≤ w x) (a : K) : (⨆ f ∈ ({a} : Finset K), w f) = w a := by
  have hb : BddAbove (Set.range fun f => ⨆ (_ : f ∈ ({a} : Finset K)), w f) :=
    ⟨w a, by
      rintro _ ⟨f, rfl⟩
      exact Real.iSup_le (fun hf => by rw [Finset.mem_singleton.1 hf]) (hw a)⟩
  apply le_antisymm
  · exact ciSup_le fun f => Real.iSup_le (fun hf => by rw [Finset.mem_singleton.1 hf]) (hw a)
  · have e : (⨆ (_ : a ∈ ({a} : Finset K)), w a) = w a := ciSup_pos (Finset.mem_singleton_self a)
    calc w a = _ := e.symm
      _ ≤ _ := le_ciSup hb a

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem exists_chart_pair_isJacobianElement (hB : FrobeniusLiftBase Λ p κ red s t φ) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ)
    (hFp : F.p = p) (hsc : BoundaryContainsParameters F t) (hpinv : ∀ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPrincipalAt F.π R)
    (hMono : LogCoordinatesMonomialUnderDomination (p := p) F) {V W : PointSpace Λ K} (hV : IsSncInvariantOpen F V) (hW : IsSncInvariantOpen F W) (hWV : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V)
    {R' : Subalgebra Λ K} (hR'W : R' ∈ W) (h1' : (1 : K) ∉ frameBoundaryIdeal F R') :
    ∃ (c : ZariskiChart p (frameBoundaryIdeal F) V) (c' : ZariskiChart p (frameBoundaryIdeal F) W) (h : c.n = c'.n) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C) (D : c'.S),
      R' ∈ spec c'.A ∧ c.A ≤ c'.A ∧
      (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
          Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) ∧ IsJacobianElement Vp c c' h L D := by
  have hFN : FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  have hδ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.dimAddPDegreeEqOfDominatesAllFrames_of_finiteNormalization Λ p κ red s t φ hFN hB K j F hsc
  subst hFp
  obtain ⟨⟨W0, hW0m, hWW0⟩, -, hsncW, -⟩ := id hW
  obtain ⟨⟨V0, hV0m, hVV0⟩, -, hsncV, -⟩ := id hV
  obtain ⟨R, hRV, hdom⟩ := hWV R' hR'W
  have h1R : (1 : K) ∉ pullback F.X F.π R := fun h => h1' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.pullback_subset_pullback_of_dominates hdom h)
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
  obtain ⟨D, hD⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianElements.exists_isJacobianElement Vp c c' hn L
  exact ⟨c, c', hn, L, D, hR'c', hAA, fun a ha ha' s hs => hσ ⟨a, ha⟩ s hs, hD⟩

theorem spanIn_singleton_eq_of_seminorm_eq (hM : ModelProperties Λ) (hPt : ValuativePointProperties Λ) (hVT : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ) (hBig : TubeCoveredByUntiltPoints Vp t F)
    {W : PointSpace Λ K} (hW : IsSncInvariantOpen F W) {R : Subalgebra Λ K} (hRW : R ∈ W) (h1 : (1 : K) ∉ frameBoundaryIdeal F R)
    {a₁ a₂ : K} (h₁ : a₁ ∈ R) (h₂ : a₂ ∈ R) (h₂0 : a₂ ≠ 0)
    (hn : ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, IsCenter P R → P.seminorm a₁ = P.seminorm a₂) :
    spanIn R {a₁} = spanIn R {a₂} := by
  obtain ⟨⟨W0, hW0m, hWW0⟩, -, -, -⟩ := id hW
  have hvar := hM.var hW0m
  have key := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.spanEqOfSupNormEq_of_valuativeCriterion Λ hVT K W0 R hvar.1 (hWW0.1 hRW) {a₁} a₂
    (fun f hf => by rw [Finset.mem_singleton.1 hf]; exact h₁) h₂ h₂0 ?_
  · have e := key.1
    rwa [Finset.coe_singleton] at e
  intro w hw hc
  rw [ciSup_mem_singleton_of_nonneg w.v w.nonneg]
  obtain ⟨P, hPo, hP, hcP⟩ := JacobianNorm.exists_untiltPoint_mem_boundaryPoints_liesOver Vp hPt hM F hBig hW hRW h1 w hw hc
  rw [hPo.2, hPo.2]
  exact hn P hP hcP
end
end JacobianIdeal
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
