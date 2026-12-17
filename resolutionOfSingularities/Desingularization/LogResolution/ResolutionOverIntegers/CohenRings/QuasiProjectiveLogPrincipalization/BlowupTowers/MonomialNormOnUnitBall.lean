import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialNormOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHull
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

namespace VanishingLogCoordinates
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {m : ℕ} {t : Fin m → Λ}

theorem untiltIdealNorm_nonneg (V : PointSpace Λ K) (J : IdealSheaf Λ K) (Q : UntiltPoint Vp Λ K t) : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q :=
  Real.sSup_nonneg (by rintro x ⟨-, -, -, f, -, rfl⟩; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_nonneg Q f)

theorem untiltIdealNorm_le_one (V : PointSpace Λ K) (J : IdealSheaf Λ K) (hJ : ∀ R ∈ V, J R ⊆ R) (Q : UntiltPoint Vp Λ K t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q ≤ 1 :=
  Real.sSup_le (by rintro x ⟨R, hR, hc, f, hf, rfl⟩; exact (hc.2 f (hJ R hR hf)).1) zero_le_one
end
end VanishingLogCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.VanishingLogCoordinates in
theorem monomialNormLeSupOnUnitBall_of_existsChartWithBallPoints (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hCh : ChartWithBallPoints.ExistsChartWithBallPoints Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : MonomialNormOnUnitBall.MonomialNormLeSupOnUnitBall Λ p κ red s t φ := by
  intro hB O _ _ _ Vp hAC hBoundedSeminormsPullback K _ _ _ j F W V J P R hW hVo hsnc hJ hP hRV hPR
  classical
  have hV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hM1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.monomialExpansionMinimalExponents Λ hB
  have hE := monomialNormLeSupOnBall_of_existsChartWithBallPoints Λ p κ red s t φ hCh
  obtain ⟨C, hC⟩ := (hsnc R hRV).1
  have hVv : IsNormalVariety V := hV.openVar K V W (hM.var hW).1 hVo ⟨R, hRV⟩
  have hQ : F.toEquivariantBoundaryVariety.IsAdmissibleIdeal V (pullback F.X J) := hM.pullbackIdealQuasiCoherent K j F.toEquivariantBoundaryVariety W V J hW hVo hJ
  obtain ⟨S, hSf, hSR, -, hS⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_finite_spanIn_eq_of_isCoherentIdeal hVv hQ.1 hRV
  have hπR : frameBoundaryIdeal F.toEquivariantBoundaryVariety R ⊆ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.pullback_boundaryIdeal_subset (F := F.toEquivariantBoundaryVariety) R
  have hx : ∀ i, C.boundaryEquation i ∈ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hC
  set Tset : Set K := ⋃ f ∈ {f ∈ S | f ≠ 0}, monomial C.boundaryEquation '' minimalElements (exponentUpperSet R C.boundaryEquation f) with hT
  have hfin : Tset.Finite := Set.Finite.biUnion (hSf.subset (Set.sep_subset _ _)) (fun f hf =>
    ((hM1 K (frameBoundaryIdeal F.toEquivariantBoundaryVariety) R C (by obtain ⟨A, hA, hRA, -⟩ := hV.pt hVv hRV; exact ⟨A, hA, hRA⟩) hC f
      (hSR hf.1) hf.2).2.2.1).image _)
  have hRpt : IsChartPoint R := by obtain ⟨A, hA, hRA, -⟩ := hV.pt hVv hRV; exact ⟨A, hA, hRA⟩
  have hJsub : ∀ R' ∈ V, pullback F.X J R' ⊆ R' := fun R' hR' => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal hVv hQ.1 hR'
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    intro x hx'
    obtain ⟨f, -, a, -, rfl⟩ := by simpa [hT] using hx'
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.monomial_mem_boundaryMonoid C hC hπR a
  · rw [Set.Finite.coe_toFinset, hS]
    refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.spanIn_subset_of_subset_spanIn R (fun f hf => ?_)
    by_cases hf0 : f = 0
    · rw [hf0]; exact (Submodule.span R Tset).zero_mem
    obtain ⟨hup, hfm, -, -⟩ := hM1 K (frameBoundaryIdeal F.toEquivariantBoundaryVariety) R C hRpt hC f (hSR hf) hf0
    refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.monomialIdeal_subset_spanIn (fun a ha => ?_) hfm
    obtain ⟨b, hb, hba⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.exists_minimalElements_le ha
    refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.spanIn_subset_of_subset_spanIn R (Set.singleton_subset_iff.2 ?_) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization.monomial_mem_spanIn_monomial_of_le hx hba)
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.subset_spanIn R Tset (Set.mem_biUnion (x := f) ⟨hf, hf0⟩ ⟨b, hb, rfl⟩)
  · intro mm hm
    rw [Set.Finite.mem_toFinset] at hm
    obtain ⟨f, ⟨hf, hf0⟩, a, ha, rfl⟩ := by simpa [hT] using hm
    refine le_trans (hE hB O Vp hAC hBoundedSeminormsPullback K j F W V P R C hW hVo hsnc hP hRV hPR hC f (hSR hf) hf0 a ha) ?_
    have hbdd : BddAbove {x | ∃ Q, InUnitBall (frameBoundaryIdeal F.toEquivariantBoundaryVariety) V P Q ∧ x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback F.X J) Q} :=
      ⟨1, by rintro x ⟨Q, -, rfl⟩; exact untiltIdealNorm_le_one V _ hJsub Q⟩
    refine Real.sSup_le ?_ (Real.sSup_nonneg (by rintro x ⟨Q, -, rfl⟩; exact untiltIdealNorm_nonneg V _ Q))
    rintro x ⟨Q, hQ, hQR, rfl⟩
    have hfJ : f ∈ pullback F.X J R := by rw [hS]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.subset_spanIn R S hf
    have h1 : Q.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback F.X J) Q :=
      le_csSup ⟨1, by rintro x ⟨R', hR', hc, g, hg, rfl⟩; exact (hc.2 g (hJsub R' hR' hg)).1⟩
        ⟨R, hRV, hQR, f, hfJ, rfl⟩
    exact h1.trans (le_csSup hbdd ⟨Q, hQ, rfl⟩)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
