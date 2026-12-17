import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.LiftedBlowupPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltStandingHypotheses
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

namespace PullbackDomination

theorem isNoetherianRing_of_mem_of_isNormalVariety {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [IsNoetherianRing Λ] {X : PointSpace Λ K}
    (hX : IsNormalVariety X) {R : Subalgebra Λ K} (hR : R ∈ X) : IsNoetherianRing R := by
  obtain ⟨s, -, -, hs, hXs⟩ := hX.1
  rw [hXs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, ⟨q, hq, rfl⟩⟩ := hR
  have hfg : A.FG := (hs A hA).1
  haveI : Algebra.FiniteType Λ A := (Subalgebra.fg_iff_finiteType A).1 hfg
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing Λ A
  letI : Algebra A (localizationAt A q) := (Subalgebra.inclusion (le_localizationAt A q)).toRingHom.toAlgebra
  haveI := isLocalization_atPrime_localizationAt hq
  exact IsLocalization.isNoetherianRing q.primeCompl (localizationAt A q) inferInstance

theorem isNoetherianLocalOnHomogeneousBlowups_of_isNormalVariety {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [IsNoetherianRing Λ]
    (hN : NormalizedBlowupProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {W : PointSpace Λ K} (hW : IsNormalVariety W) : IsNoetherianLocalOnHomogeneousBlowups F W := by
  intro I hI _ R hR
  exact ⟨isNoetherianRing_of_mem_of_isNormalVariety (hN.var hW hI).1 hR, isLocalRing_of_mem_normalizedBlowup hR⟩

end PullbackDomination

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem isNoetherianLocalOnHomogeneousBlowups_of_tiltFrame [FaithfulSMul Λ KV] {eqv : PointSpace Λ KV → Prop} {omD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}
    (hstd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD) (yy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltFrame Vp Λ kb red F V Tv r₀ om)
    (hN : NormalizedBlowupProperties Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.IsNoetherianLocalOnHomogeneousBlowups F V := by
  obtain ⟨e, s, φ, hB⟩ := hstd.1
  haveI : IsNoetherianRing Λ := hB.noeth
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.PullbackDomination.isNoetherianLocalOnHomogeneousBlowups_of_isNormalVariety hN F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.isNormalVariety_of_tiltFrame yy)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
