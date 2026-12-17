import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.ZeroNormSphere
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.NormalVarietyBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.BaseDomination
open scoped Pointwise
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u

namespace StableOnCongr
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem untiltIdealNorm_congr {W : PointSpace k K'} {J J' : IdealSheaf k K'} (he : ∀ R ∈ W, J R = J' R) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J' P := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  refine congrArg sSup (Set.ext fun r => ⟨?_, ?_⟩)
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, he R hR ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (he R hR).symm ▸ hf, rfl⟩

theorem isStableOn_congr {F₀ : EquivariantBoundaryVariety k K 0} {N? : Option ℕ} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'}
    {W U : PointSpace k K'} {J J' : IdealSheaf k K'} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t N? X' W U J) (he : ∀ R ∈ W, J R = J' R) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t N? X' W U J' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun A hA hAW => ?_, fun A hA hAi hAW => ?_, fun R hR => ?_, fun P hP Q hQ => ?_⟩
  · obtain ⟨S, hS, hSA, hne, hJ⟩ := h1 A hA hAW
    exact ⟨S, hS, hSA, hne, fun R hR => (he R (hAW hR)).symm.trans (hJ R hR)⟩
  · obtain ⟨S, hSA, hdeg, hJ⟩ := h2 A hA hAi hAW
    exact ⟨S, hSA, hdeg, fun R hR => (he R (hAW hR)).symm.trans (hJ R hR)⟩
  · rw [← he R hR]
    exact h3 R hR
  · rw [← untiltIdealNorm_congr he, ← untiltIdealNorm_congr he]
    exact h4 P hP Q hQ

end StableOnCongr

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}

theorem existsBaseOnSncOpenOfModel_of_normalizationFinite (hNF : NormalizationFinite k) (hQP : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BlowupFrames.NormalizedBlowupPreservesQuasiProjective k) : ExistsBaseOnSncOpenOfModel k p κ red s t φ := by
  intro hB K _ _ _ F _ _ _ hF I B₀ hI hB₀ hBo hsnc N hN
  have hmod : F.toEquivariantBoundaryVariety.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hI, rfl⟩
  obtain ⟨F', hX, hπ, hp, -⟩ := frameOfOpenTrivialGrading_of_modelProperties (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) K 0 F.toEquivariantBoundaryVariety
    (normalizedBlowup F.X I) B₀ hmod hBo (nonempty_of_isNormalVariety hB₀)
  refine ⟨⟨F', N, hN, fun R hR => ?_⟩, hX, rfl, ⟨hp.trans F.pe, fun R hR i => ?_, ?_⟩, fun R _ => by rw [hπ]⟩
  · rw [hπ]
    exact hsnc R (hX ▸ hR)
  · change algebraMap k K (t i) ∈ F'.π R
    rw [hπ]
    obtain ⟨Rx, hRx, -, -, -, A, -, hRA, hd⟩ := hBo.1 (hX ▸ hR)
    have hloc : IsLocalSubalgebra R := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hRA).1
    rw [(idealSheafProperties_of_frobeniusLiftBase hB).pull_at F.var hRx hloc hd]
    exact subset_spanIn (F.algebraMap_mem_boundaryIdeal Rx hRx i)
  · obtain ⟨n, s', hs', ho⟩ := hQP K F.X I F.var hI.1 hF.1
    refine ⟨n, s', hs', ?_⟩
    show IsOpenSubspace F'.X _
    rw [hX]
    exact ⟨hBo.1.trans ho.1, hBo.2⟩

theorem pullbackStableOnBaseOfContainsPow_of_normalizationFinite (hNF : NormalizationFinite k) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PulledIdealContainingBoundaryPowerStable k) : PullbackStableOnBaseOfContainsPow k p κ red s t φ := by
  intro hB K _ _ _ F _ _ _ _ b I hBI a ha hpow
  have hmod : F.toEquivariantBoundaryVariety.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hBI.1, rfl⟩
  have hQa : F.IsAdmissibleIdeal b.B.F.X (pullback F.X a) := (modelProperties_of_frobeniusLiftBase hNF hB).pullbackIdealQuasiCoherent K 0 F.toEquivariantBoundaryVariety _ _ a hmod hBI.2.1 ha
  have hinj : Function.Injective (algebraMap K (b.T.Kf 0)) := (algebraMap K (b.T.Kf 0)).injective
  have : FaithfulSMul k (b.T.Kf 0) := (faithfulSMul_iff_algebraMap_injective k _).2 (by
    rw [IsScalarTower.algebraMap_eq k K (b.T.Kf 0)]
    exact hinj.comp (FaithfulSMul.algebraMap_injective k K))
  have hdom : ∀ R ∈ b.B.F.X, ∃ R0 ∈ F.X, Dominates R R0 := fun R hR => by
    obtain ⟨R0, h0, -, -, -, -, -, -, hd⟩ := hBI.2.1.1 hR
    exact ⟨R0, h0, hd⟩
  have hpow' : ∀ R ∈ b.B.F.X, (idealPow b.B.F.π (b.B.N - 1) R : Set K) ⊆ pullback F.X a R := by
    intro R hR
    have e : idealPow b.B.F.π (b.B.N - 1) R = idealPow (pullback F.X F.π) (b.B.N - 1) R := by
      simp only [idealPow, hBI.2.2 R hR]
    rw [e]
    exact idealPow_pullback_subset_pullback F.var b.B.F.var hdom _ hpow hR
  let F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t := ⟨b.B.F, b.ok.1, b.ok.2.1, fun R hR => (b.B.snc R hR).2⟩
  have key := (hL K (b.T.Kf 0) p b.O b.V κ red e m s t φ hB b.good.1 b.good.2.2.1 F₀ (some b.B.N) 0 (b.T.X' 0)
    ⟨b.B.N_pos, b.B.snc⟩ b.B.N (pullback F.X a) rfl hQa.1 hpow').1
  refine StableOnCongr.isStableOn_congr key ?_
  intro R' hR'
  rw [b.T.base_X] at hR'
  obtain ⟨R₁, hR₁, rfl⟩ := hR'
  exact pullToExtension_pullback_mapToExtensionField b.B.F.var hinj hR₁

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
