import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LevelFieldTranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousMapSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LevelFrameBoundaryIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.toLevelField_mem_piece_zero (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) : ∀ (i : ℕ) (k : S.K), XT.toLevelField i k ∈ (XT.FX i).G.pc 0
  | 0, k => mem_piece_zero_of_trivial_grading _ _
  | i + 1, k => by
    rw [toLevelField_succ]
    have h := (XT.isRadiusTorsorFrame i).2.2.2.2.2.1 0 _ (toLevelField_mem_piece_zero XT i k)
    rwa [snoc_zero_zero] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.torusCoordinates_mem_piece_single (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) : ∀ (i : ℕ) (a : Fin i), XT.torusCoordinates i a ∈ (XT.FX i).G.pc (Pi.single a 1)
  | 0, a => a.elim0
  | i + 1, a => by
    refine Fin.lastCases ?_ (fun b => ?_) a
    · rw [torusCoordinates_last]
      have h := (XT.isRadiusTorsorFrame i).2.2.2.2.2.2.1
      rwa [snoc_zero_one_eq_single_last] at h
    · rw [torusCoordinates_castSucc]
      have h := (XT.isRadiusTorsorFrame i).2.2.2.2.2.1 _ _ (torusCoordinates_mem_piece_single XT i b)
      rwa [snoc_single_zero_eq_single_castSucc] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.boundaryIdeal_level_succ_eq_span_pow [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact p.Prime] {κW : Type u} [Field κW] [CharP κW p] {redW : Λ →+* κW} {sW : Fin e → Λ} {φW : Λ →+* Λ} (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κW redW sW t φW) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) (i : ℕ) :
    ∀ R' ∈ (XT.FX (i + 1)).X, (XT.FX (i + 1)).π R' = spanIn R' {XT.T i ^ S.radiusExponent} := by
  intro R' hR'
  obtain ⟨htr, hadj, hX, hπ, -, -, -, hunit⟩ := XT.isRadiusTorsorFrame i
  set F := XT.FX i
  have hR'' := hR'
  rw [hX] at hR''
  obtain ⟨A, m₁, m₂, hTorsorChart, hRA⟩ := hR''
  have hvar := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW
  have hidl := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hW
  have hopen : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hvar.pt F.var hR⟩
  have hne : F.X.Nonempty := ⟨⊤, hvar.top F.var⟩
  have hr : 0 < S.radiusExponent := by unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.radiusExponent; omega
  have hhyp : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F F.X F.X F.π unitIdeal S.radiusExponent :=
    ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.baseIsModel Λ hW hFN _ _ F, hopen, hne, F.inv, hr, XT.hyp i⟩
  have hR0 : comapBase R' ∈ spec A :=
    radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hW) _ _ F F.X F.X F.π unitIdeal S.radiusExponent hhyp _ (XT.T i) htr
      hadj R' (hX ▸ hR') A m₁ m₂ hTorsorChart hRA
  have hR0X : comapBase R' ∈ F.X := hTorsorChart.2.2.1 hR0
  obtain ⟨hπ0, h10⟩ := hTorsorChart.2.2.2.2.2.2.2 _ hR0
  have hm₂ : IsUnitIn (comapBase R') m₂ := by
    refine RadiusTorsor.isUnitIn_of_one_mem_spanIn (RadiusTorsor.le_of_mem_spec hR0 hTorsorChart.2.2.2.2.1) ?_
    rw [← h10]; exact (comapBase R').one_mem
  have hu := hunit A m₁ m₂ hTorsorChart R' hRA
  have hm₁ : m₁ ≠ 0 := by
    intro h; apply hu.2.1; rw [h, div_zero, map_zero, zero_mul]
  have hm₂' : IsUnitIn R' (algebraMap (XT.KT i) (XT.KT (i + 1)) m₂) := RadiusTorsor.isUnitIn_comapBase_iff.1 hm₂
  rw [hπ R' hR']
  have hpu : pullToExtension F.X (pullback F.X F.π) R' = spanIn R' {algebraMap (XT.KT i) (XT.KT (i + 1)) m₁} := by
    unfold pullToExtension
    apply Set.Subset.antisymm
    · apply RadiusTorsor.spanIn_subset_spanIn
      rintro _ ⟨f, ⟨R, hR, hdom, hf⟩, rfl⟩
      rw [hidl.pull_self F.var F.idl hR] at hf
      have h1 : f ∈ F.π (comapBase R') := by
        rw [hidl.gen F.var F.idl hR hR0X hdom.1]; exact Submodule.subset_span hf
      rw [hπ0] at h1
      obtain ⟨c, hc, rfl⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn h1
      rw [map_mul]
      unfold spanIn; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨_, hc⟩, rfl⟩
    · apply RadiusTorsor.spanIn_subset_spanIn
      rintro _ rfl
      apply Submodule.subset_span
      refine ⟨m₁, ⟨comapBase R', hR0X, RadiusTorsor.dominates_refl _, ?_⟩, rfl⟩
      rw [hidl.pull_self F.var F.idl hR0X, hπ0]; exact RadiusTorsor.mem_spanIn_self _ _
  rw [hpu]
  set u := algebraMap (XT.KT i) (XT.KT (i + 1)) (m₂ / m₁) * XT.T i ^ S.radiusExponent with hudef
  have hw : IsUnitIn R' (u * (algebraMap (XT.KT i) (XT.KT (i + 1)) m₂)⁻¹) := isUnitIn_mul hu (isUnitIn_inv hm₂')
  have hm₁' : algebraMap (XT.KT i) (XT.KT (i + 1)) m₁ ≠ 0 := by simpa using hm₁
  have hT : XT.T i ^ S.radiusExponent = algebraMap (XT.KT i) (XT.KT (i + 1)) m₁ * (u * (algebraMap (XT.KT i) (XT.KT (i + 1)) m₂)⁻¹) := by
    rw [hudef, map_div₀]; field_simp [hm₂'.2.1]
  rw [hT, spanIn_singleton_mul_of_isUnitIn hw]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent
