import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.SuccessorFrameGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SeminormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricExtensionFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Set
open Classical
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses.isCenter_of_dominates {P : UntiltPoint V k K' tb} {D R : Subalgebra k K'} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P D) (hd : Dominates D R) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_, ?_⟩⟩
  · intro hlt hU
    exact ((hc.2 f (hd.1 hf)).2.1 hlt) ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro hnU
    exact (hc.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hnU⟩).2
end

section
variable (k : Type u) [CommRing k] [HasBoundaryVarietyAxioms k]
variable {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {F₀ : EquivariantBoundaryVariety k K 0} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower F₀) (i : ℕ)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses.mem_frame_succ_dominates : ∀ R' ∈ (T.X' (i+1)).F.X, IsLocalSubalgebra R' ∧ ∃ R ∈ (T.X' i).F.X, Dominates (comapBase (K := T.Kf i) R') R := by
  intro R' hR'
  have := faithfulSMul_field T i
  obtain ⟨htr, hadj, -⟩ := T.isCubeOf i
  rw [T.isCube i] at hR'
  obtain ⟨h1, R, hR, hd, -⟩ := HasBoundaryVarietyAxioms.cubeOver (k := k) (T.Kf i) i (T.X' i).F 1 one_pos (T.Kf (i+1)) (T.μ i) htr hadj R' hR'
  exact ⟨h1, R, hR, hd⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses.untiltIdealNorm_pullToExtension_eq_restrict (hCy : UntiltFieldIsValued V) {J : IdealSheaf k (T.Kf i)} (hJ : IsCoherentIdeal (T.X' i).F.X J) (P : UntiltPoint V k (T.Kf (i+1)) tb)
    (hc : ∃ R' ∈ (T.X' (i+1)).F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X J) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (T.X' i).F.X J (OrderReductionOnBalls.MonomialNormOnUnitBall.restrict (K := T.Kf i) P) := by
  have := faithfulSMul_field T i
  have := faithfulSMul_field T (i+1)
  obtain ⟨w', hw'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k tb (T.Kf (i+1)) p O V hCy P
  have hw : (OrderReductionOnBalls.MonomialNormOnUnitBall.restrict (K := T.Kf i) P).LiesOver (FrameOverBase.restrict (K := T.Kf i) w') := by
    refine ⟨?_, fun f => ?_⟩
    · show comapBase w'.R = comapBase P.R
      rw [hw'.1]
    · rw [OrderReductionOnBalls.MonomialNormOnUnitBall.restrict_seminorm]; exact hw'.2 _
  rw [MoveCenter.untiltIdealNorm_eq_idealNorm hw', MoveCenter.untiltIdealNorm_eq_idealNorm hw]
  obtain ⟨R', hR', hcR'⟩ := hc
  exact FrameOverBase.idealNormPullToExtension k (T.Kf i) (T.Kf (i+1)) _ _ J w' _ (T.X' i).F.var hJ (mem_frame_succ_dominates k T i)
    ⟨R', hR', (MoveCenter.isCenter_iff_isCenteredAt hw' R').1 hcR'⟩ (FrameOverBase.restrictsTo_restrict w')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses.untiltIdealNorm_boundaryIdeal_succ_eq_pullToExtension (P : UntiltPoint V k (T.Kf (i+1)) tb) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (T.X' (i+1)).F.X (T.X' (i+1)).F.π P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X (T.X' i).F.π) P := by
  obtain ⟨-, -, -, hπ, -⟩ := T.isCubeOf i
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  congr 1
  ext x
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rw [← hπ R hR]; exact hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rw [hπ R hR]; exact hf, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses.untiltIdealNorm_boundaryIdeal_succ_eq_restrict (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k (T.Kf (i+1)) tb) (hc : ∃ R' ∈ (T.X' (i+1)).F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (T.X' (i+1)).F.X (T.X' (i+1)).F.π P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (T.X' i).F.X (T.X' i).F.π (OrderReductionOnBalls.MonomialNormOnUnitBall.restrict (K := T.Kf i) P) := by
  rw [untiltIdealNorm_boundaryIdeal_succ_eq_pullToExtension k T i, untiltIdealNorm_pullToExtension_eq_restrict k T i hCy (T.X' i).F.idl P hc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses.restrict_mem_tube (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k (T.Kf (i+1)) tb) (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := tb) (T.X' (i+1)).F (T.X' (i+1)).F.X) :
    OrderReductionOnBalls.MonomialNormOnUnitBall.restrict (K := T.Kf i) P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := tb) (T.X' i).F (T.X' i).F.X := by
  have := faithfulSMul_field T i
  obtain ⟨htr, hadj, -, hπ, -⟩ := T.isCubeOf i
  obtain ⟨hPR, h1, ⟨R', hR', hc⟩, hlt⟩ := hP
  have h1' : (1 : T.Kf (i+1)) ∈ pullToExtension (T.X' i).F.X (T.X' i).F.π P.R := by rw [← hπ _ hPR]; exact h1
  have hPR' := hPR
  rw [T.isCube i] at hPR'
  obtain ⟨hd, hone, -⟩ := ToricExtensionTube.comapBase_mem_of_one_mem_pullToExtension (HasBoundaryVarietyAxioms.base (k := k)) (HasBoundaryVarietyAxioms.var (k := k)) (HasBoundaryVarietyAxioms.cubeVar (k := k)) (T.X' i).F one_pos htr hadj hPR' h1'
  refine ⟨hd, hone, ?_, ?_⟩
  · obtain ⟨-, R, hR, hdom⟩ := mem_frame_succ_dominates k T i R' hR'
    exact ⟨R, hR, isCenter_of_dominates (OrderReductionOnBalls.MonomialNormOnUnitBall.isCenter_restrict_comapBase hc) hdom⟩
  · rw [← untiltIdealNorm_boundaryIdeal_succ_eq_restrict k T i hCy P ⟨R', hR', hc⟩]; exact hlt
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses
