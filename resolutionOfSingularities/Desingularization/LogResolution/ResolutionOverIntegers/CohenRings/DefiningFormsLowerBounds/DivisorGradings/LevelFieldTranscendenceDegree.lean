import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapSubalgebraSncAt
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LevelFieldTranscendence
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapSubalgebraCharts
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
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Polynomial
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.algebraBaseLevel (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) (i : ℕ) : Algebra (XT.KT 0) (XT.KT i) :=
  ((XT.toLevelField i).toRingHom.comp XT.base.symm.toRingEquiv.toRingHom).toAlgebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.algebraMap_algebraBaseLevel_apply (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) (i : ℕ) (z : XT.KT 0) :
    @algebraMap (XT.KT 0) (XT.KT i) _ _ (algebraBaseLevel XT i) z = XT.toLevelField i (XT.base.symm z) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.toLevelField_succ (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) (i : ℕ) (k : S.K) : XT.toLevelField (i + 1) k = algebraMap (XT.KT i) (XT.KT (i + 1)) (XT.toLevelField i k) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.torusCoordinates_castSucc (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) (i : ℕ) (a : Fin i) :
    XT.torusCoordinates (i + 1) a.castSucc = algebraMap (XT.KT i) (XT.KT (i + 1)) (XT.torusCoordinates i a) := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower.torusCoordinates]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.torusCoordinates_last (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) (i : ℕ) : XT.torusCoordinates (i + 1) (Fin.last i) = XT.T i := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower.torusCoordinates]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.trdeg_levelField_eq (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) : ∀ i : ℕ, @Algebra.trdeg (XT.KT 0) (XT.KT i) _ _ (algebraBaseLevel XT i) = i
  | 0 => by
    letI := algebraBaseLevel XT 0
    haveI : Algebra.IsAlgebraic (XT.KT 0) (XT.KT 0) := ⟨fun z => by
      have : z = algebraMap (XT.KT 0) (XT.KT 0) z := by
        rw [algebraMap_algebraBaseLevel_apply]; show z = XT.base (XT.base.symm z); simp
      rw [this]; exact isAlgebraic_algebraMap z⟩
    rw [trdeg_eq_zero]; simp
  | i + 1 => by
    letI := algebraBaseLevel XT i
    letI := algebraBaseLevel XT (i + 1)
    haveI : IsScalarTower (XT.KT 0) (XT.KT i) (XT.KT (i + 1)) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : FaithfulSMul (XT.KT i) (XT.KT (i + 1)) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (XT.KT i) (XT.KT (i + 1))).injective
    haveI : FaithfulSMul (XT.KT 0) (XT.KT i) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (XT.KT 0) (XT.KT i)).injective
    have h1 := trdeg_add_eq (XT.KT 0) (XT.KT i) (A := XT.KT (i + 1))
    rw [trdeg_eq_one_of_adjoin_transcendental_eq_top (XT.isRadiusTorsorFrame i).1 (XT.isRadiusTorsorFrame i).2.1, trdeg_levelField_eq XT i] at h1
    rw [← h1]; push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.subfieldClosure_toLevelField_torusCoordinates_eq_top (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) :
    ∀ i : ℕ, Subfield.closure (Set.range (XT.toLevelField i) ∪ Set.range (XT.torusCoordinates i)) = ⊤
  | 0 => eq_top_iff.2 fun z _ => Subfield.subset_closure (Or.inl ⟨XT.base.symm z, by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower.toLevelField]⟩)
  | i + 1 => by
    set F := Subfield.closure (Set.range (XT.toLevelField (i + 1)) ∪ Set.range (XT.torusCoordinates (i + 1))) with hF
    have hup : ∀ z : XT.KT i, algebraMap (XT.KT i) (XT.KT (i + 1)) z ∈ F := by
      have h : Subfield.closure (Set.range (XT.toLevelField i) ∪ Set.range (XT.torusCoordinates i)) ≤
          F.comap (algebraMap (XT.KT i) (XT.KT (i + 1))) := by
        rw [Subfield.closure_le]
        rintro _ (⟨k, rfl⟩ | ⟨a, rfl⟩)
        · exact Subfield.subset_closure (Or.inl ⟨k, toLevelField_succ XT i k⟩)
        · exact Subfield.subset_closure (Or.inr ⟨a.castSucc, torusCoordinates_castSucc XT i a⟩)
      intro z; exact h (subfieldClosure_toLevelField_torusCoordinates_eq_top XT i ▸ trivial)
    have hT : XT.T i ∈ F := Subfield.subset_closure (Or.inr ⟨Fin.last i, torusCoordinates_last XT i⟩)
    have hle : IntermediateField.adjoin (XT.KT i) {XT.T i} ≤ F.toIntermediateField hup :=
      IntermediateField.adjoin_simple_le_iff.2 hT
    rw [(XT.isRadiusTorsorFrame i).2.1] at hle
    exact eq_top_iff.2 fun z _ => hle trivial

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.algebraicIndependent_torusCoordinates (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) (i : ℕ) : @AlgebraicIndependent (Fin i) (XT.KT 0) (XT.KT i) (XT.torusCoordinates i) _ _ (algebraBaseLevel XT i) := by
  letI := algebraBaseLevel XT i
  haveI : FaithfulSMul (XT.KT 0) (XT.KT i) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (XT.KT 0) (XT.KT i)).injective
  have hB : ∀ z : XT.KT i, ∃ r ∈ Algebra.adjoin (XT.KT 0) (Set.range (XT.torusCoordinates i)),
      ∃ s ∈ Algebra.adjoin (XT.KT 0) (Set.range (XT.torusCoordinates i)), z = r / s := by
    intro z
    have hz : z ∈ Subfield.closure (Set.range (XT.toLevelField i) ∪ Set.range (XT.torusCoordinates i)) := subfieldClosure_toLevelField_torusCoordinates_eq_top XT i ▸ trivial
    rw [Subfield.mem_closure_iff] at hz
    obtain ⟨y, hy, w, hw, rfl⟩ := hz
    have hsub : Subring.closure (Set.range (XT.toLevelField i) ∪ Set.range (XT.torusCoordinates i)) ≤
        (Algebra.adjoin (XT.KT 0) (Set.range (XT.torusCoordinates i))).toSubring := by
      rw [Subring.closure_le]
      rintro _ (⟨k, rfl⟩ | ⟨a, rfl⟩)
      · have : XT.toLevelField i k = algebraMap (XT.KT 0) (XT.KT i) (XT.base k) := by rw [algebraMap_algebraBaseLevel_apply]; simp
        rw [this]; exact Subalgebra.algebraMap_mem _ _
      · exact Algebra.subset_adjoin ⟨a, rfl⟩
    exact ⟨y, hsub hy, w, hsub hw, rfl⟩
  haveI := isAlgebraic_of_forall_eq_div _ hB
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite (XT.KT 0) (XT.torusCoordinates i)
    (by rw [trdeg_levelField_eq]; simp)).1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent
