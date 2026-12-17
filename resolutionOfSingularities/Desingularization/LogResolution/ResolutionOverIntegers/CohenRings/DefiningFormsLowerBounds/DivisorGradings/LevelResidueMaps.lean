import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftsOffBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointPushforward
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace LiftedSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.levelField_ringHom_ext {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t} (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) : ∀ (i : ℕ) {M : Type u} [Field M] (f g : XT.KT i →+* M),
    (∀ x, f (XT.toLevelField i x) = g (XT.toLevelField i x)) → (∀ a, f (XT.torusCoordinates i a) = g (XT.torusCoordinates i a)) → f = g
  | 0, M, _, f, g, h1, _ => by
    ext y
    obtain ⟨x, rfl⟩ := XT.base.surjective y
    exact h1 x
  | i + 1, M, _, f, g, h1, h2 => by
    have hb : f.comp (algebraMap (XT.KT i) (XT.KT (i + 1))) = g.comp (algebraMap _ _) := by
      apply levelField_ringHom_ext XT i
      · intro x; exact h1 x
      · intro a
        have := h2 ⟨a.val, by omega⟩
        simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower.torusCoordinates, a.2, dif_pos, Fin.eta] at this
        exact this
    have hT : f (XT.T i) = g (XT.T i) := by
      have := h2 (Fin.last i); simpa [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower.torusCoordinates] using this
    let E : IntermediateField (XT.KT i) (XT.KT (i + 1)) :=
      Subfield.toIntermediateField (RingHom.eqLocusField f g) (fun x => RingHom.congr_fun hb x)
    have hE : IntermediateField.adjoin (XT.KT i) {XT.T i} ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hT)
    have htop := (XT.isRadiusTorsorFrame i).2.1
    ext y
    have : y ∈ E := hE (by rw [htop]; trivial)
    exact this

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.algebraMap_mem {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (x : D.xm.η) : algebraMap D.H.K D.Hp.K x ∈ P.ξ := by
  have : (x : D.H.K) ∈ comapBase (K := D.H.K) P.ξ := by rw [P.ξover]; exact x.2
  exact this

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.isLocalSubalgebra_of_mem (D : DivisorConstructionData Λ p e t) {R : Subalgebra Λ D.Hp.K} (h : R ∈ D.Hp.F.X) : IsLocalSubalgebra R := by
  obtain ⟨-, -, hX, -⟩ := D.isRadiusTorsorFrame
  rw [hX] at h
  obtain ⟨A, m₁, m₂, -, hs⟩ := h
  exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hs).1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.pointResidue_apply {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (a : P.ξ) :
    P.fiberResidueMap a = P.ρX ⟨P.ρ ⟨(a : D.Hp.K), P.ξη a.2⟩, (SeminormPushforward.mem_imageInResidueField P.η P.ρ).mpr ⟨_, a.2, rfl⟩⟩ := rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.pointResidue_eq_zero_iff {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (y : P.ξ) : P.fiberResidueMap y = 0 ↔ ¬ IsUnitIn P.ξ (y : D.Hp.K) := by
  have hloc := isLocalSubalgebra_of_mem D P.ξmem
  rw [pointResidue_apply, P.ρXker, not_iff_not]
  show IsUnitIn P.fiberPointImage (P.ρ ⟨(y : D.Hp.K), P.ξη y.2⟩) ↔ _
  constructor
  · intro hu
    obtain ⟨-, hne, hinv⟩ := hu
    obtain ⟨z, hz, hzρ⟩ := (SeminormPushforward.mem_imageInResidueField P.η P.ρ).mp hinv
    by_contra hy
    have hyz : ¬ IsUnitIn P.ξ ((y : D.Hp.K) * z) := fun h => hy (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.of_mul_left h y.2 hz)
    rcases hloc _ (mul_mem y.2 hz) with h | h
    · exact hyz h
    · have hη := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mono P.ξη h
      have h0 : P.ρ ⟨1 - (y : D.Hp.K) * z, P.ξη (sub_mem (one_mem _) (mul_mem y.2 hz))⟩ = 0 := by
        have e : (⟨1 - (y : D.Hp.K) * z, P.ξη (sub_mem (one_mem _) (mul_mem y.2 hz))⟩ : P.η) =
            1 - ⟨(y : D.Hp.K), P.ξη y.2⟩ * z := Subtype.ext (by simp)
        rw [e, map_sub, map_one, map_mul]
        show 1 - P.ρ ⟨(y : D.Hp.K), P.ξη y.2⟩ * P.ρ z = 0
        rw [hzρ]
        rw [mul_inv_cancel₀ hne, sub_self]
      exact ((P.ker _).mp h0) hη
  · intro hu
    have hyη : IsUnitIn P.η (y : D.Hp.K) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mono P.ξη hu
    have hne : P.ρ ⟨(y : D.Hp.K), P.ξη y.2⟩ ≠ 0 := fun h => ((P.ker _).mp h) hyη
    refine ⟨(SeminormPushforward.mem_imageInResidueField P.η P.ρ).mpr ⟨_, y.2, rfl⟩, hne, ?_⟩
    refine (SeminormPushforward.mem_imageInResidueField P.η P.ρ).mpr ⟨⟨(y : D.Hp.K)⁻¹, P.ξη hu.2.2⟩, hu.2.2, ?_⟩
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul]
    have e : (⟨(y : D.Hp.K), P.ξη y.2⟩ * ⟨(y : D.Hp.K)⁻¹, P.ξη hu.2.2⟩ : P.η) = 1 :=
      Subtype.ext (by simp [mul_inv_cancel₀ hu.2.1])
    rw [e, map_one]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.isUnitIn_algebraMap_iff {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (x : D.xm.η) :
    IsUnitIn P.ξ (algebraMap D.H.K D.Hp.K x) ↔ IsUnitIn D.xm.η (x : D.H.K) := by
  constructor
  · intro h; have := isUnitIn_comapBase_of_isUnitIn_algebraMap (K := D.H.K) h; rwa [P.ξover] at this
  · intro h; apply isUnitIn_algebraMap_of_isUnitIn_comapBase; rw [P.ξover]; exact h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.mapViaTorsorResidue {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) : D.xm.η →+* D.XT.KT (D.j + 1) :=
  P.fiberResidueMap.toRingHom.comp (((IsScalarTower.toAlgHom Λ D.H.K D.Hp.K).comp D.xm.η.val).codRestrict P.ξ
    (fun x => algebraMap_mem P x)).toRingHom

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.baseResidue_apply {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (x : D.xm.η) :
    mapViaTorsorResidue P x = P.fiberResidueMap ⟨algebraMap D.H.K D.Hp.K x, algebraMap_mem P x⟩ := rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.baseResidue_eq_zero_iff {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (x : D.xm.η) : mapViaTorsorResidue P x = 0 ↔ D.xm.ρ x = 0 := by
  rw [baseResidue_apply, pointResidue_eq_zero_iff, D.xm.ker]
  exact not_congr (isUnitIn_algebraMap_iff P x)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.inducedLevelMap {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) : D.XT.KT D.j →+* D.XT.KT (D.j + 1) :=
  D.xm.ρ.toRingHom.liftOfRightInverse (Function.surjInv D.xm.surj) (Function.rightInverse_surjInv D.xm.surj)
    ⟨mapViaTorsorResidue P, fun x hx => by rw [RingHom.mem_ker] at hx ⊢; exact (baseResidue_eq_zero_iff P x).mpr hx⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.levelMap_residue {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (x : D.xm.η) : inducedLevelMap P (D.xm.ρ x) = mapViaTorsorResidue P x :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ x

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.levelMap_eq_algebraMap {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) : inducedLevelMap P = algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1)) := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9, -⟩ := D.levelHypotheses
  apply levelField_ringHom_ext D.XT D.j
  · intro y
    obtain ⟨a, rfl⟩ := D.S.e.surj y
    obtain ⟨hx, hy, e8⟩ := h8 a
    rw [← e8, levelMap_residue, baseResidue_apply, pointResidue_apply]
    obtain ⟨hx', hy', eX⟩ := P.agreeX a
    obtain ⟨hh, eY⟩ := P.ρYeq ⟨a, hx'⟩
    rw [e8, show algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1)) (D.XT.toLevelField D.j (D.S.e.ρ a)) =
      D.XT.toLevelField (D.j + 1) (D.S.e.ρ a) from rfl, ← eX]
    congr 1
    apply Subtype.ext
    show P.ρ _ = P.ρY _
    rw [eY]
  · intro a
    obtain ⟨h, e9⟩ := h9 a
    rw [← e9, levelMap_residue, baseResidue_apply, pointResidue_apply]
    obtain ⟨h', eT⟩ := P.agreeT (Fin.castSucc a)
    have hTl : D.XT.torusCoordinates (D.j + 1) (Fin.castSucc a) = algebraMap _ _ (D.XT.torusCoordinates D.j a) := by
      simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower.torusCoordinates]
    have hTf : D.torusCoordinates (Fin.castSucc a) = algebraMap D.H.K D.Hp.K (D.ym.T a) := by
      simp [DivisorConstructionData.torusCoordinates]
    rw [e9, ← hTl, ← eT]
    congr 1
    apply Subtype.ext
    show P.ρ _ = P.ρ _
    congr 1
    exact Subtype.ext hTf.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.pointResidue_algebraMap {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (x : D.xm.η) :
    P.fiberResidueMap ⟨algebraMap D.H.K D.Hp.K x, algebraMap_mem P x⟩ = algebraMap _ _ (D.xm.ρ x) := by
  rw [← baseResidue_apply, ← levelMap_residue, levelMap_eq_algebraMap]

end LiftedSeminorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
