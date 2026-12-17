import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FiberPoint
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SeminormPushforward
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace PolynomialFractionRing
variable {Λ : Type u} [CommRing Λ]

lemma levelField_ringHom_ext {S : EmbeddedPointData Λ} (XT : RadiusTorsorTower S) : ∀ (i : ℕ) {M : Type u} [Field M] (f g : XT.KT i →+* M),
    (∀ x, f (XT.toLevelField i x) = g (XT.toLevelField i x)) → (∀ a, f (XT.torusCoords i a) = g (XT.torusCoords i a)) → f = g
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
        simp only [RadiusTorsorTower.torusCoords, a.2, dif_pos, Fin.eta] at this
        exact this
    have hT : f (XT.T i) = g (XT.T i) := by
      have := h2 (Fin.last i); simpa [RadiusTorsorTower.torusCoords] using this
    let E : IntermediateField (XT.KT i) (XT.KT (i + 1)) :=
      Subfield.toIntermediateField (RingHom.eqLocusField f g) (fun x => RingHom.congr_fun hb x)
    have hE : IntermediateField.adjoin (XT.KT i) {XT.T i} ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hT)
    have htop := (XT.isRadiusTorsorFrame_succ i).2.1
    ext y
    have : y ∈ E := hE (by rw [htop]; trivial)
    exact this

lemma algebraMap_mem_fiberPoint {D : DivisorData Λ} (P : DivisorPoint D) (x : D.xm.η) : algebraMap D.H.K D.Hp.K x ∈ P.ξ := by
  have : (x : D.H.K) ∈ comapBase (K := D.H.K) P.ξ := by rw [P.ξover]; exact x.2
  exact this

lemma isLocalSubalgebra_of_mem_space (D : DivisorData Λ) {R : Subalgebra Λ D.Hp.K} (h : R ∈ D.Hp.F.X) : IsLocalSubalgebra R := by
  obtain ⟨-, -, hX, -⟩ := D.isRadiusTorsorFrame
  rw [hX] at h
  obtain ⟨A, m₁, m₂, -, hs⟩ := h
  exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hs).1

lemma fiberResidueMap_apply {D : DivisorData Λ} (P : DivisorPoint D) (a : P.ξ) :
    P.fiberResidueMap a = P.ρX ⟨P.ρ ⟨(a : D.Hp.K), P.ξη a.2⟩, (PointPushforward.mem_imagePoint P.η P.ρ).mpr ⟨_, a.2, rfl⟩⟩ := rfl

lemma fiberResidueMap_eq_zero_iff {D : DivisorData Λ} (P : DivisorPoint D) (y : P.ξ) : P.fiberResidueMap y = 0 ↔ ¬ IsUnitIn P.ξ (y : D.Hp.K) := by
  have hloc := isLocalSubalgebra_of_mem_space D P.ξmem
  rw [fiberResidueMap_apply, P.ρXker, not_iff_not]
  show IsUnitIn P.towerPoint (P.ρ ⟨(y : D.Hp.K), P.ξη y.2⟩) ↔ _
  constructor
  · intro hu
    obtain ⟨-, hne, hinv⟩ := hu
    obtain ⟨z, hz, hzρ⟩ := (PointPushforward.mem_imagePoint P.η P.ρ).mp hinv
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
    refine ⟨(PointPushforward.mem_imagePoint P.η P.ρ).mpr ⟨_, y.2, rfl⟩, hne, ?_⟩
    refine (PointPushforward.mem_imagePoint P.η P.ρ).mpr ⟨⟨(y : D.Hp.K)⁻¹, P.ξη hu.2.2⟩, hu.2.2, ?_⟩
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul]
    have e : (⟨(y : D.Hp.K), P.ξη y.2⟩ * ⟨(y : D.Hp.K)⁻¹, P.ξη hu.2.2⟩ : P.η) = 1 :=
      Subtype.ext (by simp [mul_inv_cancel₀ hu.2.1])
    rw [e, map_one]

lemma isUnitIn_fiberPoint_algebraMap_iff {D : DivisorData Λ} (P : DivisorPoint D) (x : D.xm.η) :
    IsUnitIn P.ξ (algebraMap D.H.K D.Hp.K x) ↔ IsUnitIn D.xm.η (x : D.H.K) := by
  constructor
  · intro h; have := isUnitIn_comapBase_of_isUnitIn_algebraMap (K := D.H.K) h; rwa [P.ξover] at this
  · intro h; apply isUnitIn_algebraMap_of_isUnitIn_comapBase; rw [P.ξover]; exact h

noncomputable def valuationRingToNextResidue {D : DivisorData Λ} (P : DivisorPoint D) : D.xm.η →+* D.XT.KT (D.j + 1) :=
  P.fiberResidueMap.toRingHom.comp (((IsScalarTower.toAlgHom Λ D.H.K D.Hp.K).comp D.xm.η.val).codRestrict P.ξ
    (fun x => algebraMap_mem_fiberPoint P x)).toRingHom

lemma valuationRingToNextResidue_apply {D : DivisorData Λ} (P : DivisorPoint D) (x : D.xm.η) :
    valuationRingToNextResidue P x = P.fiberResidueMap ⟨algebraMap D.H.K D.Hp.K x, algebraMap_mem_fiberPoint P x⟩ := rfl

lemma valuationRingToNextResidue_eq_zero_iff {D : DivisorData Λ} (P : DivisorPoint D) (x : D.xm.η) : valuationRingToNextResidue P x = 0 ↔ D.xm.ρ x = 0 := by
  rw [valuationRingToNextResidue_apply, fiberResidueMap_eq_zero_iff, D.xm.ker]
  exact not_congr (isUnitIn_fiberPoint_algebraMap_iff P x)

noncomputable def residueFieldToNext {D : DivisorData Λ} (P : DivisorPoint D) : D.XT.KT D.j →+* D.XT.KT (D.j + 1) :=
  D.xm.ρ.toRingHom.liftOfRightInverse (Function.surjInv D.xm.surj) (Function.rightInverse_surjInv D.xm.surj)
    ⟨valuationRingToNextResidue P, fun x hx => by rw [RingHom.mem_ker] at hx ⊢; exact (valuationRingToNextResidue_eq_zero_iff P x).mpr hx⟩

lemma residueFieldToNext_residueMap {D : DivisorData Λ} (P : DivisorPoint D) (x : D.xm.η) : residueFieldToNext P (D.xm.ρ x) = valuationRingToNextResidue P x :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ x

lemma residueFieldToNext_eq_algebraMap {D : DivisorData Λ} (P : DivisorPoint D) : residueFieldToNext P = algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1)) := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9, -⟩ := D.isInductionLevel
  apply levelField_ringHom_ext D.XT D.j
  · intro y
    obtain ⟨a, rfl⟩ := D.S.e.surj y
    obtain ⟨hx, hy, e8⟩ := h8 a
    rw [← e8, residueFieldToNext_residueMap, valuationRingToNextResidue_apply, fiberResidueMap_apply]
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
    rw [← e9, residueFieldToNext_residueMap, valuationRingToNextResidue_apply, fiberResidueMap_apply]
    obtain ⟨h', eT⟩ := P.agreeT (Fin.castSucc a)
    have hTl : D.XT.torusCoords (D.j + 1) (Fin.castSucc a) = algebraMap _ _ (D.XT.torusCoords D.j a) := by
      simp [RadiusTorsorTower.torusCoords]
    have hTf : D.torusCoords (Fin.castSucc a) = algebraMap D.H.K D.Hp.K (D.ym.T a) := by
      simp [DivisorData.torusCoords]
    rw [e9, ← hTl, ← eT]
    congr 1
    apply Subtype.ext
    show P.ρ _ = P.ρ _
    congr 1
    exact Subtype.ext hTf.symm

theorem fiberResidueMap_algebraMap_eq_residueMap {D : DivisorData Λ} (P : DivisorPoint D) (x : D.xm.η) :
    P.fiberResidueMap ⟨algebraMap D.H.K D.Hp.K x, algebraMap_mem_fiberPoint P x⟩ = algebraMap _ _ (D.xm.ρ x) := by
  rw [← valuationRingToNextResidue_apply, ← residueFieldToNext_residueMap, residueFieldToNext_eq_algebraMap]

end PolynomialFractionRing
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
