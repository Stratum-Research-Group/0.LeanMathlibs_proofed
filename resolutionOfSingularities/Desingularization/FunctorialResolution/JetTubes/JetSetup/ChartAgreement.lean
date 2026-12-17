import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartMapProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoordinateFieldMaps
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace ChartAgreement

theorem away_maps_agree {B F Λ : Type u} [CommRing B] [CommRing F] [Algebra B F] [CommRing Λ]
    (hinjB : Function.Injective (algebraMap B F)) {s s' : B}
    (f : Localization.Away s →+* F) (f' : Localization.Away s' →+* F)
    (hf : ∀ b, f (algebraMap B _ b) = algebraMap B F b) (hf' : ∀ b, f' (algebraMap B _ b) = algebraMap B F b)
    (ξ : B →+* Λ) (hm : IsUnit (ξ s)) (hm' : IsUnit (ξ s')) (y : Localization.Away s) (y' : Localization.Away s')
    (hyy : f y = f' y') :
    IsLocalization.Away.lift s hm y = IsLocalization.Away.lift s' hm' y' := by
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) y
  obtain ⟨⟨b', ⟨_, n', rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s') y'
  have e1 : f (IsLocalization.mk' (Localization.Away s) b (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)) *
      algebraMap B F (s ^ n) = algebraMap B F b := by
    have h := congrArg f (IsLocalization.mk'_spec (Localization.Away s) b (⟨s ^ n, n, rfl⟩ : Submonoid.powers s))
    rw [map_mul, hf, hf] at h
    exact h
  have e2 : f' (IsLocalization.mk' (Localization.Away s') b' (⟨s' ^ n', n', rfl⟩ : Submonoid.powers s')) *
      algebraMap B F (s' ^ n') = algebraMap B F b' := by
    have h := congrArg f' (IsLocalization.mk'_spec (Localization.Away s') b' (⟨s' ^ n', n', rfl⟩ : Submonoid.powers s'))
    rw [map_mul, hf', hf'] at h
    exact h
  have hB : b * s' ^ n' = b' * s ^ n := by
    apply hinjB
    rw [map_mul, map_mul, ← e1, ← e2, hyy]
    ring
  have hu : IsUnit (ξ (s' ^ n')) := by
    rw [map_pow]
    exact hm'.pow n'
  obtain ⟨v, hv⟩ : ∃ v, IsLocalization.Away.lift s' hm'
      (IsLocalization.mk' (Localization.Away s') b' (⟨s' ^ n', n', rfl⟩ : Submonoid.powers s')) = v := ⟨_, rfl⟩
  rw [hv]
  have hv' : ξ b' = ξ (s' ^ n') * v := by
    unfold IsLocalization.Away.lift at hv
    exact (IsLocalization.lift_mk'_spec _ _ _ _).mp hv
  unfold IsLocalization.Away.lift
  rw [IsLocalization.lift_mk'_spec]
  apply hu.mul_left_cancel
  show ξ (s' ^ n') * ξ b = ξ (s' ^ n') * (ξ (s ^ n) * v)
  rw [← map_mul, mul_comm (s' ^ n') b, hB, map_mul, hv']
  ring

end ChartAgreement

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

private theorem range_symm_val {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f) (w : f.range) :
    f ((AlgEquiv.ofInjective f hf).symm w) = w :=
  congrArg Subtype.val ((AlgEquiv.ofInjective f hf).apply_symm_apply w)

private theorem liftAlgHom_algebraMap_apply {R B M P : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
    {N : Submonoid B} [CommSemiring M] [Algebra B M] [IsLocalization N M] [Algebra R M] [IsScalarTower R B M]
    [CommSemiring P] [Algebra R P] {f : B →ₐ[R] P} (hf : ∀ y : N, IsUnit (f y)) (c : B) :
    IsLocalization.liftAlgHom (S := M) hf (algebraMap B M c) = f c :=
  IsLocalization.lift_eq _ c

theorem chart_agreement : S.PointExtensionsAgree := by
  intro i j a' b' h₁ h₂ TA g Jm _ hu hinj κ _ _ ξ R R' s s' hs hs' hR hR' hm hm' x hx hx'
  have hfa : ∀ {t : S.FrameChartAlgebra TA g Jm} (ht : t ≠ 0) (c : S.FrameChartAlgebra TA g Jm),
      S.awayToFractionField TA g Jm ht (algebraMap _ (Localization.Away t) c) =
        algebraMap _ (S.FrameChartField TA g Jm) c := by
    intro t ht c
    exact liftAlgHom_algebraMap_apply _ c
  have hinjA : ∀ {t : S.FrameChartAlgebra TA g Jm} (ht : t ≠ 0),
      Function.Injective (S.awayToFractionField TA g Jm ht) := by
    intro t ht
    have h1 : Function.Injective (algebraMap (S.FrameChartAlgebra TA g Jm) (Localization.Away t)) :=
      IsLocalization.injective (Localization.Away t) (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
    have h2 := IsFractionRing.injective (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)
    exact (IsLocalization.lift_injective_iff _).mpr fun x y => h1.eq_iff.trans h2.eq_iff.symm
  have hval : ∀ {t : S.FrameChartAlgebra TA g Jm} (ht : t ≠ 0) (T : Subalgebra k S.AmbientFunctionField)
      (hT : ∀ x ∈ T, S.coordinateFieldMap TA g Jm hu hinj x ∈ (S.awayToFractionField TA g Jm ht).range) (z : T),
      S.awayToFractionField TA g Jm ht (S.subalgebraToLocalization TA g Jm hu hinj T ht hT z) =
        S.coordinateFieldMap TA g Jm hu hinj z := by
    intro t ht T hT z
    unfold JetSetup.subalgebraToLocalization
    exact range_symm_val _ (hinjA ht) _
  have hyy : (S.awayToFractionField TA g Jm hs).toRingHom (S.subalgebraToLocalization TA g Jm hu hinj R hs hR ⟨x, hx⟩) =
      (S.awayToFractionField TA g Jm hs').toRingHom (S.subalgebraToLocalization TA g Jm hu hinj R' hs' hR' ⟨x, hx'⟩) :=
    (hval hs R hR ⟨x, hx⟩).trans (hval hs' R' hR' ⟨x, hx'⟩).symm
  have key := ChartAgreement.away_maps_agree (IsFractionRing.injective _ _)
    (S.awayToFractionField TA g Jm hs).toRingHom (S.awayToFractionField TA g Jm hs').toRingHom
    (hfa hs) (hfa hs') ξ.toRingHom hm hm' _ _ hyy
  exact key

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
