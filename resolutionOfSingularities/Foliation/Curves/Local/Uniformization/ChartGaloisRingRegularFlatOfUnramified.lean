import Foliation.Curves.Local.Uniformization.LocalUniformizationInputs
import Foliation.Algebra.LocalIndEtaleFaithfullyFlat
import Foliation.Algebra.EssentiallyEtaleNormal
import Foliation.Algebra.EssentiallyEtaleRegular

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization IsLocalRing

theorem forallChartGaloisRingRegularFlat_of_unramified (hE29 : Algebra.UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : Algebra.UnramifiedIffLeInertiaField.{u}) :
    ForallChartGaloisRingRegularFlat.{u} := by
  intro k Ω _ _ _ _ K F T K₀ _ _ ι D₀ ν₀ c G D γ Φ₀ h5 hc2
  obtain ⟨P, Kf, _, _, _, _, _, _, _, _, _, _, _, R, _, _, Kt, _, hR, hKt, hind, hfrac⟩ := hc2
  obtain ⟨-, -, -, -, -, hreg, -, hmSR, hFF⟩ := essentiallyEtale_inter_of_localIndEtale_of_inertiaField R hind Kt hfrac
    Algebra.faithfullyFlatLocalIndEtaleOverEssentiallyEtale Algebra.essentiallyEtaleOverNormalIsNormal Algebra.essentiallyEtaleOverRegularIsRegular hE29 hE30
  have hmR : ∀ x : Ω, x ∈ R ↔ x ∈ c.stageRing T.numBlocks := fun x => by
    rw [← SetLike.mem_coe, hR, SetLike.mem_coe]
  have hmK : ∀ x : Ω, x ∈ Kt ↔ x ∈ chartGaloisField c := fun x => by
    rw [← SetLike.mem_coe, hKt, SetLike.mem_coe]

  let φ : subalgebraInterField R Kt ≃+* chartGaloisRing c :=
    { toFun := fun s => ⟨⟨(s : Ω), (hmK _).1 (mem_subalgebraInterField.1 s.2).2⟩,
        (hmR _).1 (mem_subalgebraInterField.1 s.2).1⟩
      invFun := fun t => ⟨((t : chartGaloisField c) : Ω), mem_subalgebraInterField.2 ⟨(hmR _).2 t.2, (hmK _).2 (t : chartGaloisField c).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let ψ : R ≃+* c.stageRing T.numBlocks :=
    { toFun := fun s => ⟨(s : Ω), (hmR _).1 s.2⟩
      invFun := fun t => ⟨(t : Ω), (hmR _).2 t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hsq : (chartGaloisRingToRing c).comp (φ : subalgebraInterField R Kt →+* chartGaloisRing c) =
      (ψ : R →+* c.stageRing T.numBlocks).comp (algebraMap (subalgebraInterField R Kt) R) := by
    ext s; rfl
  have : IsLocalRing (c.stageRing T.numBlocks) := ψ.isLocalRing
  have hreg2 : IsRegularLocalRing (chartGaloisRing c) := IsRegularLocalRing.of_ringEquiv φ
  refine ⟨hreg2, inferInstance, ?_, ?_⟩
  · have h1 : (algebraMap (subalgebraInterField R Kt) R).FaithfullyFlat :=
      RingHom.faithfullyFlat_algebraMap_iff.2 hFF
    have h2 : ((ψ : R →+* c.stageRing T.numBlocks).comp ((algebraMap (subalgebraInterField R Kt) R).comp
        (φ.symm : chartGaloisRing c →+* subalgebraInterField R Kt))).FaithfullyFlat :=
      RingHom.FaithfullyFlat.stableUnderComposition _ _
        (RingHom.FaithfullyFlat.stableUnderComposition _ _
          (RingHom.FaithfullyFlat.of_bijective φ.symm.bijective) h1)
        (RingHom.FaithfullyFlat.of_bijective ψ.bijective)
    have h3 : chartGaloisRingToRing c = (ψ : R →+* c.stageRing T.numBlocks).comp ((algebraMap (subalgebraInterField R Kt) R).comp
        (φ.symm : chartGaloisRing c →+* subalgebraInterField R Kt)) := by
      ext s; rfl
    rw [← h3] at h2
    exact h2
  · have hS : maximalIdeal (chartGaloisRing c) = (maximalIdeal (subalgebraInterField R Kt)).map (φ : subalgebraInterField R Kt →+* chartGaloisRing c) :=
      (map_ringEquiv_maximalIdeal φ).symm
    have hRR : maximalIdeal (c.stageRing T.numBlocks) = (maximalIdeal R).map (ψ : R →+* c.stageRing T.numBlocks) :=
      (map_ringEquiv_maximalIdeal ψ).symm
    rw [hS, hRR, Ideal.map_map, hsq, ← Ideal.map_map, hmSR]

end Foliation.Curves.Local.Uniformization
