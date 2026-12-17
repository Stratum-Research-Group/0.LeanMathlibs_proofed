import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.SequenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension.PartialExtensions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

section

variable {G Q : Scheme.{u}} (g : G ⟶ Q) (σ : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups G)

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension (i : ℕ) where
  carrier : Scheme.{u}
  toBase : carrier ⟶ Q
  pullbackIso : i ≤ σ.length → (pullback g toBase ≅ σ.schemeAt i)
  pullbackIso_hom_comp : ∀ h : i ≤ σ.length, (pullbackIso h).hom ≫ σ.projectionToBase i = pullback.fst g toBase

variable {g σ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension.center {i : ℕ} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension g σ i) : P.carrier.IdealSheafData :=
  if h : i < σ.length then ((σ.center i).comap (P.pullbackIso h.le).hom).map (pullback.snd g P.toBase) else ⊥

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension.center_eq {i : ℕ} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension g σ i) (h : i < σ.length) :
    P.center = ((σ.center i).comap (P.pullbackIso h.le).hom).map (pullback.snd g P.toBase) := dif_pos h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.isBlowup_of_eq {A B : Scheme.{u}} {π : A ⟶ B} {I J : B.IdealSheafData} (h : I = J)
    (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π J := h ▸ hb

variable [IsOpenImmersion g] [QuasiCompact g]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension.exists_next_iso {i : ℕ} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension g σ i) (h : i < σ.length) :
    ∃ E : pullback g (_root_.Desingularization.Blowup.blowup.proj P.center ≫ P.toBase) ≅ σ.schemeAt (i + 1),
      E.hom ≫ σ.projectionToBase (i + 1) = pullback.fst g (_root_.Desingularization.Blowup.blowup.proj P.center ≫ P.toBase) ∧
      E.inv ≫ pullback.snd g (_root_.Desingularization.Blowup.blowup.proj P.center ≫ P.toBase) ≫ _root_.Desingularization.Blowup.blowup.proj P.center =
        σ.transitionMapSucc i ≫ (P.pullbackIso h.le).inv ≫ pullback.snd g P.toBase := by
  set J := (σ.center i).comap (P.pullbackIso h.le).hom with hJ
  have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (_root_.Desingularization.Blowup.blowup.proj P.center) (J.map (pullback.snd g P.toBase)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.isBlowup_of_eq (P.center_eq h) (_root_.Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj _)
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.isBlowupAlongIdealSheaf_pullback_snd_of_map (pullback.snd g P.toBase) J hb
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (σ.transitionMapSucc i ≫ (P.pullbackIso h.le).inv) J := (σ.isBlowup i h).comp_iso_hom (P.pullbackIso h.le).symm
  obtain ⟨E0, hE0⟩ := h1.exists_iso h2
  refine ⟨(pullbackLeftPullbackSndIso g P.toBase (_root_.Desingularization.Blowup.blowup.proj P.center)).symm ≪≫ pullbackSymmetry _ _ ≪≫ E0,
    ?_, ?_⟩
  · have hs : σ.projectionToBase (i + 1) = σ.transitionMapSucc i ≫ σ.projectionToBase i :=
      (σ.transitionMap_comp_projectionToBase (Nat.le_succ i)).symm
    have hE1 : E0.hom ≫ σ.transitionMapSucc i ≫ σ.projectionToBase i =
        pullback.snd (_root_.Desingularization.Blowup.blowup.proj P.center) (pullback.snd g P.toBase) ≫ pullback.fst g P.toBase := by
      rw [← hE0, ← P.pullbackIso_hom_comp h.le]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hs, hE1]
    simp
  · have hE2 : E0.inv ≫ pullback.snd (_root_.Desingularization.Blowup.blowup.proj P.center) (pullback.snd g P.toBase) =
        σ.transitionMapSucc i ≫ (P.pullbackIso h.le).inv := by
      rw [← hE0]; simp
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, pullbackLeftPullbackSndIso_hom_snd_assoc,
      pullbackSymmetry_inv_comp_snd_assoc]
    rw [pullback.condition, ← Category.assoc, ← Category.assoc, hE2, Category.assoc]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension.next {i : ℕ} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension g σ i) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension g σ (i + 1) where
  carrier := _root_.Desingularization.Blowup.blowup P.center
  toBase := _root_.Desingularization.Blowup.blowup.proj P.center ≫ P.toBase
  pullbackIso h := (P.exists_next_iso (Nat.lt_of_succ_le h)).choose
  pullbackIso_hom_comp h := (P.exists_next_iso (Nat.lt_of_succ_le h)).choose_spec.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension.next_pullbackIso_inv {i : ℕ} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension g σ i) (h : i < σ.length) :
    (P.next.pullbackIso (Nat.succ_le_of_lt h)).inv ≫ pullback.snd g (_root_.Desingularization.Blowup.blowup.proj P.center ≫ P.toBase) ≫
        _root_.Desingularization.Blowup.blowup.proj P.center = σ.transitionMapSucc i ≫ (P.pullbackIso h.le).inv ≫ pullback.snd g P.toBase :=
  (P.exists_next_iso h).choose_spec.2

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.initialExtension : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension g σ 0 where
  carrier := Q
  toBase := 𝟙 Q
  pullbackIso _ := (asIso (pullback.fst g (𝟙 Q))) ≪≫ σ.isoZero.symm
  pullbackIso_hom_comp _ := by simp [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.projectionToBase, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.transitionMap]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension.PartialExtensions
