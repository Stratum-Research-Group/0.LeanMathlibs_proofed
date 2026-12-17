import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.ExtensionTowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension.PartialExtensions
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IteratedBlowups.BlowupSequenceBasic
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PullbackIsomorphisms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.congrHom_hom_fst {G Q Y : Scheme.{u}} (g : G ⟶ Q) {f f' : Y ⟶ Q} (h : f = f') :
    (pullback.congrHom (rfl : g = g) h).hom ≫ pullback.fst g f' = pullback.fst g f := by
  subst h
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.congrHom_hom_snd {G Q Y : Scheme.{u}} (g : G ⟶ Q) {f f' : Y ⟶ Q} (h : f = f') :
    (pullback.congrHom (rfl : g = g) h).hom ≫ pullback.snd g f' = pullback.snd g f := by
  subst h
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.map_eq_ker {Z X : Scheme.{u}} (B : Z.IdealSheafData) (f : Z ⟶ X) :
    B.map f = Scheme.Hom.ker (B.subschemeι ≫ f) := by
  rw [← Scheme.IdealSheafData.map_ker, Scheme.IdealSheafData.ker_subschemeι]

variable {G Q : Scheme.{u}} (g : G ⟶ Q) [IsOpenImmersion g] [QuasiCompact g] (σ : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups G)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso (i : ℕ) (hi : i ≤ σ.length) : σ.schemeAt i ≅ pullback g ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).projectionToBase i) :=
  ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).pullbackIso hi).symm ≪≫ pullback.congrHom rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq_structMap g σ i).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso_hom_fst (i : ℕ) (hi : i ≤ σ.length) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso g σ i hi).hom ≫ pullback.fst g ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).projectionToBase i) = σ.projectionToBase i := by
  show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).pullbackIso hi).inv ≫ (pullback.congrHom rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq_structMap g σ i).symm).hom ≫
    pullback.fst g ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).projectionToBase i) = σ.projectionToBase i
  erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.congrHom_hom_fst]
  rw [← (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).pullbackIso_hom_comp hi]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso_hom_snd (i : ℕ) (hi : i ≤ σ.length) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso g σ i hi).hom ≫ pullback.snd g ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).projectionToBase i) =
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).pullbackIso hi).inv ≫ pullback.snd g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).toBase := by
  show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).pullbackIso hi).inv ≫ (pullback.congrHom rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq_structMap g σ i).symm).hom ≫
    pullback.snd g ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).projectionToBase i) = _
  erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.congrHom_hom_snd]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.center_eq_comap (i : ℕ) (hi : i < σ.length) :
    σ.center i = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).center i).comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso g σ i hi.le).hom ≫
      pullback.snd g ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).projectionToBase i)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso_hom_snd]
  show σ.center i = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).center).comap _
  rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).center_eq hi, Scheme.IdealSheafData.comap_comp,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.comap_map_eq_of_flat_of_mono, ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
    Scheme.IdealSheafData.comap_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.blowupMap_comp_pullbackIso (i : ℕ) (hi : i < σ.length) (hr : i ≤ i + 1) :
    σ.transitionMapSucc i ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso g σ i hi.le).hom = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso g σ (i + 1) hi).hom ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).pullbackTransitionMap g hr := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso_hom_fst, Category.assoc, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.pullbackTransitionMap_fst,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso_hom_fst, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.blowupMorphism_eq_transitionMap, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.transitionMap_comp_projectionToBase]
  · rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso_hom_snd, Category.assoc, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.pullbackTransitionMap_snd, ← Category.assoc,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso_hom_snd]
    have hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).transitionMap hr = _root_.Desingularization.Blowup.blowup.proj (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).center := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq_blowupMap g σ i
    rw [hd]
    have h2 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).next_pullbackIso_inv hi
    exact (h2.symm.trans (Category.assoc _ _ _).symm)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PullbackIsomorphisms
