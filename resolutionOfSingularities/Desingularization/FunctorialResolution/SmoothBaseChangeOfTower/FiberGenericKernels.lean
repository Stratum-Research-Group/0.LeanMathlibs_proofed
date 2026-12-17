import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.LocalKernelBound
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

namespace Desingularization.FunctorialResolution.SmoothBaseChangeOfTower

def FiberGenericKernelsTrivial : Prop :=
  ∀ (X X' Z P : Scheme.{u}) (f : X' ⟶ X) [Smooth f] [IsLocallyNoetherian X] (ξ : X)
    (T : Z ⟶ Spec (X.presheaf.stalk ξ)) [LocallyOfFiniteType T] [QuasiCompact T]
    (a : P ⟶ Z) (q : P ⟶ X'), IsPullback a q (T ≫ X.fromSpecStalk ξ) f →
    (∀ z : Z, T z = IsLocalRing.closedPoint (X.presheaf.stalk ξ)) →
    ∀ (ι : Type u) (x : ι → X'), (∀ i, f (x i) = ξ) →
      (∀ x' : X', f x' = ξ → (∀ y : X', f y = ξ → y ⤳ x' → y = x') → ∃ i, x i = x') →
      ⨅ i, Scheme.Hom.ker (pullback.fst q (X'.fromSpecStalk (x i))) = ⊥

section

variable {X X' Y Y' : Scheme.{u}} {f : X' ⟶ X} {p : Y ⟶ X} {p' : Y' ⟶ X'} {f' : Y' ⟶ Y}

lemma factor_through_localized_pullback (sq : IsPullback f' p' p f) (x : X') (ξ : X) (h : f x = ξ)
    (I : (pullback p (X.fromSpecStalk ξ)).IdealSheafData) :
    ∃ u : pullback (pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f' ≫ p')
        (X'.fromSpecStalk x) ⟶ (I.comap (localMapAtOfPullback sq x ξ h)).subscheme,
      u ≫ (I.comap (localMapAtOfPullback sq x ξ h)).subschemeι ≫ pullback.fst p' (X'.fromSpecStalk x) =
        pullback.fst _ _ ≫ pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f' := by
  classical
  have hw : (pullback.fst (pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f' ≫ p')
        (X'.fromSpecStalk x) ≫ pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f') ≫ p' =
      pullback.snd _ _ ≫ X'.fromSpecStalk x := by
    rw [Category.assoc]
    exact pullback.condition
  let w := pullback.lift _ _ hw
  have hc : w ≫ localMapAtOfPullback sq x ξ h =
      (pullback.fst _ _ ≫ pullback.fst (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f') ≫
        I.subschemeι := by
    rw [← cancel_mono (pullback.fst p (X.fromSpecStalk ξ))]
    have hP := pullback.condition (f := I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) (g := f')
    simp only [w, Category.assoc, localMapAtOfPullback_fst, pullback.lift_fst_assoc]
    rw [← hP]
  refine ⟨pullback.lift w _ hc ≫ (I.comapIso (localMapAtOfPullback sq x ξ h)).inv, ?_⟩
  rw [Category.assoc, Scheme.IdealSheafData.comapIso_inv_subschemeι_assoc, pullback.lift_fst_assoc]
  exact pullback.lift_fst _ _ _

end

theorem local_kernel_le_of_fiber_generic_kernels_trivial (hA : FiberGenericKernelsTrivial.{u}) : LocalKernelLe.{u} := by
  intro X X' Y Y' f _ _ p _ _ p' f' sq ξ I hI ι x hx hgen
  have hpb : IsPullback (pullback.fst (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f')
      (pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f' ≫ p')
      ((I.subschemeι ≫ pullback.snd p (X.fromSpecStalk ξ)) ≫ X.fromSpecStalk ξ) f := by
    have hsq :=
      (IsPullback.of_hasPullback (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f').paste_vert sq
    simpa only [Category.assoc, pullback.condition] using hsq
  have hT : ∀ z : I.subscheme, (I.subschemeι ≫ pullback.snd p (X.fromSpecStalk ξ)) z =
      IsLocalRing.closedPoint (X.presheaf.stalk ξ) := by
    intro z
    have hz : I.subschemeι z ∈ (I.support : Set _) := by
      rw [← I.range_subschemeι]
      exact ⟨z, rfl⟩
    exact hI hz
  have H := hA X X' I.subscheme _ f ξ (I.subschemeι ≫ pullback.snd p (X.fromSpecStalk ξ)) _ _ hpb hT ι x hx hgen
  have gc : GaloisConnection
      (fun J : Y'.IdealSheafData =>
        J.comap (pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f'))
      (fun K => K.map (pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f')) :=
    fun _ _ => Scheme.IdealSheafData.le_map_iff_comap_le.symm
  refine le_trans (b := ⨅ i, (Scheme.Hom.ker (pullback.fst
      (pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f' ≫ p')
      (X'.fromSpecStalk (x i)))).map (pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f'))
    (iInf_mono fun i => ?_) (le_of_eq ((gc.u_iInf).symm.trans ?_))
  · obtain ⟨v, hv⟩ := factor_through_localized_pullback sq (x i) ξ (hx i) I
    rw [Scheme.IdealSheafData.map_ker, ← hv, Scheme.Hom.ker_comp v]
    exact (Scheme.IdealSheafData.map_bot _).symm.trans_le (Scheme.IdealSheafData.map_mono _ bot_le)
  · rw [H, Scheme.IdealSheafData.map_bot]

end Desingularization.FunctorialResolution.SmoothBaseChangeOfTower
