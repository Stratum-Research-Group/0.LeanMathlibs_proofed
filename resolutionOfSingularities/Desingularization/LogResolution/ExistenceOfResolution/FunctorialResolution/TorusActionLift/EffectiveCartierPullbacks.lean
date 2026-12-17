import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.CartierPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.SmoothCoaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverIntegers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TrivialTorsors
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.EffectiveCartierPullbacks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.flat_torus_toSpecInt : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt.{u}) := by
  have h : Smooth (Spec.map (CommRingCat.ofHom (C : ULift.{u} ℤ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LaurentInt.{u}))) :=
    HasRingHomProperty.Spec_iff.mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.smooth_laurentPolynomial_C _)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.specInt_hom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt) (Spec.map (CommRingCat.ofHom (C : ULift.{u} ℤ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LaurentInt.{u})))]
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.flat_of_isTorusPullback {X W : Scheme.{u}} (pr : W ⟶ X) (τ : Γ(W, ⊤)ˣ) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTorusPullback pr τ) : Flat pr :=
  MorphismProperty.of_isPullback h.flip _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.flat_torus_toSpecInt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isEffectiveCartier_comap_of_isNormalizedBlowup {X X' : Scheme.{u}} (ν : X' ⟶ X) (K : X.IdealSheafData) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (K.comap ν) := by
  obtain ⟨B, b, ν', hb, hcomp, -, hNm, U, -, hUi, hUd'⟩ := hN
  have : IsIso (ν' ∣_ U) := hUi
  rw [← hcomp, Scheme.IdealSheafData.comap_comp]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_dense ν' hb.1 (fun t => (hNm t).1) (hUd'.mono ?_)
  intro w hw
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.stalkMap_injective_of_isIso_restrict ν' U w hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isEffectiveCartier_comap_action : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ActionComapEffectiveCartier.{u} := by
  intro X X' W W' ν K pr act τ pr' νW hN hK hG hp O
  have hν := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isEffectiveCartier_comap_of_isNormalizedBlowup ν K hN
  have hflat : Flat pr' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.flat_of_isTorusPullback pr' _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isTorusPullback_of_isTrivialTorusTorsor pr' _ hG)
  have e : K.comap (O.ι ≫ νW ≫ act) = ((K.comap ν).comap pr').comap O.ι := by
    rw [← Category.assoc, Scheme.IdealSheafData.comap_comp, hK, ← Scheme.IdealSheafData.comap_comp,
      Category.assoc, ← hp.w, ← Category.assoc, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp]
  rw [e]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.isEffectiveCartier_comap_of_flat _ O.ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.isEffectiveCartier_comap_of_flat _ pr' hν)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.EffectiveCartierPullbacks
