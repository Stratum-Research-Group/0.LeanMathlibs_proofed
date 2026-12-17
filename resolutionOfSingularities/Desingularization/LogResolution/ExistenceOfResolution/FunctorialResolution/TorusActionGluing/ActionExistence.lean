import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ActionCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ActionOfCoaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.AffineTorusPullbacks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorsorConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverIntegers
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ActionExistence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.exists_isGm (X : Scheme.{u}) : ∃ (W : Scheme.{u}) (pr : W ⟶ X) (τ : Γ(W, ⊤)ˣ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr τ := by
  let τ0 : Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt.{u}, ⊤)ˣ :=
    Units.map ((Scheme.ΓSpecIso (CommRingCat.of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LaurentInt.{u})).inv.hom : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LaurentInt.{u} →* Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt.{u}, ⊤)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitT (ULift.{u} ℤ))
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitToTorus τ0 = 𝟙 _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt.{u} := by
    rw [show 𝟙 _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt.{u} = _ from (toSpecΓ_SpecMap_ΓSpecIso_inv (CommRingCat.of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LaurentInt.{u})).symm]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitToTorus
    congr 2
    apply CommRingCat.hom_ext
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentPolynomial_ringHom_ext
    · intro a
      exact RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.intHom_ext (R := Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt.{u}, ⊤)) ((CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit τ0)).hom.comp C)
        ((Scheme.ΓSpecIso (CommRingCat.of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LaurentInt.{u})).inv.hom.comp C)) a
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit, τ0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentUnitT, eval₂_T]
  refine ⟨pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt.{u}), pullback.fst _ _, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback (pullback.snd _ _) τ0, ?_⟩
  have hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTorusPullback (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt.{u})) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback (pullback.snd _ _) τ0) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTorusPullback
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.comp_unitToTorus, h0, Category.comp_id]
    exact IsPullback.of_hasPullback _ _
  exact fun U => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isAffineOpen_and_bijective_of_isTorusPullback _ _ hP U

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.action_exists_for_coactions : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ActionExistsForCoactions.{u} := by
  intro X c hc
  obtain ⟨W, pr, τ, hG⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.exists_isGm X
  obtain ⟨act, hA⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.exists_action_of_coaction_of_isGm pr τ hG c hc
  exact ⟨W, pr, act, τ, hA⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ActionExistence
