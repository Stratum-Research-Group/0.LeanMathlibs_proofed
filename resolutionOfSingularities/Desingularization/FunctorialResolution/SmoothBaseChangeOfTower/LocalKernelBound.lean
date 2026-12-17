import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.TowerProperties
import Desingularization.FunctorialResolution.KernelsUnderFlatBaseChange
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

namespace Desingularization.FunctorialResolution.SmoothBaseChangeOfTower

section

variable {X X' Y Y' : Scheme.{u}} {f : X' ⟶ X} {p : Y ⟶ X} {p' : Y' ⟶ X'} {f' : Y' ⟶ Y}

noncomputable def localMapOfPullback (sq : IsPullback f' p' p f) (x' : X') :
    pullback p' (X'.fromSpecStalk x') ⟶ pullback p (X.fromSpecStalk (f x')) :=
  pullback.map _ _ _ _ f' (Spec.map (f.stalkMap x')) f sq.w.symm
    (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm

noncomputable def localMapAtOfPullback (sq : IsPullback f' p' p f) (x' : X') (ξ : X) (h : f x' = ξ) :
    pullback p' (X'.fromSpecStalk x') ⟶ pullback p (X.fromSpecStalk ξ) :=
  match ξ, h with
  | _, rfl => localMapOfPullback sq x'

lemma localMapAtOfPullback_fst (sq : IsPullback f' p' p f) (x' : X') (ξ : X) (h : f x' = ξ) :
    localMapAtOfPullback sq x' ξ h ≫ pullback.fst p (X.fromSpecStalk ξ) = pullback.fst p' (X'.fromSpecStalk x') ≫ f' := by
  subst h
  simp only [localMapAtOfPullback, localMapOfPullback]
  exact pullback.lift_fst _ _ _

lemma ker_snd_le (sq : IsPullback f' p' p f) (x' : X') (ξ : X) (h : f x' = ξ)
    (I : (pullback p (X.fromSpecStalk ξ)).IdealSheafData) :
    Scheme.Hom.ker (pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f') ≤
      Scheme.Hom.ker ((I.comap (localMapAtOfPullback sq x' ξ h)).subschemeι ≫ pullback.fst p' (X'.fromSpecStalk x')) := by
  set φ := localMapAtOfPullback sq x' ξ h
  have hw : (I.comap φ).subschemeMap I φ (Scheme.IdealSheafData.le_map_comap I φ) ≫
      I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ) =
      ((I.comap φ).subschemeι ≫ pullback.fst p' (X'.fromSpecStalk x')) ≫ f' := by
    rw [Scheme.IdealSheafData.subschemeMap_subschemeι_assoc, localMapAtOfPullback_fst, Category.assoc]
  have key := Scheme.Hom.le_ker_comp
    (pullback.lift _ _ hw) (pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f')
  rwa [pullback.lift_snd] at key

end

def LocalKernelLe : Prop :=
  ∀ (X X' Y Y' : Scheme.{u}) (f : X' ⟶ X) [Smooth f] [IsLocallyNoetherian X] (p : Y ⟶ X)
    [LocallyOfFiniteType p] [QuasiCompact p] (p' : Y' ⟶ X') (f' : Y' ⟶ Y) (sq : IsPullback f' p' p f) (ξ : X)
    (I : (pullback p (X.fromSpecStalk ξ)).IdealSheafData),
    (I.support : Set ((pullback p (X.fromSpecStalk ξ) : Scheme.{u}) : Type u)) ⊆
      pullback.snd p (X.fromSpecStalk ξ) ⁻¹' {IsLocalRing.closedPoint (X.presheaf.stalk ξ)} →
    ∀ (ι : Type u) (x : ι → X') (hx : ∀ i, f (x i) = ξ),
      (∀ x' : X', f x' = ξ → (∀ y : X', f y = ξ → y ⤳ x' → y = x') → ∃ i, x i = x') →
      ⨅ i, Scheme.Hom.ker ((I.comap (localMapAtOfPullback sq (x i) ξ (hx i))).subschemeι ≫
          pullback.fst p' (X'.fromSpecStalk (x i))) ≤
        Scheme.Hom.ker (pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f')

lemma quasiCompact_localized_closedImmersion {X Y : Scheme.{u}} (p : Y ⟶ X) [IsLocallyNoetherian X] (ξ : X)
    (I : (pullback p (X.fromSpecStalk ξ)).IdealSheafData) :
    QuasiCompact (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) := by
  infer_instance

lemma comap_finset_inf {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) [Flat g] {ι : Type*} (s : Finset ι)
    (I : ι → Y.IdealSheafData) : (s.inf I).comap g = s.inf (fun i => (I i).comap g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.IdealSheafData.comap_top]
  | insert a s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, ← ih]
    exact comap_inf_of_flat Y Y' g (I a) (s.inf I)

lemma comap_iInf_of_finite {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) [Flat g] {ι : Type*} [Finite ι]
    (I : ι → Y.IdealSheafData) : (⨅ i, I i).comap g = ⨅ i, (I i).comap g := by
  have := Fintype.ofFinite ι
  simpa [Finset.inf_univ_eq_iInf] using comap_finset_inf g Finset.univ I

end Desingularization.FunctorialResolution.SmoothBaseChangeOfTower
