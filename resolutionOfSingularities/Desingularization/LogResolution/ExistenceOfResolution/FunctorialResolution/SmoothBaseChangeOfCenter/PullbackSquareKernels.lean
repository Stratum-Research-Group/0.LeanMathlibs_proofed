import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.GenericSingularPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.PullbackSquareKernels
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

section

variable {X X' Y Y' : Scheme.{u}} {f : X' ⟶ X} {p : Y ⟶ X} {p' : Y' ⟶ X'} {f' : Y' ⟶ Y}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.pullbackSquareLocalMap (sq : IsPullback f' p' p f) (x' : X') :
    pullback p' (X'.fromSpecStalk x') ⟶ pullback p (X.fromSpecStalk (f x')) :=
  pullback.map _ _ _ _ f' (Spec.map (f.stalkMap x')) f sq.w.symm
    (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.pullbackSquareLocalMapOfEq (sq : IsPullback f' p' p f) (x' : X') (ξ : X) (h : f x' = ξ) :
    pullback p' (X'.fromSpecStalk x') ⟶ pullback p (X.fromSpecStalk ξ) :=
  match ξ, h with
  | _, rfl => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.pullbackSquareLocalMap sq x'

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.pullbackSquareLocalMapOfEq_fst (sq : IsPullback f' p' p f) (x' : X') (ξ : X) (h : f x' = ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.pullbackSquareLocalMapOfEq sq x' ξ h ≫ pullback.fst p (X.fromSpecStalk ξ) = pullback.fst p' (X'.fromSpecStalk x') ≫ f' := by
  subst h
  exact pullback.lift_fst _ _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.ker_pullbackSnd_le_ker_comap (sq : IsPullback f' p' p f) (x' : X') (ξ : X) (h : f x' = ξ)
    (I : (pullback p (X.fromSpecStalk ξ)).IdealSheafData) :
    Scheme.Hom.ker (pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f') ≤
      Scheme.Hom.ker ((I.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.pullbackSquareLocalMapOfEq sq x' ξ h)).subschemeι ≫ pullback.fst p' (X'.fromSpecStalk x')) := by
  let φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.pullbackSquareLocalMapOfEq sq x' ξ h
  let m := Scheme.IdealSheafData.subschemeMap (I.comap φ) I φ ((Scheme.IdealSheafData.map_gc φ).le_u_l I)
  have hm : m ≫ I.subschemeι = (I.comap φ).subschemeι ≫ φ :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have hw : m ≫ (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) =
      ((I.comap φ).subschemeι ≫ pullback.fst p' (X'.fromSpecStalk x')) ≫ f' := by
    rw [← Category.assoc, hm, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.pullbackSquareLocalMapOfEq_fst, Category.assoc]
  have e : (I.comap φ).subschemeι ≫ pullback.fst p' (X'.fromSpecStalk x') =
      pullback.lift m _ hw ≫ pullback.snd _ _ := (pullback.lift_snd _ _ _).symm
  rw [e]
  exact Scheme.Hom.le_ker_comp _ _

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.LocalKernelInfLe : Prop :=
  ∀ (X X' Y Y' : Scheme.{u}) (f : X' ⟶ X) [Smooth f] [IsLocallyNoetherian X] (p : Y ⟶ X)
    [LocallyOfFiniteType p] [QuasiCompact p] (p' : Y' ⟶ X') (f' : Y' ⟶ Y) (sq : IsPullback f' p' p f) (ξ : X)
    (I : (pullback p (X.fromSpecStalk ξ)).IdealSheafData),
    (I.support : Set ((pullback p (X.fromSpecStalk ξ) : Scheme.{u}) : Type u)) ⊆
      pullback.snd p (X.fromSpecStalk ξ) ⁻¹' {IsLocalRing.closedPoint (X.presheaf.stalk ξ)} →
    ∀ (ι : Type u) (x : ι → X') (hx : ∀ i, f (x i) = ξ),
      (∀ x' : X', f x' = ξ → (∀ y : X', f y = ξ → y ⤳ x' → y = x') → ∃ i, x i = x') →
      ⨅ i, Scheme.Hom.ker ((I.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.pullbackSquareLocalMapOfEq sq (x i) ξ (hx i))).subschemeι ≫
          pullback.fst p' (X'.fromSpecStalk (x i))) ≤
        Scheme.Hom.ker (pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f')

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.quasiCompact_subschemeι_comp_pullbackFst {X Y : Scheme.{u}} (p : Y ⟶ X) [IsLocallyNoetherian X] (ξ : X)
    (I : (pullback p (X.fromSpecStalk ξ)).IdealSheafData) :
    QuasiCompact (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) := by
  have : QuasiCompact (X.fromSpecStalk ξ) := quasiCompact_of_noetherianSpace_source _
  infer_instance

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.quasiSeparated_subschemeι_comp_pullbackFst {X Y : Scheme.{u}} (p : Y ⟶ X) (ξ : X)
    (I : (pullback p (X.fromSpecStalk ξ)).IdealSheafData) :
    QuasiSeparated (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) := by
  infer_instance

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.comap_finset_inf (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheafComapInfOfFlat.{u}) {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) [Flat g] {ι : Type*}
    (s : Finset ι) (I : ι → Y.IdealSheafData) : (s.inf I).comap g = s.inf (fun i => (I i).comap g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.IdealSheafData.comap_top]
  | insert a s _ ih => rw [Finset.inf_insert, Finset.inf_insert, hI, ih]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.comap_iInf_of_finite (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheafComapInfOfFlat.{u}) {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) [Flat g] {ι : Type*}
    [Finite ι] (I : ι → Y.IdealSheafData) : (⨅ i, I i).comap g = ⨅ i, (I i).comap g := by
  cases nonempty_fintype ι
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.comap_finset_inf hI]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.PullbackSquareKernels
