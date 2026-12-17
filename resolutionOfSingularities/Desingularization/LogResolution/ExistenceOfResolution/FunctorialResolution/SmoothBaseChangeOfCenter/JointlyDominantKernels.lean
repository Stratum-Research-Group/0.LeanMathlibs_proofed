import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.PullbackSquareKernels
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.JointlyDominantKernels
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

section

variable {X X' Y Y' : Scheme.{u}} {f : X' ⟶ X} {p : Y ⟶ X} {p' : Y' ⟶ X'} {f' : Y' ⟶ Y}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.exists_lift_to_comap_subscheme (sq : IsPullback f' p' p f) (x : X') (ξ : X) (h : f x = ξ)
    (I : (pullback p (X.fromSpecStalk ξ)).IdealSheafData) :
    ∃ u : pullback (pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f' ≫ p')
        (X'.fromSpecStalk x) ⟶ (I.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.pullbackSquareLocalMapOfEq sq x ξ h)).subscheme,
      u ≫ (I.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.pullbackSquareLocalMapOfEq sq x ξ h)).subschemeι ≫ pullback.fst p' (X'.fromSpecStalk x) =
        pullback.fst _ _ ≫ pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ)) f' := by
  set g := I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ) with hg
  set φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.pullbackSquareLocalMapOfEq sq x ξ h with hφ
  set q := pullback.snd g f' ≫ p' with hq
  set F := pullback.fst q (X'.fromSpecStalk x)
  set S := pullback.snd q (X'.fromSpecStalk x)
  have hB : (F ≫ pullback.snd g f') ≫ p' = S ≫ X'.fromSpecStalk x :=
    (Category.assoc _ _ _).trans pullback.condition
  set B := pullback.lift (F ≫ pullback.snd g f') S hB
  set A := F ≫ pullback.fst g f'
  have hBf : B ≫ pullback.fst p' (X'.fromSpecStalk x) = F ≫ pullback.snd g f' :=
    pullback.lift_fst _ _ _
  have hfst : B ≫ φ ≫ pullback.fst p (X.fromSpecStalk ξ) =
      A ≫ I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ) := by
    rw [hφ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.pullbackSquareLocalMapOfEq_fst, ← Category.assoc, hBf, Category.assoc, ← pullback.condition]
    simp only [A, g, Category.assoc]
  have cond : B ≫ φ = A ≫ I.subschemeι := by
    apply pullback.hom_ext
    · simpa only [Category.assoc] using hfst
    · rw [← cancel_mono (X.fromSpecStalk ξ)]
      simp only [Category.assoc]
      rw [← pullback.condition]
      simpa only [Category.assoc] using congrArg (· ≫ p) hfst
  refine ⟨pullback.lift B A cond ≫ (I.comapIso φ).inv, ?_⟩
  rw [Category.assoc, Scheme.IdealSheafData.comapIso_inv_subschemeι_assoc,
    pullback.lift_fst_assoc, hBf]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.localKernelInfLe_of_jointlyDominant (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JointlyDominantOverFiberGenericPoints.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.LocalKernelInfLe.{u} := by
  intro X X' Y Y' f _ _ p _ _ p' f' sq ξ I hI ι x hx hcov
  set g := I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ) with hg
  set T := I.subschemeι ≫ pullback.snd p (X.fromSpecStalk ξ) with hTdef
  have e : g ≫ p = T ≫ X.fromSpecStalk ξ := by
    simp only [g, T, Category.assoc, pullback.condition]
  have sqP : IsPullback (pullback.fst g f') (pullback.snd g f' ≫ p') (T ≫ X.fromSpecStalk ξ) f :=
    e ▸ (IsPullback.of_hasPullback g f').paste_vert sq
  have hT : ∀ z, T z = IsLocalRing.closedPoint (X.presheaf.stalk ξ) := by
    intro z
    have hz : I.subschemeι z ∈ (I.support : Set _) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨z, rfl⟩
    have := hI hz
    rw [hTdef, Scheme.Hom.comp_apply]
    exact this
  have hbot := hA X X' I.subscheme (pullback g f') f ξ T (pullback.fst g f')
    (pullback.snd g f' ≫ p') sqP hT ι x hx hcov
  rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le, ← hbot]
  refine le_iInf fun i => ?_
  rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le,
    ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.le_map_iff_comap_le,
    Scheme.IdealSheafData.map_bot]
  obtain ⟨u, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.exists_lift_to_comap_subscheme sq (x i) ξ (hx i) I
  refine (iInf_le _ i).trans ?_
  rw [← hu]
  exact Scheme.Hom.le_ker_comp _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.JointlyDominantKernels
