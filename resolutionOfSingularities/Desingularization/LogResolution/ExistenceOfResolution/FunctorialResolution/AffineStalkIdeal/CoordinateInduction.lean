import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.PullbackComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.SliceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.CoordinateConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.CoordinateInduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.smoothPullbacksAgreeWithCoordinates_zero : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.SmoothPullbacksAgreeWithCoordinates.{u} 0 := by
  intro p _ V Y Xv Xy P Py a b ma mb hP ha hb hpa hpb β hca hcb K ξ hξ hK y hay hby hmxa hmxb H
  have := hca
  have := hcb
  have hea : Etale a := by
    rw [← AffineSpace.homOfVector_over a β]; infer_instance
  have heb : Etale b := by
    rw [← AffineSpace.homOfVector_over b β]; infer_instance
  have := H Y (𝟙 Y.X) (by simpa using hea) (by simpa using heb) y (by simpa using hay)
    (by simpa using hby) (by simpa using hmxa)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.comap_pullbackFst_eq_of_comp Py _ _ (𝟙 _) _ _ (by simp) this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.smoothPullbacksAgreeWithCoordinates_succ (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.IdealEqualityLiftsFromSlices.{u}) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.ExistsCoordinateReducingSlice.{u}) (m : ℕ) (ih : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.SmoothPullbacksAgreeWithCoordinates.{u} m) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.SmoothPullbacksAgreeWithCoordinates.{u} (m + 1) := by
  intro p _ V Y Xv Xy P Py a b ma mb hP ha hb hpa hpb β hca hcb K ξ hξ hK y hay hby hmxa hmxb H
  obtain ⟨W, hWf, hW⟩ := hN V Y Xv Xy P Py a ma hP hpa (K.comap ma) (K.comap mb)
  obtain ⟨f, Y1, ι, β1, y1, hsa, hsb, hea, heb, ha1, hb1, hmx1a, hmx1b, hsp, hfW, hsurj, hker⟩ :=
    hS p V Y a b ha hb m β hca hcb ξ hξ y hay hby hmxa hmxb W hWf
  have hpa1 : IsPullback (pullback.fst Py ι ≫ ma) (pullback.snd Py ι) P (ι ≫ a) :=
    (IsPullback.of_hasPullback Py ι).paste_horiz hpa
  have hpb1 : IsPullback (pullback.fst Py ι ≫ mb) (pullback.snd Py ι) P (ι ≫ b) :=
    (IsPullback.of_hasPullback Py ι).paste_horiz hpb
  have hE1 := ih p V Y1 Xv (pullback Py ι) P (pullback.snd Py ι) (ι ≫ a) (ι ≫ b)
    (pullback.fst Py ι ≫ ma) (pullback.fst Py ι ≫ mb) hP hsa hsb hpa1 hpb1 β1 hea heb K ξ hξ hK y1
    (by simpa using ha1) (by simpa using hb1) (by simpa using hmx1a) (by simpa using hmx1b) (by
      intro Y'' ι' he1 he2 y'' h1 h2 h3
      rw [Scheme.IdealSheafData.comap_comp K (pullback.fst Py ι) ma,
        Scheme.IdealSheafData.comap_comp K (pullback.fst Py ι) mb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.comap_pullbackFst_pullbackSnd_eq_iff]
      have := H Y'' (ι' ≫ ι) (by simpa [Category.assoc] using he1) (by simpa [Category.assoc] using he2)
        y'' (by simpa using h1) (by simpa using h2) (by simpa using h3)
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.comap_pullbackFst_eq_of_comp Py _ _ (𝟙 _) _ _ (by simp) this)
  rw [Scheme.IdealSheafData.comap_comp K (pullback.fst Py ι) ma,
    Scheme.IdealSheafData.comap_comp K (pullback.fst Py ι) mb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.comap_pullbackFst_pullbackSnd_eq_iff] at hE1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.comap_fromSpecStalk_eq_of_specializes Py _ _ hsp (hW f Y1.X ι y1 hfW hsurj hker hE1)

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.smoothPullbacksAgreeWithCommonCoordinates_of_slices (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.IdealEqualityLiftsFromSlices.{u}) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.ExistsCoordinateReducingSlice.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.SmoothPullbacksAgreeWithCommonCoordinates.{u} := by
  have hall : ∀ n, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.SmoothPullbacksAgreeWithCoordinates.{u} n := by
    intro n
    induction n with
    | zero => exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.smoothPullbacksAgreeWithCoordinates_zero
    | succ m ih => exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.smoothPullbacksAgreeWithCoordinates_succ hN hS m ih
  intro p _ V Y Xv Xy P Py a b ma mb hP ha hb hpa hpb hβ K ξ hξ hK y hay hby hmxa hmxb H
  obtain ⟨n, β, hca, hcb⟩ := hβ
  exact hall n p V Y Xv Xy P Py a b ma mb hP ha hb hpa hpb β hca hcb K ξ hξ hK y hay hby hmxa hmxb H

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.CoordinateInduction
