import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.GenericSingularPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.AgreementCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.CoordinateConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.CommonCoordinatesAgreement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.restrictToOpen (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (U : Y.X.Opens) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u} where
  X := U
  s := U.ι ≫ Y.s
  reduced := by have := Y.reduced; infer_instance
  separated := by have := Y.separated; infer_instance
  lft := by have := Y.lft; infer_instance
  qc := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isNoetherian_intVariety Y
    have := Y.qc
    have : QuasiCompact U.ι := inferInstance
    infer_instance

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.comap_comp_comap_eq_of_comm {A B X1 X Xv : Scheme.{u}} (K : Xv.IdealSheafData) (m : X ⟶ Xv) (f1 : A ⟶ X1)
    (e : X1 ⟶ X) (f2 : B ⟶ X) (φ : A ⟶ B) (h : φ ≫ f2 = f1 ≫ e) :
    (K.comap (e ≫ m)).comap f1 = ((K.comap m).comap f2).comap φ := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, ← Category.assoc, ← h, Category.assoc]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.comap_comap_eq_of_comp_eq {A B X1 X Xv : Scheme.{u}} (K : Xv.IdealSheafData) (m : X ⟶ Xv) (f : A ⟶ X)
    (e : X1 ⟶ X) (f2 : B ⟶ X1) (φ : A ⟶ B) (h : φ ≫ f2 ≫ e = f) :
    (K.comap m).comap f = ((K.comap (e ≫ m)).comap f2).comap φ := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, ← h]
  simp only [Category.assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.smoothPullbacksAgree_of_commonCoordinates (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.ExistsCommonEtaleCoordinates.{u}) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.SmoothPullbacksAgreeWithCommonCoordinates.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.SmoothPullbacksAgree.{u} := by
  intro p _ V Y Xv Xy P Py a b ma mb hP hsa hsb sqa sqb K ξ hp hK y hay hby hmaxa hmaxb H
  obtain ⟨U, hyU, n, β, hea, heb⟩ := hE V Y a b hsa hsb ξ y hay hby hmaxa hmaxb
  let W := Py ⁻¹ᵁ U
  have rsq : IsPullback W.ι (Py ∣_ U) Py U.ι := (isPullback_morphismRestrict Py U).flip
  have sqaU : IsPullback (W.ι ≫ ma) (Py ∣_ U) P (U.ι ≫ a) := rsq.paste_horiz sqa
  have sqbU : IsPullback (W.ι ≫ mb) (Py ∣_ U) P (U.ι ≫ b) := rsq.paste_horiz sqb
  let yU : U.toScheme := ⟨y, hyU⟩
  have hmax : ∀ c : Y.X ⟶ V.X, (∀ z : Y.X, c z = ξ → z ⤳ y → z = y) →
      ∀ z : U.toScheme, (U.ι ≫ c) z = ξ → z ⤳ yU → z = yU := by
    intro c hc z hz hzy
    apply Subtype.ext
    exact hc z.1 hz (hzy.map U.ι.continuous)
  have h := hA p V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.restrictToOpen Y U) Xv W P (Py ∣_ U) (U.ι ≫ a) (U.ι ≫ b) (W.ι ≫ ma) (W.ι ≫ mb) hP
    (MorphismProperty.comp_mem (W := @Smooth) _ _ (inferInstanceAs (Smooth U.ι)) hsa)
    (MorphismProperty.comp_mem (W := @Smooth) _ _ (inferInstanceAs (Smooth U.ι)) hsb) sqaU sqbU ⟨n, β, hea, heb⟩ K ξ hp hK yU
    hay hby (hmax a hmaxa) (hmax b hmaxb) ?_
  · have hyy : U.ι yU = y := rfl
    rw [← hyy]
    have hfs : Spec.map (U.ι.stalkMap yU) ≫ Y.X.fromSpecStalk (U.ι yU) = U.toScheme.fromSpecStalk yU ≫ U.ι :=
      Scheme.SpecMap_stalkMap_fromSpecStalk U.ι
    let e := inv (Spec.map (U.ι.stalkMap yU))
    have hY : Y.X.fromSpecStalk (U.ι yU) = e ≫ U.toScheme.fromSpecStalk yU ≫ U.ι := by
      rw [← hfs, IsIso.inv_hom_id_assoc]
    let g1 := (isPullback_morphismRestrict Py U).lift
      (pullback.snd Py (Y.X.fromSpecStalk (U.ι yU)) ≫ e ≫ U.toScheme.fromSpecStalk yU)
      (pullback.fst Py (Y.X.fromSpecStalk (U.ι yU))) (by
        rw [pullback.condition, hY]
        simp only [Category.assoc])
    let φ : pullback Py (Y.X.fromSpecStalk (U.ι yU)) ⟶ pullback (Py ∣_ U) (U.toScheme.fromSpecStalk yU) :=
      pullback.lift g1 (pullback.snd _ _ ≫ e) (by
        rw [(isPullback_morphismRestrict Py U).lift_fst]
        simp only [Category.assoc])
    have hφ1 : φ ≫ pullback.fst _ _ = g1 := pullback.lift_fst _ _ _
    have hφ : φ ≫ pullback.fst _ _ ≫ W.ι = pullback.fst Py (Y.X.fromSpecStalk (U.ι yU)) := by
      rw [← Category.assoc, hφ1]
      exact (isPullback_morphismRestrict Py U).lift_snd _ _ _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.comap_comap_eq_of_comp_eq K ma _ W.ι _ φ hφ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.comap_comap_eq_of_comp_eq K mb _ W.ι _ φ hφ, h]
  · intro Y' ι hea' heb' y' hay' hby' hmax'
    have H1 := H Y' (ι ≫ U.ι) (by rw [Category.assoc]; exact hea') (by rw [Category.assoc]; exact heb') y'
      hay' hby' hmax'
    let s := Y'.X.fromSpecStalk y'
    let φ : pullback (Py ∣_ U) (s ≫ ι) ⟶ pullback Py (s ≫ ι ≫ U.ι) :=
      pullback.map _ _ _ _ W.ι (𝟙 _) U.ι (morphismRestrict_ι Py U) (by simp)
    have hφ : φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ W.ι := pullback.lift_fst _ _ _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.comap_comp_comap_eq_of_comm K ma _ W.ι _ φ hφ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.comap_comp_comap_eq_of_comm K mb _ W.ι _ φ hφ]
    exact congrArg (fun I => I.comap φ) H1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.CommonCoordinatesAgreement
