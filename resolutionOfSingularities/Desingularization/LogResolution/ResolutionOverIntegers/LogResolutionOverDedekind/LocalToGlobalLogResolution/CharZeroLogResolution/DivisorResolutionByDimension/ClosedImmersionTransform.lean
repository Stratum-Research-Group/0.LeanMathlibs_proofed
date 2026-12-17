import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.SncAtIsoStalkMap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkMapKernel
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrictTransformCharts.BlowupClosedSubscheme
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace ClosedSubschemeStrictTransform

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem ker_stalkMap_eq_stalkIdeal_ker {S W : Scheme.{u}} (j : S ⟶ W) [IsClosedImmersion j] (y : S) :
    RingHom.ker (j.stalkMap y).hom = stalkIdeal j.ker (j.base y) := by
  obtain ⟨U, hU⟩ := W.exists_affineOpens_mem (j.base y)
  have hW : IsAffineOpen (j ⁻¹ᵁ U.1) := U.2.preimage j
  have hs : Function.Surjective (j.appLE U.1 (j ⁻¹ᵁ U.1) le_rfl) := by
    rw [← Scheme.Hom.app_eq_appLE]; exact j.app_surjective U.1 U.2
  rw [Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel.ker_stalkMap_eq_map_germ_ker_appLE j y U.1 U.2 _ hW hU le_rfl hs, ← Scheme.Hom.app_eq_appLE,
    InvertibleIdealPullback.stalkIdeal_eq_map_germ _ _ U hU, Scheme.Hom.ker_apply]

theorem stalkIdeal_mono {W : Scheme.{u}} {A B : W.IdealSheafData} (h : A ≤ B) (x : W) :
    stalkIdeal A x ≤ stalkIdeal B x := by
  obtain ⟨U, hU⟩ := W.exists_affineOpens_mem x
  rw [InvertibleIdealPullback.stalkIdeal_eq_map_germ _ _ U hU, InvertibleIdealPullback.stalkIdeal_eq_map_germ _ _ U hU]
  exact Ideal.map_mono (h U)

theorem stalkIdeal_comap_le_iff {S W : Scheme.{u}} (j : S ⟶ W) [IsClosedImmersion j] (C H : W.IdealSheafData) (hC : j.ker ≤ C)
    (y : S) :
    stalkIdeal (H.comap j) y ≤ stalkIdeal (C.comap j) y ↔
      stalkIdeal H (j.base y) ≤ stalkIdeal C (j.base y) := by
  rw [InvertibleIdealPullback.stalkIdeal_comap, InvertibleIdealPullback.stalkIdeal_comap]
  refine ⟨fun h => ?_, fun h => Ideal.map_mono h⟩
  have hs : Function.Surjective (j.stalkMap y).hom := j.stalkMap_surjective y
  have h1 := Ideal.comap_mono (f := (j.stalkMap y).hom) h
  rw [Ideal.comap_map_of_surjective _ hs, Ideal.comap_map_of_surjective _ hs, ← RingHom.ker_eq_comap_bot,
    ker_stalkMap_eq_stalkIdeal_ker, sup_eq_left.2 (stalkIdeal_mono hC _)] at h1
  exact le_sup_left.trans h1

theorem isPrincipalTransform_comap_of_isClosedImmersion {S S' W W' : Scheme.{u}} (j : S ⟶ W) [IsClosedImmersion j] (j' : S' ⟶ W') (f : W' ⟶ W)
    (ft : S' ⟶ S) (hsq : j' ≫ f = ft ≫ j) (C H : W.IdealSheafData) (hC : j.ker ≤ C) (H' : W'.IdealSheafData)
    (h : IsPrincipalTransform f C H H') :
    IsPrincipalTransform ft (C.comap j) (H.comap j) (H'.comap j') := by
  intro x'
  have e1 : ∀ A : W.IdealSheafData, (A.comap j).comap ft = (A.comap f).comap j' := fun A => by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hsq]
  have hpt : f.base (j'.base x') = j.base (ft.base x') := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hsq]
  have hc : (stalkIdeal H (f.base (j'.base x')) ≤ stalkIdeal C (f.base (j'.base x'))) ↔
      (stalkIdeal (H.comap j) (ft.base x') ≤ stalkIdeal (C.comap j) (ft.base x')) := by
    rw [stalkIdeal_comap_le_iff j C H hC, hpt]
  rw [e1, e1, InvertibleIdealPullback.stalkIdeal_comap, InvertibleIdealPullback.stalkIdeal_comap j' H', h (j'.base x'), Ideal.map_mul]
  congr 1
  by_cases hh : stalkIdeal H (f.base (j'.base x')) ≤ stalkIdeal C (f.base (j'.base x'))
  · rw [if_pos hh, if_pos (hc.1 hh), InvertibleIdealPullback.stalkIdeal_comap j']
  · rw [if_neg hh, if_neg (mt hc.2 hh), Ideal.map_top]

theorem exists_isIso_comp_eq_of_isBlowupAlongIdealSheaf {X Y Y' : Scheme.{u}} {f : Y ⟶ X} {f' : Y' ⟶ X} {I : X.IdealSheafData}
    (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) (h' : Desingularization.Blowup.IsBlowupAlongIdealSheaf f' I) : ∃ b : Y ⟶ Y', IsIso b ∧ b ≫ f' = f := by
  obtain ⟨b, hb, -⟩ := h'.2 Y f h.1
  obtain ⟨a, ha, -⟩ := h.2 Y' f' h'.1
  refine ⟨b, ⟨a, ?_, ?_⟩, hb⟩
  · exact (h.2 Y f h.1).unique (by rw [Category.assoc, ha, hb]) (Category.id_comp f)
  · exact (h'.2 Y' f' h'.1).unique (by rw [Category.assoc, hb, ha]) (Category.id_comp f')

theorem comap_ker_subschemeι_comp_eq {S W : Scheme.{u}} (j : S ⟶ W) [IsClosedImmersion j] (Ct : S.IdealSheafData) :
    ((Ct.subschemeι ≫ j).ker).comap j = Ct :=
  Desingularization.Blowup.comap_ker_subschemeι_comp j Ct

theorem exists_isBlowupAlongIdealSheaf_closedImmersion_comm {S S' W : Scheme.{u}} [IsLocallyNoetherian W] (j : S ⟶ W) [IsClosedImmersion j]
    (Ct : S.IdealSheafData) (ft : S' ⟶ S) (hft : Desingularization.Blowup.IsBlowupAlongIdealSheaf ft Ct) :
    ∃ (W' : Scheme.{u}) (f : W' ⟶ W) (j' : S' ⟶ W'), Desingularization.Blowup.IsBlowupAlongIdealSheaf f (Ct.subschemeι ≫ j).ker ∧
      IsClosedImmersion j' ∧ j' ≫ f = ft ≫ j := by
  obtain ⟨W', f, hf⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf W (Ct.subschemeι ≫ j).ker
  have : IsLocallyNoetherian W' := Desingularization.LogResolution.CharZeroEmbeddedResolution.isLocallyNoetherian_of_isBlowupAlongIdealSheaf f _ hf
  have hψ := Desingularization.LogResolution.CharZeroEmbeddedResolution.isBlowupAlongIdealSheaf_strictTransformLiftOfClosedImmersion j f _ hf
  rw [comap_ker_subschemeι_comp_eq] at hψ
  obtain ⟨b, hb, hbψ⟩ := exists_isIso_comp_eq_of_isBlowupAlongIdealSheaf hft hψ
  refine ⟨W', f, b ≫ (Desingularization.Blowup.strictTransform f (Ct.subschemeι ≫ j).ker j.ker).subschemeι, hf,
    inferInstance, ?_⟩
  rw [Category.assoc, ← Desingularization.LogResolution.CharZeroEmbeddedResolution.strictTransformLiftOfClosedImmersion_comp, ← Category.assoc, hbψ]

theorem smooth_ker_subschemeι_comp {S W B : Scheme.{u}} (j : S ⟶ W) [IsClosedImmersion j] (Ct : S.IdealSheafData) (q : W ⟶ B)
    (h : Smooth (Ct.subschemeι ≫ j ≫ q)) : Smooth ((Ct.subschemeι ≫ j).ker.subschemeι ≫ q) := by
  have e : (Ct.subschemeι ≫ j).ker.subschemeι ≫ q =
      inv (Ct.subschemeι ≫ j).toImage ≫ (Ct.subschemeι ≫ j ≫ q) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (Ct.subschemeι ≫ j).toImage_imageι
  rw [e]
  infer_instance

theorem support_ker_subschemeι_comp_eq_image {S W : Scheme.{u}} (j : S ⟶ W) [IsClosedImmersion j] (Ct : S.IdealSheafData) :
    ((Ct.subschemeι ≫ j).ker.support : Set W) = j.base '' (Ct.support : Set S) := by
  rw [Scheme.Hom.support_ker, (Ct.subschemeι ≫ j).isClosedEmbedding.isClosed_range.closure_eq,
    ← Ct.range_subschemeι, ← Set.range_comp]
  rfl

theorem ker_le_ker_subschemeι_comp {S W : Scheme.{u}} (j : S ⟶ W) (Ct : S.IdealSheafData) :
    j.ker ≤ (Ct.subschemeι ≫ j).ker :=
  Scheme.Hom.le_ker_comp _ _

theorem exists_forall₂_of_forall_exists {α β : Type*} {R : α → β → Prop} (l : List α) (h : ∀ a ∈ l, ∃ b, R a b) :
    ∃ l' : List β, List.Forall₂ R l l' := by
  induction l with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl'⟩ := ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩

theorem map_eq_of_forall₂_map {α β α' β' : Type*} {R : α → β → Prop} {R' : α' → β' → Prop} (g : α → α') (g' : β → β')
    (hR : ∀ a b, R a b → R' (g a) (g' b)) (hu : ∀ a b b', R' a b → R' a b' → b = b') {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ {m : List β'}, List.Forall₂ R' (l.map g) m → l'.map g' = m := by
  induction h with
  | nil => intro m hm; rw [List.map_nil] at hm; cases hm; rfl
  | cons hab _ ih =>
    intro m hm
    rw [List.map_cons] at hm
    cases hm with
    | cons h1 h2 => rw [List.map_cons, hu _ _ _ (hR _ _ hab) h1, ih h2]

end ClosedSubschemeStrictTransform

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
