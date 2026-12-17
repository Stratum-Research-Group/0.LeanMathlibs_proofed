import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace BoundarySupportPreimage

theorem mem_boundarySupport_iff {X : Scheme.{u}} {ι : Type} (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) (x : X) :
    x ∈ boundarySupport M Ex ↔ (∃ i, x ∈ ((M i).support : Set X)) ∨ ∃ D ∈ Ex, x ∈ (D.support : Set X) := by
  unfold boundarySupport
  simp only [Set.mem_union, Set.mem_iUnion]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    exact ⟨Ex.get j, List.get_mem _ _, hj⟩
  · rintro ⟨D, hD, hx⟩
    obtain ⟨j, rfl⟩ := List.get_of_mem hD
    exact ⟨j, hx⟩

theorem mem_support_comap_iff {X' X : Scheme.{u}} (f : X' ⟶ X) (I : X.IdealSheafData) (x' : X') :
    x' ∈ ((I.comap f).support : Set X') ↔ f.base x' ∈ (I.support : Set X) := by
  rw [Scheme.IdealSheafData.support_comap]
  rfl

theorem map_mem_support_of_isPrincipalTransform {X' X : Scheme.{u}} {f : X' ⟶ X} {C H : X.IdealSheafData} {H' : X'.IdealSheafData} (h : IsPrincipalTransform f C H H')
    {x' : X'} (hx : x' ∈ (H'.support : Set X')) : f.base x' ∈ (H.support : Set X) := by
  rw [← mem_support_comap_iff]
  refine (ElkikReduction.memSupportIffStalkIdealNeTop X' _ x').mpr fun htop => (ElkikReduction.memSupportIffStalkIdealNeTop X' H' x').mp hx ?_
  have h1 := h x'
  rw [htop] at h1
  exact top_le_iff.mp (h1.le.trans Ideal.mul_le_right)

theorem mem_support_or_map_mem_center_of_isPrincipalTransform {X' X : Scheme.{u}} {f : X' ⟶ X} {C H : X.IdealSheafData} {H' : X'.IdealSheafData} (h : IsPrincipalTransform f C H H')
    {x' : X'} (hx : f.base x' ∈ (H.support : Set X)) :
    x' ∈ (H'.support : Set X') ∨ f.base x' ∈ (C.support : Set X) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hH' : stalkIdeal H' x' = ⊤ := by
    by_contra hne
    exact h1 ((ElkikReduction.memSupportIffStalkIdealNeTop X' H' x').mpr hne)
  have hC : stalkIdeal (C.comap f) x' = ⊤ := by
    by_contra hne
    exact h2 ((mem_support_comap_iff f C x').mp ((ElkikReduction.memSupportIffStalkIdealNeTop X' _ x').mpr hne))
  refine (ElkikReduction.memSupportIffStalkIdealNeTop X' _ x').mp ((mem_support_comap_iff f H x').mpr hx) ?_
  rw [h x', hH', hC]
  simp

theorem exists_related_of_mem_right {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') :
    ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | @cons a b l l' hab _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨a, List.mem_cons_self, hab⟩
    · obtain ⟨d, hd, hR⟩ := ih c hc
      exact ⟨d, List.mem_cons_of_mem _ hd, hR⟩

theorem exists_related_of_mem_left {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') :
    ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | @cons a b l l' hab _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨b, List.mem_cons_self, hab⟩
    · obtain ⟨d, hd, hR⟩ := ih c hc
      exact ⟨d, List.mem_cons_of_mem _ hd, hR⟩

theorem boundarySupport_append_comap_eq_preimage_union {X' X : Scheme.{u}} {ι : Type} (f : X' ⟶ X) (C : X.IdealSheafData) (M : ι → X.IdealSheafData)
    (M' : ι → X'.IdealSheafData) (Ex : List X.IdealSheafData) (Ex' : List X'.IdealSheafData)
    (hM : ∀ i, IsPrincipalTransform f C (M i) (M' i)) (hE : List.Forall₂ (IsPrincipalTransform f C) Ex Ex') :
    boundarySupport M' (Ex' ++ [C.comap f]) = f.base ⁻¹' (boundarySupport M Ex ∪ (C.support : Set X)) := by
  ext x'
  rw [Set.mem_preimage, Set.mem_union, mem_boundarySupport_iff, mem_boundarySupport_iff]
  constructor
  · rintro (⟨i, hi⟩ | ⟨D', hD', hx⟩)
    · exact Or.inl (Or.inl ⟨i, map_mem_support_of_isPrincipalTransform (hM i) hi⟩)
    · rcases List.mem_append.mp hD' with hD' | hD'
      · obtain ⟨D, hD, hR⟩ := exists_related_of_mem_right hE D' hD'
        exact Or.inl (Or.inr ⟨D, hD, map_mem_support_of_isPrincipalTransform hR hx⟩)
      · rw [List.mem_singleton] at hD'
        subst hD'
        exact Or.inr ((mem_support_comap_iff f C x').mp hx)
  · have hlast : f.base x' ∈ (C.support : Set X) →
        ∃ D ∈ Ex' ++ [C.comap f], x' ∈ (D.support : Set X') := fun hx =>
      ⟨C.comap f, List.mem_append_right _ (List.mem_singleton.mpr rfl), (mem_support_comap_iff f C x').mpr hx⟩
    rintro ((⟨i, hi⟩ | ⟨D, hD, hx⟩) | hx)
    · rcases mem_support_or_map_mem_center_of_isPrincipalTransform (hM i) hi with h | h
      · exact Or.inl ⟨i, h⟩
      · exact Or.inr (hlast h)
    · obtain ⟨D', hD', hR⟩ := exists_related_of_mem_left hE D hD
      rcases mem_support_or_map_mem_center_of_isPrincipalTransform hR hx with h | h
      · exact Or.inr ⟨D', List.mem_append_left _ hD', h⟩
      · exact Or.inr (hlast h)
    · exact Or.inr (hlast hx)

theorem boundarySupport_eq_preimage_of_isReachableByAdmissibleBlowups {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z S : Set X) (hZ : Z ⊆ S) {ι : Type}
    (s t : BlowupSequenceState X ι) (hs : boundarySupport s.M s.Ex = s.π.base ⁻¹' S) (h : IsReachableByAdmissibleBlowups p Z s t) : boundarySupport t.M t.Ex = t.π.base ⁻¹' S := by
  induction h with
  | refl => exact hs
  | @tail b c _ hbc ih =>
    obtain ⟨C, f, -, -, hC, hπ, hM, Ex', hE, hEx⟩ := hbc
    rw [hEx, boundarySupport_append_comap_eq_preimage_union f C b.M c.M b.Ex Ex' hM hE, ih, hπ,
      Set.union_eq_left.mpr (hC.trans (Set.preimage_mono hZ))]
    ext x
    simp

end BoundarySupportPreimage

theorem supportTransform_eq_preimage : SupportTransformEqPreimage.{u} := by
  intro k _ _ X p _ _ _ Z ι M Ex t ht hZ
  refine BoundarySupportPreimage.boundarySupport_eq_preimage_of_isReachableByAdmissibleBlowups p Z (boundarySupport M Ex) hZ (BlowupSequenceState.initial M Ex) t ?_ ht
  simp only [BlowupSequenceState.initial, Scheme.Hom.id_base]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
