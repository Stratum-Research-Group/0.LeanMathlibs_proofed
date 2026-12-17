import Mathlib
import Foliation.EquivariantResolution.LiftIsoFamilies

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

variable {k : Type u} [Field k]

section ConcatFam

variable {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (s : BlowupData X)
  (t : BlowupData (s.obj s.length))
  (θs : ∀ i : ℕ, SchemeDerivation k (s.obj i) (BlowupData.proj s i ≫ p))
  (θt : ∀ j : ℕ, SchemeDerivation k (t.obj j) (BlowupData.proj t j ≫ BlowupData.proj s s.length ≫ p))

theorem blowupDataProj_concat_comp_of_le_length {i : ℕ} (h : i ≤ s.length) :
    BlowupData.proj (s.concat t) i ≫ p =
      (eqToIso (BlowupData.concat_obj_le s t h)).hom ≫ (BlowupData.proj s i ≫ p) := by
  rw [BlowupData.concat_proj_le s t h, eqToIso.hom, Category.assoc]

theorem blowupDataProj_concat_comp_of_length_lt {i : ℕ} (h : s.length < i) :
    BlowupData.proj (s.concat t) i ≫ p =
      (eqToIso (BlowupData.concat_obj_gt s t h)).hom ≫
        (BlowupData.proj t (i - s.length) ≫ BlowupData.proj s s.length ≫ p) := by
  rw [BlowupData.concat_proj_gt s t h, eqToIso.hom]
  simp only [Category.assoc]

noncomputable def concatLiftFamily (i : ℕ) :
    SchemeDerivation k ((s.concat t).obj i) (BlowupData.proj (s.concat t) i ≫ p) :=
  if h : i ≤ s.length then
    liftAlongIso (eqToIso (BlowupData.concat_obj_le s t h)) (blowupDataProj_concat_comp_of_le_length p s t h) (θs i)
  else
    liftAlongIso (eqToIso (BlowupData.concat_obj_gt s t (not_le.1 h))) (blowupDataProj_concat_comp_of_length_lt p s t (not_le.1 h))
      (θt (i - s.length))

theorem concatLiftFamily_of_le_length {i : ℕ} (h : i ≤ s.length) :
    concatLiftFamily p s t θs θt i =
      liftAlongIso (eqToIso (BlowupData.concat_obj_le s t h)) (blowupDataProj_concat_comp_of_le_length p s t h) (θs i) :=
  dif_pos h

theorem concatLiftFamily_of_length_lt {i : ℕ} (h : s.length < i) :
    concatLiftFamily p s t θs θt i =
      liftAlongIso (eqToIso (BlowupData.concat_obj_gt s t h)) (blowupDataProj_concat_comp_of_length_lt p s t h) (θt (i - s.length)) :=
  dif_neg (not_le.2 h)

theorem concatLiftFamily_isLift_of_le_length {i : ℕ} (h : i ≤ s.length) :
    (concatLiftFamily p s t θs θt i).IsLift (eqToHom (BlowupData.concat_obj_le s t h)) (θs i) := by
  rw [concatLiftFamily_of_le_length p s t θs θt h]
  exact liftAlongIso_isLift (eqToIso (BlowupData.concat_obj_le s t h)) (blowupDataProj_concat_comp_of_le_length p s t h) (θs i)

theorem isLift_concatLiftFamily_of_le_length {i : ℕ} (h : i ≤ s.length) :
    (θs i).IsLift (eqToHom (BlowupData.concat_obj_le s t h).symm) (concatLiftFamily p s t θs θt i) := by
  rw [concatLiftFamily_of_le_length p s t θs θt h]
  exact isLift_inv_liftAlongIso (eqToIso (BlowupData.concat_obj_le s t h)) (blowupDataProj_concat_comp_of_le_length p s t h) (θs i)

theorem concatLiftFamily_isLift_of_length_lt {i : ℕ} (h : s.length < i) :
    (concatLiftFamily p s t θs θt i).IsLift (eqToHom (BlowupData.concat_obj_gt s t h)) (θt (i - s.length)) := by
  rw [concatLiftFamily_of_length_lt p s t θs θt h]
  exact liftAlongIso_isLift (eqToIso (BlowupData.concat_obj_gt s t h)) (blowupDataProj_concat_comp_of_length_lt p s t h) (θt (i - s.length))

end ConcatFam

theorem liftsAlongConcat : LiftsAlongConcat.{u} := by
  intro k _ X p s t θ θs h0 hst ht
  rw [liftsAlongBlowupSeq_toSeq_iff] at ht ⊢
  obtain ⟨θt, ht0, htst⟩ := ht
  refine ⟨concatLiftFamily p s t θs θt, ?_, ?_⟩
  · have a := concatLiftFamily_isLift_of_le_length p s t θs θt (Nat.zero_le s.length)
    rw [BlowupData.concat_isoZero_hom]
    exact isLift_comp_of_isLift a h0
  · intro i hi
    have hi' : i < s.length + t.length := hi
    rcases lt_trichotomy i s.length with h | h | h
    · have a0 := concatLiftFamily_isLift_of_le_length p s t θs θt (le_of_lt h)
      have a1 := concatLiftFamily_isLift_of_le_length p s t θs θt (h : i + 1 ≤ s.length)
      have b0 := isLift_concatLiftFamily_of_le_length p s t θs θt (le_of_lt h)
      rw [BlowupData.concat_center_lt s t h, BlowupData.concat_map_lt s t h]
      obtain ⟨hc, hl⟩ := hst i h
      exact ⟨preserves_comap_of_isLift a0 hc, isLift_comp_of_isLift a1 (isLift_comp_of_isLift hl b0)⟩
    · subst h
      have htpos : 0 < t.length := by omega
      have b0 := isLift_concatLiftFamily_of_le_length p s t θs θt (le_refl s.length)
      have a0 := concatLiftFamily_isLift_of_le_length p s t θs θt (le_refl s.length)
      have a1 := concatLiftFamily_isLift_of_length_lt p s t θs θt (Nat.lt_succ_self s.length)
      rw [BlowupData.concat_center_junction, BlowupData.concat_map_junction]
      obtain ⟨hc0, hl0⟩ := htst 0 htpos
      refine ⟨?_, ?_⟩
      · exact preserves_comap_of_isLift a0
          (preserves_comap_of_isLift (isLift_iso_inv t.isoZero (θt 0) (θs s.length) ht0) hc0)
      · have hh : s.length + 1 - s.length = 1 := by omega
        have a12 := isLift_comp_of_isLift a1 (isLift_eqToHom_family θt hh)
        rw [eqToHom_trans] at a12
        exact isLift_comp_of_isLift a12 (isLift_comp_of_isLift hl0 (isLift_comp_of_isLift ht0 b0))
    · have hj : i - s.length < t.length := by omega
      have a0 := concatLiftFamily_isLift_of_length_lt p s t θs θt h
      have a1 := concatLiftFamily_isLift_of_length_lt p s t θs θt (Nat.lt_succ_of_lt h)
      have b0 := isLift_iso_inv (eqToIso (BlowupData.concat_obj_gt s t h)) _ _ a0
      rw [BlowupData.concat_center_gt s t h, BlowupData.concat_map_gt s t h]
      obtain ⟨hc, hl⟩ := htst (i - s.length) hj
      refine ⟨preserves_comap_of_isLift a0 hc, ?_⟩
      have hh : i + 1 - s.length = i - s.length + 1 := by omega
      have a12 := isLift_comp_of_isLift a1 (isLift_eqToHom_family θt hh)
      rw [eqToHom_trans] at a12
      exact isLift_comp_of_isLift a12 (isLift_comp_of_isLift hl b0)

end Foliation.EquivariantResolution
