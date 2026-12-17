import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.RationalExtension

namespace Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement

open Desingularization.SemistableReduction.KnudsenMumfordWaterman

noncomputable def floorVec {r : ℕ} (p : RatVec r) : Fin r → ℤ := fun k => ⌊p k⌋

theorem toRatVec_floorVec {r : ℕ} (p : RatVec r) (hp : IsIntegral p) : toRatVec (floorVec p) = p := by
  funext k
  obtain ⟨z, hz⟩ := hp k
  simp [toRatVec, floorVec, hz]

theorem floorVec_toRatVec {r : ℕ} (v : Fin r → ℤ) : floorVec (toRatVec v) = v := by
  funext k
  simp [toRatVec, floorVec]

theorem image_floorVec_image_toRatVec {r : ℕ} (s : Finset (RatVec r)) (h : ∀ v ∈ s, IsIntegral v) :
    (s.image floorVec).image toRatVec = s := by
  rw [Finset.image_image]
  ext x
  simp only [Finset.mem_image, Function.comp]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [toRatVec_floorVec y (h y hy)]
    exact hy
  · intro hx
    exact ⟨x, hx, toRatVec_floorVec x (h x hx)⟩

theorem image_toRatVec_image_floorVec {r : ℕ} (u : Finset (Fin r → ℤ)) : (u.image toRatVec).image floorVec = u := by
  rw [Finset.image_image]
  simp [Function.comp_def, floorVec_toRatVec]

theorem mem_image_floorVec_iff {r : ℕ} (T : Finset (Finset (RatVec r))) (hI : ∀ s ∈ T, ∀ v ∈ s, IsIntegral v)
    (u : Finset (Fin r → ℤ)) : u ∈ T.image (fun s => s.image floorVec) ↔ u.image toRatVec ∈ T := by
  constructor
  · intro hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hu
    rw [image_floorVec_image_toRatVec s (hI s hs)]
    exact hs
  · intro hu
    exact Finset.mem_image.2 ⟨u.image toRatVec, hu, image_toRatVec_image_floorVec u⟩

theorem mem_of_toRatVec_mem_image {r : ℕ} {u : Finset (Fin r → ℤ)} {v : Fin r → ℤ} (h : toRatVec v ∈ u.image toRatVec) :
    v ∈ u := by
  obtain ⟨y, hy, hyv⟩ := Finset.mem_image.1 h
  exact injective_toRatVec hyv ▸ hy

def castAddHom (r : ℕ) : (Fin r → ℤ) →+ RatVec r := AddMonoidHom.mk' toRatVec toRatVec_add

theorem mem_span_iff_toRatVec_mem_intSpan {r : ℕ} (u : Finset (Fin r → ℤ)) (x : Fin r → ℤ) :
    x ∈ Submodule.span ℤ (u : Set (Fin r → ℤ)) ↔ toRatVec x ∈ intSpan (u.image toRatVec) := by
  rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure, intSpan, Finset.coe_image]
  have h1 : toRatVec '' (u : Set (Fin r → ℤ)) = castAddHom r '' (u : Set (Fin r → ℤ)) := rfl
  rw [h1, ← AddMonoidHom.map_closure]
  exact (AddSubgroup.mem_map_iff_mem (f := castAddHom r) injective_toRatVec).symm

theorem intSpan_le_ratSpan {r : ℕ} (S : Finset (RatVec r)) : intSpan S ≤ (ratSpan S).toAddSubgroup :=
  AddSubgroup.closure_le _ |>.2 Submodule.subset_span

theorem toRatVec_mem_ratSpan_of_smul_mem_span {r : ℕ} (u : Finset (Fin r → ℤ)) (x : Fin r → ℤ) (a : ℤ) (ha : a ≠ 0)
    (h : a • x ∈ Submodule.span ℤ (u : Set (Fin r → ℤ))) : toRatVec x ∈ ratSpan (u.image toRatVec) := by
  rw [mem_span_iff_toRatVec_mem_intSpan, toRatVec_int_smul] at h
  have h2 : (a : ℚ) • toRatVec x ∈ ratSpan (u.image toRatVec) := intSpan_le_ratSpan _ h
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have h3 := Submodule.smul_mem _ ((a : ℚ)⁻¹) h2
  rwa [inv_smul_smul₀ ha'] at h3

theorem linearIndependent_int_of_isLinearIndep {r : ℕ} (u : Finset (Fin r → ℤ)) (h : IsLinearIndep (u.image toRatVec)) :
    LinearIndependent ℤ (fun v : u => (v : Fin r → ℤ)) := by
  have hli : LinearIndependent ℚ (fun x : ((u.image toRatVec : Finset (RatVec r)) : Set (RatVec r)) => (x : RatVec r)) := h
  let f : u → ((u.image toRatVec : Finset (RatVec r)) : Set (RatVec r)) :=
    fun v => ⟨toRatVec v.1, Finset.mem_coe.2 (Finset.mem_image_of_mem _ v.2)⟩
  have hf : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (injective_toRatVec (congrArg Subtype.val hab))
  have h1 : LinearIndependent ℚ (fun v : u => toRatVec (v : Fin r → ℤ)) := hli.comp f hf
  have h2 : LinearIndependent ℤ (fun v : u => toRatVec (v : Fin r → ℤ)) := h1.restrict_scalars' ℤ
  exact LinearIndependent.of_comp (castAddHom r).toIntLinearMap h2

noncomputable def restrictInt {r : ℕ} (m : LinearForm r) (h : ∀ p, IsIntegral p → ∃ k : ℤ, m p = k) : (Fin r → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun x => ⌊m (toRatVec x)⌋) (by
    intro x y
    obtain ⟨k1, hk1⟩ := h _ (isIntegral_toRatVec x)
    obtain ⟨k2, hk2⟩ := h _ (isIntegral_toRatVec y)
    show ⌊m (toRatVec (x + y))⌋ = ⌊m (toRatVec x)⌋ + ⌊m (toRatVec y)⌋
    rw [toRatVec_add, map_add, hk1, hk2, ← Int.cast_add, Int.floor_intCast, Int.floor_intCast,
      Int.floor_intCast])

theorem restrictInt_apply {r : ℕ} (m : LinearForm r) (h : ∀ p, IsIntegral p → ∃ k : ℤ, m p = k) (x : Fin r → ℤ) :
    ((restrictInt m h x : ℤ) : ℚ) = m (toRatVec x) := by
  obtain ⟨k, hk⟩ := h _ (isIntegral_toRatVec x)
  simp [restrictInt, hk]

theorem image_map_image_toRatVec {r r' : ℕ} (f : (Fin r → ℤ) →+ (Fin r' → ℤ)) (u : Finset (Fin r → ℤ)) :
    (u.image f).image toRatVec = (u.image toRatVec).image (ratExtendMap f) := by
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext v
  exact (ratExtendMap_toRatVec f v).symm

theorem mem_image_finiteCone_of_mem_finiteCone_image {r r' : ℕ} (F : RatVec r →ₗ[ℚ] RatVec r') (hF : Function.Injective F) (S : Finset (RatVec r))
    (x : RatVec r') (hx : x ∈ finiteCone (S.image F)) : x ∈ F '' finiteCone S := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨∑ v ∈ S, a (F v) • v, ⟨fun v => a (F v), fun v => ha _, rfl⟩, ?_⟩
  rw [map_sum, Finset.sum_image fun v _ w _ h => hF h]
  simp only [map_smul]

theorem mem_image_finiteCone_of_mem_rationalCone {r r' : ℕ} (f : (Fin r → ℤ) →+ (Fin r' → ℤ)) (hf : Function.Injective f)
    (W : Finset (Fin r → ℤ)) (x : RatVec r') (hx : x ∈ rationalCone (W.image f)) :
    x ∈ ratExtendMap f '' finiteCone (W.image toRatVec) := by
  rw [← finiteCone_image_toRatVec, image_map_image_toRatVec] at hx
  exact mem_image_finiteCone_of_mem_finiteCone_image (ratExtendMap f) (ratExtendMap_injective f hf) _ x hx

end Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Desingularization.SemistableReduction.KnudsenMumfordWaterman

theorem existsIntegralTriangulationOfRational : ExistsIntegralTriangulationOfRational := by
  intro n r V ℓ le g hC hQ
  obtain ⟨c, T, w, hc, hdown, hmem, hind, hcov, hint, hf1, hf2, hw, hm⟩ := hQ
  have hI : ∀ i, ∀ s ∈ T i, ∀ v ∈ s, IsIntegral v := fun i s hs v hv => (hmem i s hs v hv).1
  have memT : ∀ i (u : Finset (Fin (r i) → ℤ)),
      u ∈ (T i).image (fun s => s.image ConeRefinement.floorVec) ↔ u.image toRatVec ∈ T i := fun i u => ConeRefinement.mem_image_floorVec_iff _ (hI i) u
  refine ⟨c, fun i => (T i).image (fun s => s.image ConeRefinement.floorVec), fun i v => w i (toRatVec v), hc,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu t ht
      exact (memT i t).2 (hdown i _ ((memT i u).1 hu) _ (Finset.image_subset_image ht))
    · intro u hu
      have hu' := (memT i u).1 hu
      refine ⟨fun v hv => ?_, fun v hv => ?_, ?_, ?_⟩
      · have h := (hmem i _ hu' (toRatVec v) (Finset.mem_image_of_mem _ hv)).2.1
        rw [← finiteCone_image_toRatVec]
        exact h
      · have h := (hmem i _ hu' (toRatVec v) (Finset.mem_image_of_mem _ hv)).2.2
        change ratExtendForm (ℓ i) (toRatVec v) = (c : ℚ) at h
        rw [ratExtendForm_toRatVec] at h
        exact_mod_cast h
      · exact ConeRefinement.linearIndependent_int_of_isLinearIndep u (hind i _ hu').1
      · intro x a hdvd ha hax
        rw [ConeRefinement.mem_span_iff_toRatVec_mem_intSpan]
        obtain ⟨k, hk⟩ := hdvd
        refine (hind i _ hu').2 (toRatVec x) ⟨isIntegral_toRatVec x, k, ?_⟩ (ConeRefinement.toRatVec_mem_ratSpan_of_smul_mem_span u x a ha hax)
        change ratExtendForm (ℓ i) (toRatVec x) = _
        rw [ratExtendForm_toRatVec, hk]
        push_cast
        ring
    · intro x hx
      rw [← finiteCone_image_toRatVec] at hx
      obtain ⟨s, hs, hxs⟩ := hcov i x hx
      refine ⟨s.image ConeRefinement.floorVec, Finset.mem_image_of_mem _ hs, ?_⟩
      rw [← finiteCone_image_toRatVec, ConeRefinement.image_floorVec_image_toRatVec s (hI i s hs)]
      exact hxs
    · intro s hs t ht
      rw [← finiteCone_image_toRatVec, ← finiteCone_image_toRatVec, ← finiteCone_image_toRatVec, Finset.image_inter _ _ injective_toRatVec]
      exact hint i _ ((memT i s).1 hs) _ ((memT i t).1 ht)
  · intro i u hu _
    have hu' := (memT i u).1 hu
    obtain ⟨m, hmint, hmeq, hmlt⟩ := hm i _ hu'
    refine ⟨ConeRefinement.restrictInt m hmint, fun v hv => ?_, fun t ht v hv hvu => ?_⟩
    · have h := (ConeRefinement.restrictInt_apply m hmint v).trans (hmeq (toRatVec v) (Finset.mem_image_of_mem _ hv))
      exact_mod_cast h
    · have h := hmlt _ ((memT i t).1 ht) (toRatVec v) (Finset.mem_image_of_mem _ hv)
        (fun h' => hvu (ConeRefinement.mem_of_toRatVec_mem_image h'))
      rw [← ConeRefinement.restrictInt_apply m hmint v] at h
      exact_mod_cast h
  · intro j i hji u hu
    have h := hf1 j i hji _ ((memT j u).1 hu)
    refine (memT i _).2 ?_
    rw [ConeRefinement.image_map_image_toRatVec]
    exact h
  · intro j i hji t ht hsub
    have hsub' : ∀ p ∈ t.image toRatVec, p ∈ (ofIntegral n r V ℓ le g).faceCone j i := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
      exact ConeRefinement.mem_image_finiteCone_of_mem_rationalCone (g j i) (hC.2.1 j i hji) (V j) _ (hsub v hv)
    obtain ⟨s, hs, hst⟩ := hf2 j i hji _ ((memT i t).1 ht) hsub'
    refine ⟨s.image ConeRefinement.floorVec, Finset.mem_image_of_mem _ hs, ?_⟩
    apply Finset.image_injective injective_toRatVec
    rw [ConeRefinement.image_map_image_toRatVec, ConeRefinement.image_floorVec_image_toRatVec s (hI j s hs)]
    exact hst
  · intro j i hji u hu v hv
    show w i (toRatVec (g j i v)) = w j (toRatVec v)
    rw [← ratExtendMap_toRatVec]
    exact hw j i hji _ ((memT j u).1 hu) (toRatVec v) (Finset.mem_image_of_mem _ hv)

end Desingularization.SemistableReduction.RationalConeComplexes
