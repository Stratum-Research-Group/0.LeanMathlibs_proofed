import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.RationalExtension
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.FiniteCone
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MinimalFace

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Desingularization.SemistableReduction.KnudsenMumfordWaterman

section

variable {n : ℕ} {r : Fin n → ℕ} {V : (i : Fin n) → Finset (Fin (r i) → ℤ)}
  {ℓ : (i : Fin n) → (Fin (r i) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
  {g : (j i : Fin n) → (Fin (r j) → ℤ) →+ (Fin (r i) → ℤ)}

theorem image_generators_subset_of_le (hC : IsConicalPolyhedralComplex n r V ℓ le g) {j i : Fin n} (h : le j i) :
    (V j).image (g j i) ⊆ V i :=
  IsFace.subset (hC.2.2.2.1 j i h)

theorem image_finiteCone_eq_finiteCone_image (hC : IsConicalPolyhedralComplex n r V ℓ le g) {j i : Fin n} (h : le j i) :
    ratExtendMap (g j i) '' finiteCone ((V j).image toRatVec) = finiteCone (((V j).image (g j i)).image toRatVec) :=
  image_ratExtendMap_finiteCone _ (hC.2.1 j i h) _

theorem ratExtendForm_ratExtendMap_of_le (hC : IsConicalPolyhedralComplex n r V ℓ le g) {j i : Fin n} (h : le j i) :
    ∀ p ∈ ratSpan ((V j).image toRatVec), ratExtendForm (ℓ i) (ratExtendMap (g j i) p) = ratExtendForm (ℓ j) p := by
  intro p hp
  have key : Set.EqOn ((ratExtendForm (ℓ i)).comp (ratExtendMap (g j i))) (ratExtendForm (ℓ j)) (((V j).image toRatVec : Finset _) : Set (RatVec (r j))) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
    simp only [LinearMap.comp_apply, ratExtendMap_toRatVec, ratExtendForm_toRatVec]
    rw [hC.2.2.2.2.1 j i h v hv]
  exact LinearMap.eqOn_span' key hp

theorem ratExtendMap_comp_of_le (hC : IsConicalPolyhedralComplex n r V ℓ le g) {k j i : Fin n} (hkj : le k j) (hji : le j i) :
    ∀ p ∈ ratSpan ((V k).image toRatVec), ratExtendMap (g k i) p = ratExtendMap (g j i) (ratExtendMap (g k j) p) := by
  intro p hp
  have key : Set.EqOn (ratExtendMap (g k i)) ((ratExtendMap (g j i)).comp (ratExtendMap (g k j))) (((V k).image toRatVec : Finset _) : Set (RatVec (r k))) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
    simp only [LinearMap.comp_apply, ratExtendMap_toRatVec]
    rw [(hC.2.2.2.2.2.2.2 k j i hkj hji).2 v hv]
  exact LinearMap.eqOn_span' key hp

theorem exists_linearForm_nonneg_eq_zero_iff_mem_image (hC : IsConicalPolyhedralComplex n r V ℓ le g) {j i : Fin n} (h : le j i) :
    ∃ u : LinearForm (r i), (∀ p ∈ finiteCone ((V i).image toRatVec), 0 ≤ u p) ∧
      ∀ p ∈ finiteCone ((V i).image toRatVec), (u p = 0 ↔ p ∈ ratExtendMap (g j i) '' finiteCone ((V j).image toRatVec)) := by
  obtain ⟨u, hu0, hu⟩ := hC.2.2.2.1 j i h
  refine ⟨ratExtendForm u, fun p hp => (ratExtendForm_nonneg_and_eq_zero_iff _ u hu0 hp).1, fun p hp => ?_⟩
  rw [image_finiteCone_eq_finiteCone_image hC h]
  exact (mem_faceCone_iff_ratExtendForm_eq_zero hu0 hu hp).symm

theorem isIntegral_of_isIntegral_ratExtendMap (hC : IsConicalPolyhedralComplex n r V ℓ le g) {j i : Fin n} (h : le j i) (q : RatVec (r j))
    (hq : IsIntegral (ratExtendMap (g j i) q)) : IsIntegral q := by
  obtain ⟨d, hd, y, hy⟩ := exists_pos_nsmul_eq_toRatVec q
  obtain ⟨x, hx⟩ := (isIntegral_iff _).1 hq
  have e : g j i y = (d : ℤ) • x := by
    apply injective_toRatVec
    rw [← ratExtendMap_toRatVec, ← hy, map_smul, hx, toRatVec_int_smul]
    push_cast; rfl
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨y', hy'⟩ := hC.2.2.1 j i h x d hd0 ⟨y, e⟩
  have : toRatVec y' = q := by
    apply ratExtendMap_injective _ (hC.2.1 j i h)
    rw [ratExtendMap_toRatVec, hy', hx]
  rw [← this]; exact isIntegral_toRatVec _

theorem mem_image_generators_iff (hC : IsConicalPolyhedralComplex n r V ℓ le g) {j i : Fin n} (h : le j i) (w : RatVec (r i)) :
    w ∈ ((V j).image toRatVec).image (ratExtendMap (g j i)) ↔
      w ∈ (V i).image toRatVec ∧ w ∈ ratExtendMap (g j i) '' finiteCone ((V j).image toRatVec) := by
  obtain ⟨u, hu0, hu⟩ := hC.2.2.2.1 j i h
  rw [image_finiteCone_eq_finiteCone_image hC h, image_toRatVec_image_ratExtendMap]
  constructor
  · intro hw
    exact ⟨Finset.image_subset_image (image_generators_subset_of_le hC h) hw, mem_finiteCone_of_mem hw⟩
  · rintro ⟨hw, hc⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    have h0 := (mem_faceCone_iff_ratExtendForm_eq_zero hu0 hu (mem_finiteCone_of_mem hw)).1 hc
    rw [ratExtendForm_toRatVec] at h0
    have h0' : u v = 0 := by exact_mod_cast h0
    exact Finset.mem_image.2 ⟨v, (hu v).2 ⟨hv, h0'⟩, rfl⟩

theorem isMinimalFace_image_of_isMinimalFace (hC : IsConicalPolyhedralComplex n r V ℓ le g) {k i : Fin n} (hki : le k i)
    {q : RatVec (r k)} {F : Finset (Fin (r k) → ℤ)} (hF : IsMinimalFace (V k) q F) (hne : F.Nonempty) :
    IsMinimalFace (V i) (ratExtendMap (g k i) q) (F.image (g k i)) := by
  classical
  obtain ⟨j, hjk, hjF⟩ := hC.2.2.2.2.2.1 k F hne hF.1
  obtain ⟨hji, hc⟩ := hC.2.2.2.2.2.2.2 j k i hjk hki
  have himg : (V j).image (g j i) = F.image (g k i) := by
    rw [← hjF, Finset.image_image]
    exact Finset.image_congr fun v hv => hc v hv
  have hface : IsFaceOf (F.image (g k i)) (V i) := himg ▸ hC.2.2.2.1 j i hji
  have hqc : ratExtendMap (g k i) q ∈ finiteCone ((F.image (g k i)).image toRatVec) := by
    rw [← image_ratExtendMap_finiteCone _ (hC.2.1 k i hki)]
    exact ⟨q, hF.2.1, rfl⟩
  refine ⟨hface, hqc, fun G hG hpG => ?_⟩
  have hqk : ratExtendMap (g k i) q ∈ finiteCone (((V k).image (g k i)).image toRatVec) := by
    rw [← image_ratExtendMap_finiteCone _ (hC.2.1 k i hki)]
    exact ⟨q, finiteCone_mono (Finset.image_subset_image (IsFace.subset hF.1)) hF.2.1, rfl⟩
  obtain ⟨hI, hpI⟩ := isFaceOf_inter_and_mem_finiteCone hG (hC.2.2.2.1 k i hki) hpG hqk
  let G0 := (V k).filter fun v => g k i v ∈ G
  have hG0 : G ∩ (V k).image (g k i) = G0.image (g k i) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, G0]
    constructor
    · rintro ⟨hw, v, hv, rfl⟩; exact ⟨v, ⟨hv, hw⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hw⟩, rfl⟩; exact ⟨hw, v, hv, rfl⟩
  have hG0f : IsFaceOf G0 (V k) := by
    obtain ⟨u, hu0, hu⟩ := hG
    refine ⟨u.comp (g k i), fun v hv => hu0 _ (image_generators_subset_of_le hC hki (Finset.mem_image_of_mem _ hv)),
      fun v => ?_⟩
    simp only [G0, Finset.mem_filter, AddMonoidHom.comp_apply]
    rw [hu]
    constructor
    · rintro ⟨hv, _, h0⟩; exact ⟨hv, h0⟩
    · rintro ⟨hv, h0⟩; exact ⟨hv, image_generators_subset_of_le hC hki (Finset.mem_image_of_mem _ hv), h0⟩
  have hq0 : q ∈ finiteCone (G0.image toRatVec) := by
    rw [hG0, ← image_ratExtendMap_finiteCone _ (hC.2.1 k i hki)] at hpI
    obtain ⟨q', hq', e⟩ := hpI
    rwa [← ratExtendMap_injective _ (hC.2.1 k i hki) e]
  have hFG : F ⊆ G0 := hF.2.2 G0 hG0f hq0
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  exact (Finset.mem_filter.1 (hFG hv)).2

end

end Desingularization.SemistableReduction.RationalConeComplexes
