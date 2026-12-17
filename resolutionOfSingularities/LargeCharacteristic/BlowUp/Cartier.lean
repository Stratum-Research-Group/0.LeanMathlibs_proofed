import LargeCharacteristic.Basic
import LargeCharacteristic.InverseImageIdeal

universe u

open CategoryTheory AlgebraicGeometry

namespace LargeCharacteristic.BlowUp

private theorem cartier_comap_span_iso {A B : CommRingCat.{u}} (e : A ≅ B) (h : A) :
    (Ideal.span {h}).comap e.inv.hom = Ideal.span {e.hom h} := by
  ext y
  rw [Ideal.mem_comap, Ideal.mem_span_singleton', Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨e.hom c, ?_⟩
    have := congrArg e.hom.hom hc
    rw [map_mul] at this
    simpa using this
  · rintro ⟨c, rfl⟩
    exact ⟨e.inv c, by simp⟩

private theorem cartier_iso_mem_nonZeroDivisors {A B : CommRingCat.{u}} (e : A ≅ B) {h : A}
    (hh : h ∈ nonZeroDivisors A) : e.hom h ∈ nonZeroDivisors B := by
  rw [mem_nonZeroDivisors_iff_right] at hh ⊢
  intro y hy
  have h1 : e.inv y * h = 0 := by
    have := congrArg e.inv.hom hy
    rw [map_mul, map_zero] at this
    simpa using this
  have h2 := congrArg e.hom.hom (hh _ h1)
  simpa using h2

private theorem cartier_eq_span_of_comap_iso {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal A)
    (g : B) (hK : K.comap e.inv.hom = Ideal.span {g}) : K = Ideal.span {e.inv g} := by
  have hK' : K = (K.comap e.inv.hom).comap e.hom.hom := by
    rw [Ideal.comap_comap, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id,
      Ideal.comap_id]
  rw [hK', hK]
  exact cartier_comap_span_iso e.symm g

private theorem cartier_of_eq_basicOpen {T : Scheme.{u}} {I : T.IdealSheafData}
    {W : T.affineOpens} {g : Γ(T, W)} (hI : I.ideal W = Ideal.span {g})
    (hg : g ∈ nonZeroDivisors Γ(T, W)) (t : Γ(T, W)) (U : T.affineOpens)
    (hU : (U : T.Opens) = T.basicOpen t) :
    ∃ h : Γ(T, U), I.ideal U = Ideal.span {h} ∧ h ∈ nonZeroDivisors Γ(T, U) := by
  have hle : (U : T.Opens) ≤ W := by
    rw [hU]
    exact T.basicOpen_le t
  refine ⟨(T.presheaf.map (homOfLE hle).op).hom g, ?_, ?_⟩
  · rw [← I.map_ideal' (homOfLE hle).op, hI, Ideal.map_span, Set.image_singleton]
  · let _ : Algebra Γ(T, W) Γ(T, U) := (T.presheaf.map (homOfLE hle).op).hom.toAlgebra
    have := W.2.isLocalization_of_eq_basicOpen t (homOfLE hle) hU
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers t) Γ(T, U) hg

private theorem cartier_exists_basicOpen {T : Scheme.{u}} {I : T.IdealSheafData}
    (hI : IsEffectiveCartier I) (V : T.affineOpens) (x : T) (hx : x ∈ (V : T.Opens)) :
    ∃ s : Γ(T, V), x ∈ T.basicOpen s ∧ ∃ f : Γ(T, T.affineBasicOpen s),
      I.ideal (T.affineBasicOpen s) = Ideal.span {f} ∧
        f ∈ nonZeroDivisors Γ(T, T.affineBasicOpen s) := by
  obtain ⟨W, hxW, g, hIW, hg⟩ := hI x
  obtain ⟨s, t, hst, hxs⟩ := exists_basicOpen_le_affine_inter V.2 W.2 x ⟨hx, hxW⟩
  exact ⟨s, hxs, cartier_of_eq_basicOpen hIW hg t (T.affineBasicOpen s) hst⟩

theorem isEffectiveCartier_comap_of_isOpenImmersion {T T' : Scheme.{u}} {I : T.IdealSheafData}
    (hI : IsEffectiveCartier I) (f : T' ⟶ T) [IsOpenImmersion f] :
    IsEffectiveCartier (I.comap f) := by
  intro x'
  obtain ⟨_, ⟨U0, hU0, rfl⟩, hx', -⟩ :=
    T'.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x') isOpen_univ
  let W : T.affineOpens := ⟨f ''ᵁ U0, hU0.image_of_isOpenImmersion f⟩
  have hxW : f x' ∈ (W : T.Opens) := ⟨x', hx', rfl⟩
  obtain ⟨s, hxs, g, hIs, hg⟩ := cartier_exists_basicOpen hI W (f x') hxW
  have hpre : IsAffineOpen (f ⁻¹ᵁ (W : T.Opens)) := by
    change IsAffineOpen (f ⁻¹ᵁ f ''ᵁ U0)
    rw [f.preimage_image_eq]
    exact hU0
  let U' : T'.affineOpens := ⟨T'.basicOpen (f.app W s), hpre.basicOpen _⟩
  have hU'img : f ''ᵁ (U' : T'.Opens) = T.basicOpen s := by
    change f ''ᵁ T'.basicOpen (f.app W s) = _
    rw [← Scheme.preimage_basicOpen, f.image_preimage_eq_opensRange_inf]
    exact inf_eq_right.2 ((T.basicOpen_le s).trans (f.image_le_opensRange U0))
  obtain ⟨h, hIh, hh⟩ := cartier_of_eq_basicOpen hIs hg 1
    ⟨f ''ᵁ (U' : T'.Opens), U'.2.image_of_isOpenImmersion f⟩
    (by rw [Scheme.basicOpen_one]; exact hU'img)
  refine ⟨U', ?_, (f.appIso U').hom h, ?_, cartier_iso_mem_nonZeroDivisors _ hh⟩
  · change x' ∈ T'.basicOpen (f.app W s)
    rw [← Scheme.preimage_basicOpen]
    exact hxs
  · rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, hIh]
    exact cartier_comap_span_iso _ h

theorem isEffectiveCartier_of_iSup_eq_top {T : Scheme.{u}} (I : T.IdealSheafData) {ι : Type*}
    (U : ι → T.Opens) (hU : iSup U = ⊤) (h : ∀ i, IsEffectiveCartier (I.comap (U i).ι)) :
    IsEffectiveCartier I := by
  intro x
  have hx : x ∈ iSup U := by
    rw [hU]
    trivial
  obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  obtain ⟨V', hxV', g', hIV', hg'⟩ := h i ⟨x, hxi⟩
  refine ⟨⟨(U i).ι ''ᵁ V', V'.2.image_of_isOpenImmersion _⟩, ⟨⟨x, hxi⟩, hxV', rfl⟩,
    ((U i).ι.appIso V').inv g', ?_, ?_⟩
  · refine cartier_eq_span_of_comap_iso ((U i).ι.appIso V') _ g' ?_
    rw [← Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    exact hIV'
  · exact cartier_iso_mem_nonZeroDivisors ((U i).ι.appIso V').symm hg'

theorem IsEffectiveCartier.exists_basicOpen {T : Scheme.{u}} {I : T.IdealSheafData}
    (hI : IsEffectiveCartier I) (V : T.affineOpens) (x : T) (hx : x ∈ (V : T.Opens)) :
    ∃ s : Γ(T, V), x ∈ T.basicOpen s ∧ ∃ f : Γ(T, T.affineBasicOpen s),
      I.ideal (T.affineBasicOpen s) = Ideal.span {f} ∧
        f ∈ nonZeroDivisors Γ(T, T.affineBasicOpen s) :=
  cartier_exists_basicOpen hI V x hx

end LargeCharacteristic.BlowUp
