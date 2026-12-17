import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.AffineBlowupChartCover
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

theorem sectionsRingHom_top {W : Scheme.{u}} (O' : W.Opens) {R : Type u} [CommRing R]
    (φ : R →+* Γ(W, O')) (r : R) :
    Desingularization.Blowup.sectionsRingHom (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) ⊤ r = O'.topIso.inv (φ r) := by
  have key : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)).appTop = CommRingCat.ofHom φ ≫ O'.topIso.inv := by
    rw [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id_assoc]
  have e2 : (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤
      (le_top.trans (Scheme.Hom.preimage_top _).ge) =
      (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)).appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  rw [Desingularization.Blowup.sectionsRingHom_apply, e2, ← CommRingCat.comp_apply, key]
  rfl

theorem sectionsRingHom_eq_presheaf_map {W : Scheme.{u}} (O' : W.Opens) {R : Type u} [CommRing R]
    (φ : R →+* Γ(W, O')) (V' : O'.toScheme.Opens) (r : R) :
    Desingularization.Blowup.sectionsRingHom (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) V' r =
      W.presheaf.map (homOfLE (O'.ι_image_le V')).op (φ r) := by
  have hm : O'.topIso.inv ≫ O'.toScheme.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op =
      W.presheaf.map (homOfLE (O'.ι_image_le V')).op := by
    rw [Scheme.Opens.toScheme_presheaf_map]
    exact (W.presheaf.map_comp _ _).symm.trans (congrArg W.presheaf.map (Subsingleton.elim _ _))
  rw [Desingularization.Blowup.sectionsRingHom_restrict _ (le_top : V' ≤ ⊤), sectionsRingHom_top]
  show (O'.topIso.inv ≫ O'.toScheme.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op).hom (φ r) = _
  rw [hm]
  rfl

def restrictRingHom {W : Scheme.{u}} (O' : W.Opens) {R : Type u} [CommRing R] (φ : R →+* Γ(W, O'))
    {V : W.Opens} (hV : V ≤ O') : R →+* Γ(W, V) :=
  (W.presheaf.map (homOfLE hV).op).hom.comp φ

theorem image_preimage_ι_of_le {W : Scheme.{u}} (O' : W.Opens) {V : W.Opens} (hV : V ≤ O') :
    O'.ι ''ᵁ (O'.ι ⁻¹ᵁ V) = V := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_eq_right.mpr hV

def sectionsEquivRestrict {W : Scheme.{u}} (O' : W.Opens) {V : W.Opens} (hV : V ≤ O') :
    Γ(W, V) ≃+* Γ(O'.toScheme, O'.ι ⁻¹ᵁ V) :=
  have : IsIso (O'.ι.app V) := Scheme.Hom.isIso_app _ _ (by rw [Scheme.Opens.opensRange_ι]; exact hV)
  (asIso (O'.ι.app V)).commRingCatIsoToRingEquiv

theorem sectionsEquivRestrict_apply {W : Scheme.{u}} (O' : W.Opens) {V : W.Opens} (hV : V ≤ O') (x : Γ(W, V)) :
    sectionsEquivRestrict O' hV x = (O'.ι.app V).hom x := rfl

theorem sectionsRingHom_preimage_eq_sectionsEquivRestrict {W : Scheme.{u}} (O' : W.Opens) {R : Type u} [CommRing R]
    (φ : R →+* Γ(W, O')) {V : W.Opens} (hV : V ≤ O') (r : R) :
    Desingularization.Blowup.sectionsRingHom (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) (O'.ι ⁻¹ᵁ V) r =
      sectionsEquivRestrict O' hV (restrictRingHom O' φ hV r) := by
  have hcomp : W.presheaf.map (homOfLE (O'.ι_image_le (O'.ι ⁻¹ᵁ V))).op =
      W.presheaf.map (homOfLE hV).op ≫
        W.presheaf.map (homOfLE (Set.image_preimage_subset _ _) : O'.ι ''ᵁ O'.ι ⁻¹ᵁ V ⟶ V).op := by
    rw [← Functor.map_comp]; rfl
  rw [sectionsRingHom_eq_presheaf_map, sectionsEquivRestrict_apply, Scheme.Opens.ι_app, restrictRingHom, RingHom.comp_apply, hcomp]
  rfl

theorem basicOpen_sectionsEquivRestrict {W : Scheme.{u}} (O' : W.Opens) {V : W.Opens} (hV : V ≤ O') (t : Γ(W, V)) :
    O'.toScheme.basicOpen (sectionsEquivRestrict O' hV t) = O'.ι ⁻¹ᵁ W.basicOpen t := by
  rw [sectionsEquivRestrict_apply, Scheme.preimage_basicOpen]

theorem isAffineOpen_preimage_ι_of_le {W : Scheme.{u}} (O' : W.Opens) {V : W.Opens} (hV : V ≤ O')
    (h : IsAffineOpen V) : IsAffineOpen (O'.ι ⁻¹ᵁ V) := by
  rw [← O'.ι.isAffineOpen_iff_of_isOpenImmersion, image_preimage_ι_of_le O' hV]
  exact h

theorem map_mem_nonZeroDivisors_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : x ∈ nonZeroDivisors A) : e x ∈ nonZeroDivisors B := by
  obtain ⟨h1, h2⟩ := mem_nonZeroDivisors_iff.mp hx
  refine mem_nonZeroDivisors_iff.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have : x * e.symm y = 0 := by
      apply e.injective; rw [map_mul, RingEquiv.apply_symm_apply, hy, map_zero]
    have := h1 _ this
    simpa using congrArg e this
  · have : e.symm y * x = 0 := by
      apply e.injective; rw [map_mul, RingEquiv.apply_symm_apply, hy, map_zero]
    have := h2 _ this
    simpa using congrArg e this

structure OpenLocalBlowupCriterion {W : Scheme.{u}} (O' : W.Opens) {R : Type u} [CommRing R] (φ : R →+* Γ(W, O'))
    {ι : Type u} (s : Finset ι) (g : ι → R) (d : ℕ) (J : Ideal R) (O : ι → W.Opens)
    (hle : ∀ a, O a ≤ O') : Prop where
  hd : 0 < d
  hKJ : Ideal.span (g '' (s : Set ι)) ^ d ≤ J
  hJ : ∀ x ∈ J, IsIntegralOverIdeal (Ideal.span (g '' (s : Set ι)) ^ d) x
  hO : ∀ a ∈ s, IsAffineOpen (O a)
  hcov : ∀ x ∈ O', ∃ a ∈ s, x ∈ O a
  hα : ∀ a ∈ s, restrictRingHom O' φ (hle a) (g a) ∈ nonZeroDivisors Γ(W, O a)
  h6 : ∀ a ∈ s, ∀ b ∈ s, ∃ t, restrictRingHom O' φ (hle a) (g a) * t = restrictRingHom O' φ (hle a) (g b)
  hc1 : ∀ a ∈ s, ∀ j ∈ J, ∃ c, restrictRingHom O' φ (hle a) (g a) ^ d * c = restrictRingHom O' φ (hle a) j
  hc2 : ∀ a ∈ s, ∀ c : Γ(W, O a), c ∈ Subring.closure (Set.range (restrictRingHom O' φ (hle a)) ∪
    {c' | ∃ j ∈ J, restrictRingHom O' φ (hle a) (g a) ^ d * c' = restrictRingHom O' φ (hle a) j})
  h4 : ∀ a ∈ s, ∀ r : R, restrictRingHom O' φ (hle a) r = 0 → ∃ m : ℕ, g a ^ m * r = 0
  hbo : ∀ a ∈ s, ∀ b ∈ s, ∀ t : Γ(W, O b), restrictRingHom O' φ (hle b) (g b) * t = restrictRingHom O' φ (hle b) (g a) →
    W.basicOpen t ≤ O a

namespace OpenLocalBlowupCriterion

variable {W : Scheme.{u}} {O' : W.Opens} {R : Type u} [CommRing R] {φ : R →+* Γ(W, O')}
  {ι : Type u} {s : Finset ι} {g : ι → R} {d : ℕ} {J : Ideal R} {O : ι → W.Opens}
  {hle : ∀ a, O a ≤ O'}

theorem localBlowupCriterion_preimage (D : OpenLocalBlowupCriterion O' φ s g d J O hle) :
    LocalBlowupCriterion (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) s g d J (fun a => O'.ι ⁻¹ᵁ O a) := by
  have hS : ∀ a (r : R), Desingularization.Blowup.sectionsRingHom (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) (O'.ι ⁻¹ᵁ O a) r
      = sectionsEquivRestrict O' (hle a) (restrictRingHom O' φ (hle a) r) := fun a r => sectionsRingHom_preimage_eq_sectionsEquivRestrict O' φ (hle a) r
  refine ⟨D.hd, D.hKJ, D.hJ, fun a ha => isAffineOpen_preimage_ι_of_le O' (hle a) (D.hO a ha),
    fun x => ?_, fun a ha => ?_, fun a ha b hb => ?_, fun a ha j hj => ?_, fun a ha c => ?_,
    fun a ha r hr => ?_, fun a ha b hb t ht => ?_⟩
  · obtain ⟨a, ha, hx⟩ := D.hcov (O'.ι.base x) (O'.ι_image_le ⊤ ⟨x, trivial, rfl⟩)
    exact ⟨a, ha, hx⟩
  · rw [hS]; exact map_mem_nonZeroDivisors_of_ringEquiv _ (D.hα a ha)
  · obtain ⟨t, ht⟩ := D.h6 a ha b hb
    exact ⟨sectionsEquivRestrict O' (hle a) t, by rw [hS, hS, ← map_mul, ht]⟩
  · obtain ⟨c, hc⟩ := D.hc1 a ha j hj
    exact ⟨sectionsEquivRestrict O' (hle a) c, by rw [hS, hS, ← map_pow, ← map_mul, hc]⟩
  · have hc0 := D.hc2 a ha ((sectionsEquivRestrict O' (hle a)).symm c)
    have hle' : Subring.closure (Set.range (restrictRingHom O' φ (hle a)) ∪
        {c' | ∃ j ∈ J, restrictRingHom O' φ (hle a) (g a) ^ d * c' = restrictRingHom O' φ (hle a) j}) ≤
        (Subring.closure (Set.range (Desingularization.Blowup.sectionsRingHom (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ))
          (O'.ι ⁻¹ᵁ O a)) ∪ {c' | ∃ j ∈ J, Desingularization.Blowup.sectionsRingHom (O'.toSpecΓ ≫ Spec.map
            (CommRingCat.ofHom φ)) (O'.ι ⁻¹ᵁ O a) (g a) ^ d * c' = Desingularization.Blowup.sectionsRingHom (O'.toSpecΓ ≫
              Spec.map (CommRingCat.ofHom φ)) (O'.ι ⁻¹ᵁ O a) j})).comap
          (sectionsEquivRestrict O' (hle a)).toRingHom := by
      rw [Subring.closure_le]
      rintro y (⟨r, rfl⟩ | ⟨j, hj, hjy⟩)
      · exact Subring.subset_closure (Or.inl ⟨r, (hS a r)⟩)
      · refine Subring.subset_closure (Or.inr ⟨j, hj, ?_⟩)
        show _ = _
        rw [hS, hS, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ← map_pow, ← map_mul, hjy]
    have := hle' hc0
    rw [Subring.mem_comap] at this
    simpa using this
  · rw [hS] at hr
    exact D.h4 a ha r ((map_eq_zero_iff _ (sectionsEquivRestrict O' (hle a)).injective).mp hr)
  · have ht0 : restrictRingHom O' φ (hle b) (g b) * (sectionsEquivRestrict O' (hle b)).symm t = restrictRingHom O' φ (hle b) (g a) := by
      apply (sectionsEquivRestrict O' (hle b)).injective
      rw [map_mul, RingEquiv.apply_symm_apply, ← hS, ← hS, ht]
    have h1 := D.hbo a ha b hb _ ht0
    have h2 : (O'.toScheme).basicOpen t = O'.ι ⁻¹ᵁ W.basicOpen ((sectionsEquivRestrict O' (hle b)).symm t) := by
      rw [← basicOpen_sectionsEquivRestrict O' (hle b), RingEquiv.apply_symm_apply]
    rw [h2]
    exact fun x hx => h1 hx

theorem isBlowupAlongIdealSheaf (D : OpenLocalBlowupCriterion O' φ s g d J O hle) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) (Desingularization.Blowup.specIdealSheaf J) :=
  D.localBlowupCriterion_preimage.isBlowupAlongIdealSheaf

end OpenLocalBlowupCriterion

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
