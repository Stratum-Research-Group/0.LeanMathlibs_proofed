import Desingularization.FunctorialResolution.IntegralClosurePowers.BlowupChartCriterion.BlowupFromChartCriterion
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

private theorem sectionsRingHom_top_eq_appTop {A : Type u} [CommRing A] {X : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of A)) (r : A) :
    Desingularization.Blowup.sectionsRingHom g ⊤ r = g.appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r) := by
  rw [Desingularization.Blowup.sectionsRingHom_apply, Scheme.Hom.appLE, CommRingCat.comp_apply]
  erw [X.presheaf.map_id]; rfl

private theorem specMap_appTop_ΓSpecIso_inv {A B : CommRingCat.{u}} (f : A ⟶ B) (x : A) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso A).inv x) = (Scheme.ΓSpecIso B).inv (f x) := by
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]; rfl

theorem specSectionHom_of_opens_top {W : Scheme.{u}} (O' : W.Opens) {R : Type u} [CommRing R]
    (φ : R →+* Γ(W, O')) (r : R) :
    Desingularization.Blowup.sectionsRingHom (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) ⊤ r = O'.topIso.inv (φ r) := by
  rw [sectionsRingHom_top_eq_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, specMap_appTop_ΓSpecIso_inv,
    Scheme.Opens.toSpecΓ, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, specMap_appTop_ΓSpecIso_inv,
    Scheme.toSpecΓ_appTop, ← CommRingCat.comp_apply, Iso.inv_hom_id]
  rfl

theorem specSectionHom_of_opens {W : Scheme.{u}} (O' : W.Opens) {R : Type u} [CommRing R]
    (φ : R →+* Γ(W, O')) (V' : O'.toScheme.Opens) (r : R) :
    Desingularization.Blowup.sectionsRingHom (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) V' r =
      W.presheaf.map (homOfLE (O'.ι_image_le V')).op (φ r) := by
  rw [Desingularization.Blowup.sectionsRingHom_restrict _ (le_top : V' ≤ ⊤), specSectionHom_of_opens_top,
    Scheme.Opens.topIso_inv]
  erw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

def restrictRingHom {W : Scheme.{u}} (O' : W.Opens) {R : Type u} [CommRing R] (φ : R →+* Γ(W, O'))
    {V : W.Opens} (hV : V ≤ O') : R →+* Γ(W, V) :=
  (W.presheaf.map (homOfLE hV).op).hom.comp φ

theorem opensι_image_preimage {W : Scheme.{u}} (O' : W.Opens) {V : W.Opens} (hV : V ≤ O') :
    O'.ι ''ᵁ (O'.ι ⁻¹ᵁ V) = V := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_eq_right.mpr hV

def opensSectionsEquiv {W : Scheme.{u}} (O' : W.Opens) {V : W.Opens} (hV : V ≤ O') :
    Γ(W, V) ≃+* Γ(O'.toScheme, O'.ι ⁻¹ᵁ V) :=
  have : IsIso (O'.ι.app V) := Scheme.Hom.isIso_app _ _ (by rw [Scheme.Opens.opensRange_ι]; exact hV)
  (asIso (O'.ι.app V)).commRingCatIsoToRingEquiv

theorem opensSectionsEquiv_apply {W : Scheme.{u}} (O' : W.Opens) {V : W.Opens} (hV : V ≤ O') (x : Γ(W, V)) :
    opensSectionsEquiv O' hV x = (O'.ι.app V).hom x := rfl

theorem specSectionHom_eq_opensSectionsEquiv {W : Scheme.{u}} (O' : W.Opens) {R : Type u} [CommRing R]
    (φ : R →+* Γ(W, O')) {V : W.Opens} (hV : V ≤ O') (r : R) :
    Desingularization.Blowup.sectionsRingHom (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) (O'.ι ⁻¹ᵁ V) r =
      opensSectionsEquiv O' hV (restrictRingHom O' φ hV r) := by
  rw [specSectionHom_of_opens, opensSectionsEquiv_apply, restrictRingHom, RingHom.comp_apply, Scheme.Opens.ι_app]
  erw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem basicOpen_opensSectionsEquiv {W : Scheme.{u}} (O' : W.Opens) {V : W.Opens} (hV : V ≤ O') (t : Γ(W, V)) :
    O'.toScheme.basicOpen (opensSectionsEquiv O' hV t) = O'.ι ⁻¹ᵁ W.basicOpen t := by
  rw [opensSectionsEquiv_apply]
  exact (Scheme.preimage_basicOpen _ _).symm

theorem isAffineOpen_opensι_preimage {W : Scheme.{u}} (O' : W.Opens) {V : W.Opens} (hV : V ≤ O')
    (h : IsAffineOpen V) : IsAffineOpen (O'.ι ⁻¹ᵁ V) := by
  exact h.preimage_of_isOpenImmersion O'.ι (by rw [Scheme.Opens.opensRange_ι]; exact hV)

theorem map_mem_nonZeroDivisors_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : x ∈ nonZeroDivisors A) : e x ∈ nonZeroDivisors B := by
  rw [← MulEquivClass.map_nonZeroDivisors e]
  exact ⟨x, hx, rfl⟩

structure BlowupChartCriterionOn {W : Scheme.{u}} (O' : W.Opens) {R : Type u} [CommRing R] (φ : R →+* Γ(W, O'))
    {ι : Type u} (s : Finset ι) (g : ι → R) (d : ℕ) (J : Ideal R) (O : ι → W.Opens)
    (hle : ∀ a, O a ≤ O') : Prop where
  exponent_pos : 0 < d
  span_pow_le : Ideal.span (g '' (s : Set ι)) ^ d ≤ J
  integral_of_mem : ∀ x ∈ J, IsIntegralOverIdeal (Ideal.span (g '' (s : Set ι)) ^ d) x
  isAffineOpen_chart : ∀ a ∈ s, IsAffineOpen (O a)
  exists_mem_chart : ∀ x ∈ O', ∃ a ∈ s, x ∈ O a
  generator_mem_nonZeroDivisors : ∀ a ∈ s, restrictRingHom O' φ (hle a) (g a) ∈ nonZeroDivisors Γ(W, O a)
  generator_dvd_generator : ∀ a ∈ s, ∀ b ∈ s, ∃ t, restrictRingHom O' φ (hle a) (g a) * t = restrictRingHom O' φ (hle a) (g b)
  pow_dvd_of_mem : ∀ a ∈ s, ∀ j ∈ J, ∃ c, restrictRingHom O' φ (hle a) (g a) ^ d * c = restrictRingHom O' φ (hle a) j
  sections_mem_closure : ∀ a ∈ s, ∀ c : Γ(W, O a), c ∈ Subring.closure (Set.range (restrictRingHom O' φ (hle a)) ∪
    {c' | ∃ j ∈ J, restrictRingHom O' φ (hle a) (g a) ^ d * c' = restrictRingHom O' φ (hle a) j})
  exists_pow_mul_eq_zero : ∀ a ∈ s, ∀ r : R, restrictRingHom O' φ (hle a) r = 0 → ∃ m : ℕ, g a ^ m * r = 0
  basicOpen_le_chart : ∀ a ∈ s, ∀ b ∈ s, ∀ t : Γ(W, O b), restrictRingHom O' φ (hle b) (g b) * t = restrictRingHom O' φ (hle b) (g a) →
    W.basicOpen t ≤ O a

namespace BlowupChartCriterionOn

variable {W : Scheme.{u}} {O' : W.Opens} {R : Type u} [CommRing R] {φ : R →+* Γ(W, O')}
  {ι : Type u} {s : Finset ι} {g : ι → R} {d : ℕ} {J : Ideal R} {O : ι → W.Opens}
  {hle : ∀ a, O a ≤ O'}

theorem toBlowupChartCriterion (D : BlowupChartCriterionOn O' φ s g d J O hle) :
    BlowupChartCriterion (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) s g d J (fun a => O'.ι ⁻¹ᵁ O a) := by
  have hsec : ∀ a r, Desingularization.Blowup.sectionsRingHom (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ))
      (O'.ι ⁻¹ᵁ O a) r = opensSectionsEquiv O' (hle a) (restrictRingHom O' φ (hle a) r) :=
    fun a r => specSectionHom_eq_opensSectionsEquiv O' φ (hle a) r
  refine
    { exponent_pos := D.exponent_pos
      span_pow_le := D.span_pow_le
      integral_of_mem := D.integral_of_mem
      isAffineOpen_chart := fun a ha => isAffineOpen_opensι_preimage O' (hle a) (D.isAffineOpen_chart a ha)
      exists_mem_chart := ?_
      generator_mem_nonZeroDivisors := ?_
      generator_dvd_generator := ?_
      pow_dvd_of_mem := ?_
      sections_mem_closure := ?_
      exists_pow_mul_eq_zero := ?_
      basicOpen_le_chart := ?_ }
  · intro x
    obtain ⟨a, ha, hx⟩ := D.exists_mem_chart x.1 x.2
    exact ⟨a, ha, hx⟩
  · intro a ha
    rw [hsec]
    exact map_mem_nonZeroDivisors_of_ringEquiv _ (D.generator_mem_nonZeroDivisors a ha)
  · intro a ha b hb
    obtain ⟨t, ht⟩ := D.generator_dvd_generator a ha b hb
    exact ⟨opensSectionsEquiv O' (hle a) t, by rw [hsec, hsec, ← map_mul, ht]⟩
  · intro a ha j hj
    obtain ⟨c, hc⟩ := D.pow_dvd_of_mem a ha j hj
    exact ⟨opensSectionsEquiv O' (hle a) c, by rw [hsec, hsec, ← map_pow, ← map_mul, hc]⟩
  · intro a ha c
    have hc := D.sections_mem_closure a ha ((opensSectionsEquiv O' (hle a)).symm c)
    have hmap : c ∈ (Subring.closure _).map ((opensSectionsEquiv O' (hle a)) : Γ(W, O a) →+* _) :=
      ⟨_, hc, (opensSectionsEquiv O' (hle a)).apply_symm_apply c⟩
    rw [RingHom.map_closure] at hmap
    refine Subring.closure_mono ?_ hmap
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with ⟨r, rfl⟩ | ⟨j, hj, hjy⟩
    · exact Or.inl ⟨r, hsec a r⟩
    · refine Or.inr ⟨j, hj, ?_⟩
      rw [hsec, hsec, RingEquiv.coe_toRingHom, ← map_pow, ← map_mul, hjy]
  · intro a ha r hr
    rw [hsec, map_eq_zero_iff _ (opensSectionsEquiv O' (hle a)).injective] at hr
    exact D.exists_pow_mul_eq_zero a ha r hr
  · intro a ha b hb t ht
    have ht' : restrictRingHom O' φ (hle b) (g b) * (opensSectionsEquiv O' (hle b)).symm t =
        restrictRingHom O' φ (hle b) (g a) := by
      apply (opensSectionsEquiv O' (hle b)).injective
      rw [map_mul, RingEquiv.apply_symm_apply, ← hsec, ← hsec, ht]
    have hle' := D.basicOpen_le_chart a ha b hb _ ht'
    rw [← RingEquiv.apply_symm_apply (opensSectionsEquiv O' (hle b)) t, basicOpen_opensSectionsEquiv]
    exact fun x hx => hle' hx

theorem isBlowup (D : BlowupChartCriterionOn O' φ s g d J O hle) :
    Desingularization.Blowup.IsBlowupAlongIdealSheaf (O'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) (Desingularization.Blowup.specIdealSheaf J) := by
  exact D.toBlowupChartCriterion.isBlowup

end BlowupChartCriterionOn

end Desingularization.FunctorialResolution.IntegralClosurePowers
