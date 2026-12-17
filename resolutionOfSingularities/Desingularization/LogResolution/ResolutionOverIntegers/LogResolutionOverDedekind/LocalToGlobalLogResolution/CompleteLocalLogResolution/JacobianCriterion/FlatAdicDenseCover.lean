import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.TorsionQuotientInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings IsLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup
universe u

namespace Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution

variable {A C : Type u} [CommRing A] [CommRing C]

structure IsFlatAdicDenseCoverOfZeroLocus (φ : A →+* C) (π : A) : Prop where
  flat : Flat (Spec.map (CommRingCat.ofHom φ))
  dense : ∀ (N : ℕ) (x : C), ∃ a : A, x - φ a ∈ Ideal.span {φ π ^ N}
  onto : ∀ y ∈ zeroLocus π, ∃ x, (Spec.map (CommRingCat.ofHom φ)).base x = y

section
variable {φ : A →+* C} {π : A} (H : IsFlatAdicDenseCoverOfZeroLocus φ π) {S' X : Scheme.{u}} {g : X ⟶ S'} {b' : X ⟶ Spec (CommRingCat.of C)}
  {b : S' ⟶ Spec (CommRingCat.of A)} (hsq : IsPullback g b' b (Spec.map (CommRingCat.ofHom φ)))

theorem appLE_congr {X Y : Scheme.{u}} {f f' : X ⟶ Y} (h : f = f') (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U)
    (e' : V ≤ f' ⁻¹ᵁ U) : f.appLE U V e = f'.appLE U V e' := by subst h; rfl

include hsq in
theorem app_sectionsRingHom (U : S'.Opens) (r : A) : g.app U (sectionsRingHom b U r) = sectionsRingHom b' (g ⁻¹ᵁ U) (φ r) := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ b.appLE ⊤ U le_top ≫ g.app U =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of C)).inv ≫ b'.appLE ⊤ (g ⁻¹ᵁ U) le_top := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc]
    congr 1
    rw [Scheme.Hom.app_eq_appLE]
    erw [Scheme.Hom.appLE_comp_appLE]
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    erw [Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr hsq.w _ _ _ _
  exact congrArg (fun f => f.hom r) h

include hsq in
theorem isAffineHom : IsAffineHom g := MorphismProperty.of_isPullback (P := @IsAffineHom) hsq.flip inferInstance

include hsq in
theorem preimage_preimage_zeroLocus_eq : g.base ⁻¹' (b.base ⁻¹' zeroLocus π) = b'.base ⁻¹' zeroLocus (φ π) := by
  ext x
  show b.base (g.base x) ∈ zeroLocus π ↔ (Spec.map (CommRingCat.ofHom φ)).base (b'.base x) ∈ zeroLocus π
  rw [← Scheme.Hom.comp_apply, hsq.w, Scheme.Hom.comp_apply]

include H hsq in
theorem exists_sub_app_mem_map_span_pow (U : S'.affineOpens) (N : ℕ) (t : Γ(X, g ⁻¹ᵁ U.1)) :
    ∃ r : Γ(S', U.1), t - g.app U.1 r ∈ (Ideal.span {sectionsRingHom b U.1 π ^ N}).map (g.app U.1).hom := by
  have hP := (isIso_pushoutSection_iff hsq (US := ⊤) (UT := ⊤) (UX := U.1) (UY := g ⁻¹ᵁ U.1) (by simp) (by simp)
    (by simp)).mp (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) U.2)
  have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  rw [LocalResolutionPropertyOfCompletion.appTop_eq_appLE] at hnat
  have h1 : ∀ a₀, (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a₀) =
      (Scheme.ΓSpecIso (CommRingCat.of C)).inv (φ a₀) := fun a₀ => by
    rw [← CommRingCat.comp_apply, ← hnat]; rfl
  obtain ⟨r, hr⟩ := LocalResolutionPropertyOfCompletion.dense_of_isPushout hP (Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv π ^ N}) (fun x => by
    obtain ⟨a₀, ha₀⟩ := H.dense N ((Scheme.ΓSpecIso (CommRingCat.of C)).hom x)
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of A)).inv a₀, ?_⟩
    have h2 : x = (Scheme.ΓSpecIso (CommRingCat.of C)).inv ((Scheme.ΓSpecIso (CommRingCat.of C)).hom x) := by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ha₀
    rw [Ideal.map_span, Set.image_singleton, map_pow]
    erw [h1, h1]
    rw [h2, ← map_sub, ← hc, map_mul, map_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)) t
  refine ⟨r, ?_⟩
  have h3 : Ideal.map (b.appLE ⊤ U.1 le_top).hom (Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv π ^ N}) =
      Ideal.span {sectionsRingHom b U.1 π ^ N} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow]; rfl
  rw [← h3]
  simpa only [Scheme.Hom.appLE_eq_app] using hr

include H hsq in
theorem idealSheaf_descends_of_support_subset_zeroLocus (a : X.IdealSheafData) (ha : (a.support : Set X) ⊆ b'.base ⁻¹' zeroLocus (φ π)) :
    haveI := isAffineHom hsq
    (a.map g).comap g = a := by
  have := isAffineHom hsq
  refine LocalResolutionPropertyOfCompletion.comap_map_eq_of_isAffineHom g a fun U => ?_
  have h1 := ideal_le_radical_of_support_subset (I := (idealSheafSpanSingleton (φ π)).comap b') (J := a) (by rw [support_comap_idealSheafSpanSingleton]; exact ha)
    ⟨g ⁻¹ᵁ U.1, U.2.preimage g⟩
  rw [idealSheafSpanSingleton_comap_ideal] at h1
  obtain ⟨N, hN⟩ := h1 (Ideal.mem_span_singleton_self _)
  refine LocalResolutionPropertyOfCompletion.map_comap_eq_of_dense _ (Ideal.span {sectionsRingHom b U.1 π ^ N}) _ ?_ (exists_sub_app_mem_map_span_pow H hsq U N)
  rw [Ideal.map_span, Set.image_singleton, map_pow, Ideal.span_le, Set.singleton_subset_iff]
  erw [app_sectionsRingHom hsq]
  exact hN

include H hsq in
theorem exists_base_eq_of_mem_zeroLocus (y : S') (hy : b.base y ∈ zeroLocus π) : ∃ x, g.base x = y := by
  obtain ⟨z, hz⟩ := H.onto _ hy
  obtain ⟨x, hx, -⟩ := Scheme.exists_preimage_of_isPullback hsq y z hz.symm
  exact ⟨x, hx⟩

theorem germ_mem_maximalIdeal_iff_not_mem_basicOpen {T : Scheme.{u}} (U : T.Opens) (x : T) (hx : x ∈ U) (s : Γ(T, U)) :
    T.presheaf.germ U x hx s ∈ maximalIdeal (T.presheaf.stalk x) ↔ x ∉ T.basicOpen s := by
  rw [mem_maximalIdeal, mem_nonunits_iff, Scheme.mem_basicOpen]

end

end Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution
