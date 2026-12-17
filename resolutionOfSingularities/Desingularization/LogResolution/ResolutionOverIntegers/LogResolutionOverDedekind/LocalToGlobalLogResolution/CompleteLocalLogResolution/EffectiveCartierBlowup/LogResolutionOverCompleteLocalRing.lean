import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.PowerSeriesLogResolutionDefs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace SpecIdealSheaf

section

variable {R S : Type u} [CommRing R] [CommRing S]

open Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup in
set_option backward.isDefEq.respectTransparency false in
theorem sectionsRingHom_specMap_top (φ : R →+* S) :
    Desingularization.Blowup.sectionsRingHom (Spec.map (CommRingCat.ofHom φ)) ⊤ =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.comp φ := by
  ext r
  rw [Desingularization.Blowup.sectionsRingHom_apply, ← CommRingCat.comp_apply]
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  simp only [Scheme.Hom.appLE, Scheme.Hom.appTop] at h ⊢
  simp
  exact (congrArg (fun g => (CommRingCat.Hom.hom g) r) h).symm

open Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup in
theorem comap_specIdealSheaf_specMap (φ : R →+* S) (I : Ideal R) :
    (Desingularization.Blowup.specIdealSheaf I).comap (Spec.map (CommRingCat.ofHom φ)) = Desingularization.Blowup.specIdealSheaf (I.map φ) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Desingularization.Blowup.comap_specIdealSheaf_ideal, Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_map]
  exact congrArg (Ideal.map · I) (sectionsRingHom_specMap_top φ)

open Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup in
theorem specIdealSheaf_mono {I J : Ideal R} (h : I ≤ J) : Desingularization.Blowup.specIdealSheaf I ≤ Desingularization.Blowup.specIdealSheaf J := by
  apply Scheme.IdealSheafData.le_of_isAffine
  rw [Desingularization.Blowup.specIdealSheaf_ideal_top, Desingularization.Blowup.specIdealSheaf_ideal_top]
  exact Ideal.map_mono h

end

theorem exists_comp_spec_quotient_eq_of_natCast_eq_zero {A : Type u} [CommRing A] (p : ℕ) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (hp : (p : Γ(X, ⊤)) = 0) :
    ∃ f' : X ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {(p : A)})),
      f' ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : A)}))) = f := by
  let K : Ideal A := Ideal.span {(p : A)}
  let ψ := ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop).hom
  have hψp : ψ p = 0 := by rw [map_natCast]; exact hp
  have hKψ : ∀ a ∈ K, ψ a = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton'] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [map_mul, hψp, mul_zero]
  let ψ' : A ⧸ K →+* Γ(X, ⊤) := Ideal.Quotient.lift K ψ hKψ
  have hψ' : ψ'.comp (Ideal.Quotient.mk K) = ψ := by ext a; rfl
  refine ⟨X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ'), ?_⟩
  have hg0 : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) = f := by
    have h := Scheme.toSpecΓ_naturality f
    have : CommRingCat.ofHom ψ = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop := rfl
    rw [this, Spec.map_comp, ← Category.assoc, ← h, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  rw [← hg0, ← hψ']
  simp only [Category.assoc, ← Spec.map_comp]
  rfl

end SpecIdealSheaf

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SpecIdealSheaf Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup in
theorem existsLogResolutionOverCompleteLocal_of_powerSeries (hC : ExistsSurjPowerSeriesModP.{u}) (h0 : ExistsLogResolutionOverPowerSeries.{u}) : ExistsLogResolutionOverCompleteLocal.{u} := by
  intro p _ A _ _ _ hA _ hff X f _ _ hX hp E hE hmE m D hD hL V hV
  obtain ⟨κ, _, _, m₀, φ, hfr, hφs, hφX⟩ := hC p A hA hff
  obtain ⟨f', hf'⟩ := exists_comp_spec_quotient_eq_of_natCast_eq_zero p f hp
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have : LocallyOfFiniteType (f' ≫ Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {(p : A)})))) := by rw [hf']; infer_instance
  have : LocallyOfFiniteType f' := locallyOfFiniteType_of_comp f'
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : A)}))))
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ)) :=
    IsClosedImmersion.spec_of_surjective _ hφs
  have hmk : (Desingularization.Blowup.specIdealSheaf (maximalIdeal A)).comap f
      = (Desingularization.Blowup.specIdealSheaf ((maximalIdeal A).map (Ideal.Quotient.mk (Ideal.span {(p : A)})))).comap f' := by
    rw [← hf', Scheme.IdealSheafData.comap_comp, comap_specIdealSheaf_specMap]
  refine h0 p κ hfr m₀ X (f' ≫ Spec.map (CommRingCat.ofHom φ)) hX E hE (fun i => ?_) m D hD hL V hV
  rw [Scheme.IdealSheafData.comap_comp, comap_specIdealSheaf_specMap]
  refine le_trans ?_ (hmk ▸ hmE)
  apply Scheme.IdealSheafData.comap_mono
  apply specIdealSheaf_mono
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  exact hφX i

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
