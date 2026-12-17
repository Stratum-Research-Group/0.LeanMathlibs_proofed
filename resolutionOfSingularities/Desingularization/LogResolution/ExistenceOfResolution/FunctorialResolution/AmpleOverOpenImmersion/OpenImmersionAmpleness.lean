import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.OpenImmersionAmpleness
open AlgebraicGeometry CategoryTheory

universe u

section

variable {Y' Y : Scheme.{u}} (j : Y' ⟶ Y) [IsOpenImmersion j]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.isIso_appLE_of_image_eq {W : Y'.Opens} {V : Y.Opens} (hV : j ''ᵁ W = V) (e : W ≤ j ⁻¹ᵁ V) :
    IsIso (j.appLE V W e) := by
  subst hV
  rw [← Scheme.Hom.appIso_hom']
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.appLE_presheaf_map_eq (V : Y.Opens) (s : Γ(Y, V)) (W : Y.Opens) (hW : W ≤ V) (W' : Y'.Opens)
    (h' : W' ≤ j ⁻¹ᵁ W) :
    (j.appLE W W' h').hom (Y.presheaf.map (homOfLE hW).op s)
      = Y'.presheaf.map (homOfLE (fun _ hx => hW (h' hx) : W' ≤ j ⁻¹ᵁ V)).op (j.app V s) := by
  change (Y.presheaf.map (homOfLE hW).op ≫ j.appLE W W' h').hom s
    = (j.app V ≫ Y'.presheaf.map (homOfLE (fun _ hx => hW (h' hx) : W' ≤ j ⁻¹ᵁ V)).op).hom s
  rw [Scheme.Hom.map_appLE]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.ideal_pow_comap_eq_map (L : Y.IdealSheafData) (n : ℕ) (W : Y.affineOpens) (W' : Y'.affineOpens)
    (h' : (W' : Y'.Opens) ≤ j ⁻¹ᵁ (W : Y.Opens)) :
    ((L.comap j) ^ n).ideal W' = ((L ^ n).ideal W).map (j.appLE W W' h').hom := by
  simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE L j W W' h', Ideal.map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.image_le_of_le_preimage {W' : Y'.Opens} {V : Y.Opens} (h : W' ≤ j ⁻¹ᵁ V) : j ''ᵁ W' ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  exact h hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.le_preimage_image (W' : Y'.Opens) : W' ≤ j ⁻¹ᵁ (j ''ᵁ W') := by
  rw [Scheme.Hom.preimage_image_eq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.app_mem_ideal_sections_pow_comap (L : Y.IdealSheafData) (n : ℕ) (V : Y.Opens) (s : Γ(Y, V))
    (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) V) : j.app V s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections ((L.comap j) ^ n) (j ⁻¹ᵁ V) := by
  intro W' hW'
  let W : Y.affineOpens := ⟨j ''ᵁ W'.1, W'.2.image_of_isOpenImmersion j⟩
  have hWV : W.1 ≤ V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.image_le_of_le_preimage j hW'
  have hle : W'.1 ≤ j ⁻¹ᵁ W.1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.le_preimage_image j W'.1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.ideal_pow_comap_eq_map j L n W W' hle, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.appLE_presheaf_map_eq j V s W.1 hWV W'.1 hle]
  exact Ideal.mem_map_of_mem _ (hs W hWV)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.generator_locus_le_preimage (L : Y.IdealSheafData) (n : ℕ) (V : Y.Opens) (s : Γ(Y, V)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus ((L.comap j) ^ n) (j ⁻¹ᵁ V) (j.app V s) ≤ j ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) V s := by
  refine iSup_le fun W' => iSup_le fun hW' => iSup_le fun heq => ?_
  let W : Y.affineOpens := ⟨j ''ᵁ W'.1, W'.2.image_of_isOpenImmersion j⟩
  have hWV : W.1 ≤ V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.image_le_of_le_preimage j hW'
  have hle : W'.1 ≤ j ⁻¹ᵁ W.1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.le_preimage_image j W'.1
  have hiso := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.isIso_appLE_of_image_eq j (rfl : j ''ᵁ W'.1 = W.1) hle
  have hbij : Function.Bijective (j.appLE W.1 W'.1 hle).hom :=
    ConcreteCategory.bijective_of_isIso (j.appLE W.1 W'.1 hle)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.ideal_pow_comap_eq_map j L n W W' hle, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.appLE_presheaf_map_eq j V s W.1 hWV W'.1 hle, ← Set.image_singleton,
    ← Ideal.map_span] at heq
  have heq' : (L ^ n).ideal W = Ideal.span {Y.presheaf.map (homOfLE hWV).op s} := by
    have := congrArg (Ideal.comap (j.appLE W.1 W'.1 hle).hom) heq
    rwa [Ideal.comap_map_of_bijective _ hbij, Ideal.comap_map_of_bijective _ hbij] at this
  have hWnv : W.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) V s :=
    le_iSup_of_le W (le_iSup_of_le hWV (le_iSup_of_le heq' le_rfl))
  intro x hx
  exact hWnv (hle hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.preimage_generator_locus_le (L : Y.IdealSheafData) (n : ℕ) (V : Y.Opens) (s : Γ(Y, V)) :
    j ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) V s ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus ((L.comap j) ^ n) (j ⁻¹ᵁ V) (j.app V s) := by
  intro x hx
  obtain ⟨W, hx1⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨hWV, hx2⟩ := TopologicalSpace.Opens.mem_iSup.mp hx1
  obtain ⟨heq, hxW⟩ := TopologicalSpace.Opens.mem_iSup.mp hx2
  obtain ⟨W', hxW', hle⟩ := _root_.AlgebraicGeometry.Scheme.exists_affineOpens_mem_le (U := j ⁻¹ᵁ W.1) hxW
  have hW'V : W'.1 ≤ j ⁻¹ᵁ V := fun _ hy => hWV (hle hy)
  have heq' : ((L.comap j) ^ n).ideal W' =
      Ideal.span {Y'.presheaf.map (homOfLE hW'V).op (j.app V s)} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.ideal_pow_comap_eq_map j L n W W' hle, heq, Ideal.map_span, Set.image_singleton,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.appLE_presheaf_map_eq j V s W.1 hWV W'.1 hle]
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨W', TopologicalSpace.Opens.mem_iSup.mpr ⟨hW'V,
    TopologicalSpace.Opens.mem_iSup.mpr ⟨heq', hxW'⟩⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.generator_locus_pow_comap_app (L : Y.IdealSheafData) (n : ℕ) (V : Y.Opens) (s : Γ(Y, V)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus ((L.comap j) ^ n) (j ⁻¹ᵁ V) (j.app V s) = j ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) V s :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.generator_locus_le_preimage j L n V s) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.preimage_generator_locus_le j L n V s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.ample_over_open_immersion : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleRestrictsToOpen.{u} := by
  intro Y' Y X j _ f L hqc hL
  obtain ⟨hEC, _, hB⟩ := hL
  refine ⟨_root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hEC j, hqc, ?_⟩
  intro U O y hyO hOU
  have hjO : j.base y ∈ j ''ᵁ O := ⟨y, hyO, rfl⟩
  have hjOU : j ''ᵁ O ≤ f ⁻¹ᵁ U.1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.image_le_of_le_preimage j hOU
  obtain ⟨n, hn, s, hs, hy, hle, haff⟩ := hB U (j ''ᵁ O) (j.base y) hjO hjOU
  refine ⟨n, hn, j.app _ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.app_mem_ideal_sections_pow_comap j L n _ s hs, ?_⟩
  change y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus ((L.comap j) ^ n) (j ⁻¹ᵁ (f ⁻¹ᵁ U.1)) (j.app _ s) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus ((L.comap j) ^ n) (j ⁻¹ᵁ (f ⁻¹ᵁ U.1)) (j.app _ s) ≤ O ∧
      IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus ((L.comap j) ^ n) (j ⁻¹ᵁ (f ⁻¹ᵁ U.1)) (j.app _ s))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.generator_locus_pow_comap_app j L n _ s]
  have hrange : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) (f ⁻¹ᵁ U.1) s ≤ j.opensRange := by
    intro z hz
    obtain ⟨w, _, hw⟩ := hle hz
    exact ⟨w, hw⟩
  refine ⟨hy, ?_, haff.preimage_of_isOpenImmersion j hrange⟩
  intro x hx
  have hx' : x ∈ j ⁻¹ᵁ (j ''ᵁ O) := hle hx
  rwa [Scheme.Hom.preimage_image_eq] at hx'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverOpenImmersion.OpenImmersionAmpleness
