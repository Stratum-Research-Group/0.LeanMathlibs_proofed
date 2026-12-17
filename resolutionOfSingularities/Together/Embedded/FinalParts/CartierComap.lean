import Mathlib
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Together.Embedded.FinalParts.Defs
import Together.Embedded.PLeaves.FirstBlowup

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded

open Desingularization

private lemma cartierComap_germ_ne_zero {Y : Scheme.{u}} (U : Y.affineOpens) {f : Γ(Y, U.1)}
    (hf : f ∈ nonZeroDivisors Γ(Y, U.1)) (y : Y) (hy : y ∈ U.1) :
    Y.presheaf.germ U.1 y hy f ≠ 0 := by
  intro h0
  letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨y, hy⟩ : U.1)
  have := U.2.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨⟨m, hm⟩, hmf⟩ := (IsLocalization.map_eq_zero_iff
    (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl (Y.presheaf.stalk y) f).mp h0
  have hm0 : m = 0 := (mem_nonZeroDivisors_iff_right.mp hf) m hmf
  exact hm (by rw [hm0]; exact Ideal.zero_mem _)

private lemma cartierComap_isIso_stalkMap {W Y : Scheme.{u}} {p : W ⟶ Y} {J : Y.IdealSheafData}
    (hp : IsBlowup p J) (w : W) (hw : p w ∉ J.support) : IsIso (p.stalkMap w) := by
  let O : Y.Opens := ⟨(J.support : Set Y)ᶜ, J.support.isClosed.isOpen_compl⟩
  have : IsIso (p ∣_ O) := isIso_morphismRestrict_of_isBlowup hp O (fun x hx => hx)
  have : IsOpenImmersion ((p ⁻¹ᵁ O).ι ≫ p) := by rw [← morphismRestrict_ι]; infer_instance
  let w' : (p ⁻¹ᵁ O).toScheme := ⟨w, hw⟩
  have h1 : IsIso (((p ⁻¹ᵁ O).ι ≫ p).stalkMap w') :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 w'
  rw [Scheme.Hom.stalkMap_comp] at h1
  have : IsIso ((p ⁻¹ᵁ O).ι.stalkMap w') :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (p ⁻¹ᵁ O).ι)).2 w'
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (p.stalkMap ((p ⁻¹ᵁ O).ι w')) ((p ⁻¹ᵁ O).ι.stalkMap w')
    inferInstance h1

private lemma cartierComap_germ_appLE {W Y : Scheme.{u}} (p : W ⟶ Y) (U : Y.Opens) (V : W.Opens)
    (e : V ≤ p ⁻¹ᵁ U) (f : Γ(Y, U)) (v : W) (hv : v ∈ V) :
    W.presheaf.germ V v hv (p.appLE U V e f) =
      p.stalkMap v (Y.presheaf.germ U (p v) (show p v ∈ U from e hv) f) := by
  rw [Scheme.Hom.germ_stalkMap_apply p U v (show p v ∈ U from e hv) f]
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]

theorem cartierComapOfBlowupRegular : CartierComapOfBlowupRegular.{u} := by
  intro Y W _ D J p hD hp hW w
  obtain ⟨U, f, hyU, hf, hDU⟩ := hD (p w)
  obtain ⟨V', hV'aff, hwV', hV'le⟩ :=
    (Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens W)) (show w ∈ p ⁻¹ᵁ U.1 from hyU)
  let V : W.affineOpens := ⟨V', hV'aff⟩
  have e : V.1 ≤ p ⁻¹ᵁ U.1 := hV'le
  let g : Γ(W, V.1) := p.appLE U.1 V.1 e f
  have hint : interior ((J.comap p).support : Set W) = ∅ :=
    interior_support_eq_empty_of_isEffectiveCartier' hp.1

  have hgerm : ∀ v (hv : v ∈ V.1), W.presheaf.germ V.1 v hv g ≠ 0 := by
    intro v hv h0
    have h0' : W.presheaf.germ V.1 v hv g = W.presheaf.germ V.1 v hv 0 := by rw [h0, map_zero]
    obtain ⟨O, hvO, iU, iV, hres⟩ := TopCat.Presheaf.germ_eq W.presheaf v hv hv g 0 h0'
    have hzero : ∀ o (ho : o ∈ O), W.presheaf.germ V.1 o (iU.le ho) g = 0 := by
      intro o ho
      rw [← TopCat.Presheaf.germ_res_apply W.presheaf iU o ho, hres, map_zero, map_zero]
    obtain ⟨o, hoO, hoJ⟩ : ∃ o ∈ (O : Set W), o ∉ ((J.comap p).support : Set W) := by
      by_contra hcon
      push Not at hcon
      have hmem : v ∈ interior ((J.comap p).support : Set W) :=
        mem_interior.mpr ⟨O, hcon, O.isOpen, hvO⟩
      rw [hint] at hmem
      exact hmem
    have hpo : p o ∉ J.support := fun h => hoJ (Scheme.IdealSheafData.mem_support_comap.mpr h)
    have := cartierComap_isIso_stalkMap hp o hpo
    have hinj := (ConcreteCategory.bijective_of_isIso (p.stalkMap o)).1
    have h1 := hzero o hoO
    rw [cartierComap_germ_appLE p U.1 V.1 e f o (iU.le hoO)] at h1
    exact cartierComap_germ_ne_zero U hf (p o) (e (iU.le hoO)) (hinj (h1.trans (map_zero _).symm))
  refine ⟨V, g, hwV', ?_, ?_⟩
  · rw [mem_nonZeroDivisors_iff_right]
    intro h hh
    refine TopCat.Presheaf.section_ext W.sheaf V.1 h 0 fun v hv => ?_
    have : IsRegularLocalRing (W.presheaf.stalk v) := hW v
    have h2 : W.presheaf.germ V.1 v hv h * W.presheaf.germ V.1 v hv g = 0 := by
      rw [← map_mul, hh, map_zero]
    change W.presheaf.germ V.1 v hv h = W.presheaf.germ V.1 v hv 0
    rw [map_zero]
    exact (mul_eq_zero.mp h2).resolve_right (hgerm v hv)
  · rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE D p U V e, hDU, Ideal.map_span,
      Set.image_singleton]

end Together.Embedded
