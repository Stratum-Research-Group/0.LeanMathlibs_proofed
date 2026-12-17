import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.FunctorialResolution.BlowupLifting.EffectiveCartierPowers
import Desingularization.FunctorialResolution.IntegralClosurePowers.PullbackOfIntegralClosurePowers
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup

universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupIdeals

section

variable {R : Type u} [CommRing R]

theorem localization_mk_eq_zero_iff' {A : Type u} [CommRing A] {M : Submonoid A} (x : A)
    (s : ↥M) : Localization.mk x s = (0 : Localization M) ↔ ∃ c : ↥M, (c : A) * x = 0 := by
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_eq_zero_iff x s

theorem chartRingHom_mem_nonZeroDivisors (I : Ideal R) (a : ↥I) {t : R} (ht : t ∈ nonZeroDivisors R) :
    Desingularization.Blowup.chartRingHom I a t ∈
      nonZeroDivisors (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I a)) := by
  have key : ∀ z : HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I a),
      Desingularization.Blowup.chartRingHom I a t * z = 0 → z = 0 := by
    intro z hz
    have hz' : HomogeneousLocalization.val (Desingularization.Blowup.chartRingHom I a t * z) = 0 := by
      rw [hz, HomogeneousLocalization.val_zero]
    rw [HomogeneousLocalization.val_mul,
      show HomogeneousLocalization.val (Desingularization.Blowup.chartRingHom I a t) =
        Localization.mk ((Desingularization.Blowup.reesDegreeZeroEquiv I t : ↥(reesAlgebra I)))
          (1 : ↥(Submonoid.powers (Desingularization.Blowup.reesGenerator I a))) from rfl,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul,
      localization_mk_eq_zero_iff'] at hz'
    obtain ⟨c, hc⟩ := hz'
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Desingularization.Blowup.reesGenerator I a ^ m = (c : ↥(reesAlgebra I)) := c.2
    rw [← hm] at hc
    have hP : Desingularization.Blowup.reesGenerator I a ^ m * HomogeneousLocalization.num z = 0 := by
      apply Subtype.ext
      have h1 := congrArg (fun p : ↥(reesAlgebra I) => (p : Polynomial R)) hc
      push_cast [Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe] at h1
      push_cast
      set P : Polynomial R := ((Desingularization.Blowup.reesGenerator I a : ↥(reesAlgebra I)) : Polynomial R) ^ m *
        ((HomogeneousLocalization.num z : ↥(reesAlgebra I)) : Polynomial R) with hPdef
      have h2 : Polynomial.C t * P = 0 := by rw [hPdef, ← h1]; ring
      ext n
      have h3 := congrArg (fun q : Polynomial R => q.coeff n) h2
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h3
      simp only [Polynomial.coeff_zero]
      exact (mem_nonZeroDivisors_iff.mp ht).2 _ (by rw [mul_comm]; exact h3)
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero,
      HomogeneousLocalization.eq_num_div_den z, localization_mk_eq_zero_iff']
    exact ⟨⟨Desingularization.Blowup.reesGenerator I a ^ m, Submonoid.pow_mem _ (Submonoid.mem_powers _) m⟩, hP⟩
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun z hz => key z ((mul_comm (Desingularization.Blowup.chartRingHom I a t) z).trans hz)⟩

theorem comap_toSpec_ideal_chart_span (I : Ideal R) (a : ↥I) (t : R)
    (hW : IsAffineOpen (Desingularization.Blowup.affineBlowupChart I a ''ᵁ ⊤)) :
    ((Desingularization.Blowup.specIdealSheaf (Ideal.span {t})).comap (Desingularization.Blowup.AffineBlowup.toSpec I)).ideal ⟨_, hW⟩ =
      Ideal.span {(Desingularization.Blowup.chartSectionsIso I a).hom.hom (Desingularization.Blowup.chartRingHom I a t)} := by
  have hcomp := congrArg CommRingCat.Hom.hom (Desingularization.Blowup.chartRingHom_comp_chartSectionsIso_hom I a)
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hcomp
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE (Desingularization.Blowup.specIdealSheaf _) (Desingularization.Blowup.AffineBlowup.toSpec I)
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ ⟨_, hW⟩
      (le_top.trans_eq (Scheme.Hom.preimage_top (Desingularization.Blowup.AffineBlowup.toSpec I)).symm),
    Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_map, ← hcomp, ← Ideal.map_map, Ideal.map_span,
    Set.image_singleton, Ideal.map_span, Set.image_singleton]

theorem isEffectiveCartier_comap_toSpec_span (I : Ideal R) {t : R} (ht : t ∈ nonZeroDivisors R) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Desingularization.Blowup.specIdealSheaf (Ideal.span {t})).comap (Desingularization.Blowup.AffineBlowup.toSpec I)) := by
  intro x
  obtain ⟨a, hx⟩ : ∃ a : ↥I, x ∈ Set.range (Desingularization.Blowup.affineBlowupChart I a).base :=
    ⟨(Desingularization.Blowup.affineBlowupAffineOpenCover I).idx x, (Desingularization.Blowup.affineBlowupAffineOpenCover I).covers x⟩
  have hW := (isAffineOpen_top (Spec (CommRingCat.of
      (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I a))))).image_of_isOpenImmersion
      (Desingularization.Blowup.affineBlowupChart I a)
  refine ⟨⟨_, hW⟩, (Desingularization.Blowup.chartSectionsIso I a).hom.hom (Desingularization.Blowup.chartRingHom I a t), ?_, ?_,
    comap_toSpec_ideal_chart_span I a t hW⟩
  · obtain ⟨y, hy⟩ := hx
    exact ⟨y, trivial, hy⟩
  · exact Desingularization.Blowup.map_mem_nonZeroDivisors_of_iso (Desingularization.Blowup.chartSectionsIso I a) (chartRingHom_mem_nonZeroDivisors I a ht)

end

theorem isEffectiveCartier_comap_of_isBlowup_of_affine_principal {Y B : Scheme.{u}} [IsAffine Y] {q : B ⟶ Y} {M L : Y.IdealSheafData}
    (hq : Desingularization.Blowup.IsBlowupAlongIdealSheaf q M) {t : Γ(Y, ⊤)} (ht : t ∈ nonZeroDivisors Γ(Y, ⊤))
    (hL : L.ideal ⟨⊤, isAffineOpen_top Y⟩ = Ideal.span {t}) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (L.comap q) := by
  let e := Y.isoSpec
  have h1 := hq.comp_iso_hom e
  obtain ⟨J, hJ⟩ : ∃ J : Ideal Γ(Y, ⊤), Desingularization.Blowup.specIdealSheaf J = M.comap e.inv := by
    refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of Γ(Y, ⊤))).hom.hom
      ((M.comap e.inv).ideal ⟨⊤, isAffineOpen_top _⟩), ?_⟩
    refine Scheme.IdealSheafData.ext_of_isAffine ?_
    rw [Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id,
      CommRingCat.hom_id]
    exact Ideal.map_id _
  rw [← hJ] at h1
  obtain ⟨φ, hφ⟩ := h1.exists_iso (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec J)
  let ι : Γ(Y, ⊤) ≅ Γ(Spec Γ(Y, ⊤), ⊤) :=
    { hom := e.inv.appTop, inv := e.hom.appTop,
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, Scheme.Hom.id_appTop]
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id, Scheme.Hom.id_appTop] }
  let s : Γ(Y, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of Γ(Y, ⊤))).hom.hom (ι.hom.hom t)
  have hs : s ∈ nonZeroDivisors Γ(Y, ⊤) :=
    Desingularization.Blowup.map_mem_nonZeroDivisors_of_iso (Scheme.ΓSpecIso (CommRingCat.of Γ(Y, ⊤)))
      (Desingularization.Blowup.map_mem_nonZeroDivisors_of_iso ι ht)
  have hLs : L.comap e.inv = Desingularization.Blowup.specIdealSheaf (Ideal.span {s}) := by
    refine Scheme.IdealSheafData.ext_of_isAffine ?_
    rw [Desingularization.Blowup.specIdealSheaf_ideal_top, Scheme.IdealSheafData.comap_ideal_top_eq_map_appTop, hL,
      Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    congr 2
    show _ = (Scheme.ΓSpecIso (CommRingCat.of Γ(Y, ⊤))).inv.hom
      ((Scheme.ΓSpecIso (CommRingCat.of Γ(Y, ⊤))).hom.hom (ι.hom.hom t))
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  have hcomp : L.comap q =
      ((Desingularization.Blowup.specIdealSheaf (Ideal.span {s})).comap (Desingularization.Blowup.AffineBlowup.toSpec J)).comap φ.hom := by
    rw [← hLs, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      hφ, Category.assoc, e.hom_inv_id, Category.comp_id]
  rw [hcomp]
  exact (isEffectiveCartier_comap_toSpec_span J hs).comap_of_isOpenImmersion φ.hom

theorem isEffectiveCartier_comap_of_isBlowup {X B : Scheme.{u}} {p : B ⟶ X} {M L : X.IdealSheafData}
    (hp : Desingularization.Blowup.IsBlowupAlongIdealSheaf p M) (hL : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor L) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (L.comap p) := by
  choose V t hxV ht hVt using hL
  refine Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.of_isOpenImmersion_cover (L.comap p)
    (fun b : B => (p ⁻¹ᵁ (V (p.base b)).1).toScheme) (fun b => (p ⁻¹ᵁ (V (p.base b)).1).ι)
    (fun b => ⟨b, ?_⟩) (fun b => ?_)
  · rw [Scheme.Opens.range_ι]
    exact hxV (p.base b)
  · set W := (V (p.base b)).1 with hWdef
    have hWa : IsAffineOpen W := (V (p.base b)).2
    have : IsAffine W := hWa
    have e1 : (L.comap p).comap (p ⁻¹ᵁ W).ι = (L.comap W.ι).comap (p ∣_ W) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
    rw [e1]
    have eW : (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W := by simp
    haveI : IsIso (W.ι.appLE W ⊤ eW) :=
      Desingularization.FunctorialResolution.IntegralClosurePowers.isIso_appLE_of_image_eq W.ι W (Scheme.Opens.ι_image_top W) eW
    have hL' : (L.comap W.ι).ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {(W.ι.appLE W ⊤ eW).hom (t (p.base b))} := by
      rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE L W.ι (V (p.base b)) ⟨⊤, isAffineOpen_top _⟩ eW,
        hVt, Ideal.map_span, Set.image_singleton]
    exact isEffectiveCartier_comap_of_isBlowup_of_affine_principal (hp.restrict W) (Desingularization.Blowup.map_mem_nonZeroDivisors_of_iso
      (asIso (W.ι.appLE W ⊤ eW)) (ht (p.base b))) hL'

theorem isBlowup_of_isBlowup_mul_of_isEffectiveCartier {X X' : Scheme.{u}} {f : X' ⟶ X} {L M : X.IdealSheafData}
    (hL : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor L) (h : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong f (L * M)) :
    Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong f M := by
  have hq : Desingularization.Blowup.IsBlowupAlongIdealSheaf (Desingularization.Blowup.blowup.proj M) M := Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj M
  have hLq := isEffectiveCartier_comap_of_isBlowup hq hL
  have hLMq : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor ((L * M).comap (Desingularization.Blowup.blowup.proj M)) := by
    rw [Scheme.IdealSheafData.comap_mul]
    exact Desingularization.FunctorialResolution.BlowupLifting.isEffectiveCartier_mul hLq hq.1
  obtain ⟨u, hu, -⟩ := h.2 _ _ hLMq
  have hMf : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (M.comap f) := by
    have := h.1
    rw [Scheme.IdealSheafData.comap_mul] at this
    exact Desingularization.FunctorialResolution.BlowupLifting.isEffectiveCartier_right_of_mul this
  obtain ⟨v, hv, -⟩ := hq.2 _ _ hMf
  have hvu : v ≫ u = 𝟙 X' := by
    obtain ⟨k, -, hk⟩ := h.2 X' f h.1
    rw [hk (v ≫ u) (by show (v ≫ u) ≫ f = f; rw [Category.assoc, hu, hv]),
      hk (𝟙 X') (Category.id_comp f)]
  refine ⟨hMf, fun T g hg => ?_⟩
  obtain ⟨k, hk, hkuniq⟩ := hq.2 T g hg
  refine ⟨k ≫ u, by show (k ≫ u) ≫ f = g; rw [Category.assoc, hu, hk], fun k₂ hk₂ => ?_⟩
  have hk₂' : k₂ ≫ f = g := hk₂
  have h2 : k₂ ≫ v = k := hkuniq _ (by show (k₂ ≫ v) ≫ Desingularization.Blowup.blowup.proj M = g; rw [Category.assoc, hv, hk₂'])
  rw [← h2, Category.assoc, hvu, Category.comp_id]

end Desingularization.FunctorialResolution.NormalizedBlowupIdeals
