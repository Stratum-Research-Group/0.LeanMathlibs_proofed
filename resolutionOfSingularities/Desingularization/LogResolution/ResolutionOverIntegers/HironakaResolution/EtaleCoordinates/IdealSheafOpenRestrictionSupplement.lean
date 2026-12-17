import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Schemes.SchemeMorphismProperties
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.ClopenSubscheme
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.OpenImmersionAppLE
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.IdealSheafOpenRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothRegular
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.StrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
import Mathlib
namespace Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.IdealSheafOpenRestrictionSupplement
universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

section

private theorem comap_eq_ker_fst {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) :
    I.comap f = (Limits.pullback.fst f I.subschemeι).ker := rfl

private theorem comap_opensι_eq_ker_morphismRestrict {T : Scheme.{u}} (K : T.IdealSheafData)
    (V : T.Opens) : K.comap (Scheme.Opens.ι V) = (K.subschemeι ∣_ V).ker := by
  have h := isPullback_morphismRestrict K.subschemeι V
  have hfac : h.isoPullback.hom ≫ Limits.pullback.fst (Scheme.Opens.ι V) K.subschemeι
      = K.subschemeι ∣_ V := h.isoPullback_hom_fst
  rw [comap_eq_ker_fst, ← hfac, Scheme.Hom.ker_comp_of_isIso]

private theorem image_preimage_opensι_of_le {Y : Scheme.{u}} (V O : Y.Opens) (h : O ≤ V) :
    Scheme.Opens.ι V ''ᵁ (Scheme.Opens.ι V ⁻¹ᵁ O) = O := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
  refine inf_eq_right.mpr ?_
  intro x hx
  show x ∈ Set.range ⇑(Scheme.Opens.ι V).base
  rw [Scheme.Opens.range_ι]
  exact h hx

private theorem ker_app_morphismRestrict {Y T : Scheme.{u}} (m : Y ⟶ T) (V : T.Opens)
    (P : V.toScheme.affineOpens)
    (e : P.1 ≤ Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) :
    RingHom.ker (CommRingCat.Hom.hom ((m ∣_ V).app P.1))
      = Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V)
            (Scheme.Opens.ι V ''ᵁ P.1) P.1 e))
          (RingHom.ker (CommRingCat.Hom.hom (m.app (Scheme.Opens.ι V ''ᵁ P.1)))) := by
  have hpre : Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) = P.1 :=
    (Scheme.Opens.ι V).preimage_image_eq P.1
  have hpre2 : ((m ∣_ V) ⁻¹ᵁ P.1)
      = Scheme.Opens.ι (m ⁻¹ᵁ V) ⁻¹ᵁ (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) := by
    rw [← Scheme.Hom.comp_preimage, ← morphismRestrict_ι, Scheme.Hom.comp_preimage, hpre]
  have hQV : (Scheme.Opens.ι V ''ᵁ P.1) ≤ V := Scheme.Opens.ι_image_le ..
  have hle : m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) ≤ m ⁻¹ᵁ V := fun x hx => hQV hx
  have himg : Scheme.Opens.ι (m ⁻¹ᵁ V) ''ᵁ ((m ∣_ V) ⁻¹ᵁ P.1)
      = m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) := by
    rw [hpre2]
    exact image_preimage_opensι_of_le (m ⁻¹ᵁ V) (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) hle
  have hbij := _root_.AlgebraicGeometry.IsOpenImmersion.bijective_appLE_of_image_eq (Scheme.Opens.ι V)
    (Scheme.Opens.ι V ''ᵁ P.1) P.1 e rfl
  have hinj := (_root_.AlgebraicGeometry.IsOpenImmersion.bijective_appLE_of_image_eq
    (Scheme.Opens.ι (m ⁻¹ᵁ V)) (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1))
    ((m ∣_ V) ⁻¹ᵁ P.1) hpre2.le himg).1
  have hsq : Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e ≫
        (m ∣_ V).app P.1
      = m.app (Scheme.Opens.ι V ''ᵁ P.1) ≫
        Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) hpre2.le := by
    rw [Scheme.Hom.app_eq_appLE (m ∣_ V), Scheme.Hom.app_eq_appLE m,
      Scheme.Hom.appLE_comp_appLE (m ∣_ V) (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1
        ((m ∣_ V) ⁻¹ᵁ P.1) e le_rfl,
      Scheme.Hom.appLE_comp_appLE (Scheme.Opens.ι (m ⁻¹ᵁ V)) m (Scheme.Opens.ι V ''ᵁ P.1)
        (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) le_rfl hpre2.le]
    exact _root_.AlgebraicGeometry.Scheme.Hom.appLE_congr_hom (morphismRestrict_ι m V) _ _ _ _
  have hsqr : ∀ x, (CommRingCat.Hom.hom ((m ∣_ V).app P.1))
        ((CommRingCat.Hom.hom
          (Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e)) x)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) hpre2.le))
        ((CommRingCat.Hom.hom (m.app (Scheme.Opens.ι V ''ᵁ P.1))) x) := by
    intro x
    have h' := congrArg (fun mm => (CommRingCat.Hom.hom mm) x) hsq
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h'
  refine le_antisymm ?_ ?_
  · intro y hy
    rw [RingHom.mem_ker] at hy
    obtain ⟨x, rfl⟩ := hbij.2 y
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker]
    apply hinj
    rw [← hsqr x, hy, map_zero]
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, hsqr x]
    rw [RingHom.mem_ker] at hx
    rw [hx, map_zero]

private theorem exists_generator_basicOpen {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.affineOpens) (s f : Γ(X, U.1)) (hf : f ∈ nonZeroDivisors Γ(X, U.1))
    (hJ : J.ideal U = Ideal.span {f}) :
    ∃ f' : Γ(X, X.basicOpen s), f' ∈ nonZeroDivisors Γ(X, X.basicOpen s) ∧
      J.ideal ⟨X.basicOpen s, U.2.basicOpen s⟩ = Ideal.span {f'} := by
  have hmap := J.map_ideal_basicOpen U s
  rw [hJ, Ideal.map_span, Set.image_singleton] at hmap
  have := U.2.isLocalization_basicOpen s
  refine ⟨_, ?_, hmap.symm⟩
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) Γ(X, X.basicOpen s) hf

private theorem mem_nonZeroDivisors_of_bijective {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Bijective φ) {f : R} (hf : f ∈ nonZeroDivisors R) :
    φ f ∈ nonZeroDivisors S := by
  have hfR : ∀ z : R, z * f = 0 → z = 0 := (mem_nonZeroDivisors_iff.mp hf).2
  have main : ∀ y : S, y * φ f = 0 → y = 0 := by
    intro y hy
    obtain ⟨z, rfl⟩ := hφ.2 y
    have h0 : φ (z * f) = φ 0 := by
      rw [map_mul, hy, map_zero]
    have h1 : z * f = 0 := hφ.1 h0
    rw [hfR z h1, map_zero]
  have main' : ∀ y : S, φ f * y = 0 → y = 0 := by
    intro y hy
    refine main y ?_
    rw [mul_comm]
    exact hy
  exact mem_nonZeroDivisors_iff.mpr ⟨main', main⟩

private theorem image_homOfLE_top {X : Scheme.{u}} (V A : X.Opens) (hAV : A ≤ V) :
    X.homOfLE hAV ''ᵁ (⊤ : A.toScheme.Opens) = Scheme.Opens.ι V ⁻¹ᵁ A := by
  have hmor : X.homOfLE hAV ≫ Scheme.Opens.ι V = Scheme.Opens.ι A := by simp
  have hpt : ∀ w : A.toScheme, (Scheme.Opens.ι V).base ((X.homOfLE hAV).base w)
      = (Scheme.Opens.ι A).base w := by
    intro w
    have h := congrArg (fun m : A.toScheme ⟶ X => ⇑m.base w) hmor
    exact h
  have hcomp : ⇑(Scheme.Opens.ι V).base ∘ ⇑(X.homOfLE hAV).base
      = ⇑(Scheme.Opens.ι A).base := funext hpt
  have hinj : Function.Injective ⇑(Scheme.Opens.ι V).base :=
    (Scheme.Opens.ι V).isEmbedding.injective
  refine le_antisymm ?_ ?_
  · rintro z ⟨w, -, rfl⟩
    have hmem : (Scheme.Opens.ι A).base w ∈ (A : Set X) := by
      rw [← Scheme.Opens.range_ι A]
      exact Set.mem_range_self w
    rw [← hpt w] at hmem
    exact hmem
  · intro z hz
    have hrange : ⇑(Scheme.Opens.ι V).base '' Set.range ⇑(X.homOfLE hAV).base = (A : Set X) := by
      rw [← Set.range_comp, hcomp, Scheme.Opens.range_ι]
    have hzA : (Scheme.Opens.ι V).base z ∈ (A : Set X) := hz
    rw [← hrange] at hzA
    obtain ⟨z', ⟨w, hw⟩, hzz⟩ := hzA
    refine ⟨w, trivial, ?_⟩
    refine hinj ?_
    exact (congrArg (⇑(Scheme.Opens.ι V).base) hw).trans hzz

private theorem isAffineOpen_preimage_opensι {X : Scheme.{u}} (V A : X.Opens)
    (hA : IsAffineOpen A) (hAV : A ≤ V) :
    IsAffineOpen (Scheme.Opens.ι V ⁻¹ᵁ A) := by
  have : IsAffine A.toScheme := hA
  have htop : IsAffineOpen (⊤ : A.toScheme.Opens) := by apply isAffineOpen_top
  have h1 : IsAffineOpen (X.homOfLE hAV ''ᵁ (⊤ : A.toScheme.Opens)) :=
    htop.image_of_isOpenImmersion (X.homOfLE hAV)
  rwa [image_homOfLE_top V A hAV] at h1

private theorem comap_opensι_ideal {X : Scheme.{u}} (K : X.IdealSheafData) (V : X.Opens)
    (P : V.toScheme.affineOpens) (O : X.Opens) (hO : IsAffineOpen O)
    (e : P.1 ≤ Scheme.Opens.ι V ⁻¹ᵁ O) (hOP : Scheme.Opens.ι V ''ᵁ P.1 = O) :
    (K.comap (Scheme.Opens.ι V)).ideal P =
      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V) O P.1 e))
        (K.ideal ⟨O, hO⟩) := by
  subst hOP
  have : QuasiCompact (K.subschemeι ∣_ V) := inferInstance
  have h1 : K.ideal ⟨Scheme.Opens.ι V ''ᵁ P.1, hO⟩
      = RingHom.ker (CommRingCat.Hom.hom (K.subschemeι.app (Scheme.Opens.ι V ''ᵁ P.1))) := by
    rw [← AlgebraicGeometry.Scheme.Hom.ker_apply K.subschemeι
        ⟨Scheme.Opens.ι V ''ᵁ P.1, hO⟩, Scheme.IdealSheafData.ker_subschemeι]
  rw [comap_opensι_eq_ker_morphismRestrict K V,
    AlgebraicGeometry.Scheme.Hom.ker_apply (K.subschemeι ∣_ V) P,
    ker_app_morphismRestrict K.subschemeι V P e, h1]

private theorem isEffectiveCartier_comap_opensι {X : Scheme.{u}} (K : X.IdealSheafData)
    (hK : _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor K) (V : X.Opens) :
    _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (K.comap (Scheme.Opens.ι V)) := by
  intro x
  obtain ⟨Q, hxQ⟩ : ∃ Q : V.toScheme.affineOpens, x ∈ Q.1 := by
    have hx' : x ∈ (⊤ : V.toScheme.Opens) := Set.mem_univ x
    rw [← iSup_affineOpens_eq_top V.toScheme] at hx'
    obtain ⟨Q, hQ⟩ := Opens.mem_iSup.mp hx'
    exact ⟨Q, hQ⟩
  obtain ⟨U₁, f₁, hyU₁, hf₁, hKU₁⟩ := hK ((Scheme.Opens.ι V).base x)
  have hyA₀ : (Scheme.Opens.ι V).base x ∈ Scheme.Opens.ι V ''ᵁ Q.1 := ⟨x, hxQ, rfl⟩
  obtain ⟨s, hsA₀, hys⟩ := U₁.2.exists_basicOpen_le
    (⟨(Scheme.Opens.ι V).base x, hyA₀⟩ : ↥(Scheme.Opens.ι V ''ᵁ Q.1)) hyU₁
  obtain ⟨f, hf, hKbs⟩ := exists_generator_basicOpen K U₁ s f₁ hf₁ hKU₁
  have hAV : X.basicOpen s ≤ V := le_trans hsA₀ (Scheme.Opens.ι_image_le ..)
  have hP : IsAffineOpen (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) :=
    isAffineOpen_preimage_opensι V (X.basicOpen s) (U₁.2.basicOpen s) hAV
  have himgP : Scheme.Opens.ι V ''ᵁ (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) = X.basicOpen s :=
    image_preimage_opensι_of_le V (X.basicOpen s) hAV
  have hbij := _root_.AlgebraicGeometry.IsOpenImmersion.bijective_appLE_of_image_eq (Scheme.Opens.ι V)
    (X.basicOpen s) (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) le_rfl himgP
  refine ⟨⟨Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s, hP⟩,
    (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V) (X.basicOpen s)
      (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) le_rfl)) f, hys, ?_, ?_⟩
  · exact mem_nonZeroDivisors_of_bijective _ hbij hf
  · rw [comap_opensι_ideal K V ⟨Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s, hP⟩ (X.basicOpen s)
      (U₁.2.basicOpen s) le_rfl himgP, hKbs, Ideal.map_span, Set.image_singleton]

theorem _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isBlowupAlongIdealSheaf_morphismRestrict_restrictIdeal {X X' : Scheme.{u}} {π : X' ⟶ X}
    {Z : X.IdealSheafData} (h : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf π Z) (U : X.Opens) :
    _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (π ∣_ U) (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal Z U) := by
  have hcomap : (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal Z U).comap (π ∣_ U)
      = (Z.comap π).comap (Scheme.Opens.ι (π ⁻¹ᵁ U)) := by
    rw [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal_eq_comap_ι, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  refine And.intro ?_ ?_
  · rw [hcomap]
    exact isEffectiveCartier_comap_opensι (Z.comap π) h.1 (π ⁻¹ᵁ U)
  · intro W g hg
    have hg' : _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Z.comap (g ≫ Scheme.Opens.ι U)) := by
      rw [Scheme.IdealSheafData.comap_comp, ← _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal_eq_comap_ι]
      exact hg
    obtain ⟨t, ht, htu⟩ := h.2 W (g ≫ Scheme.Opens.ι U) hg'
    have ht' : t ≫ π = g ≫ Scheme.Opens.ι U := ht
    have hrange : Set.range ⇑t.base ⊆ Set.range ⇑(Scheme.Opens.ι (π ⁻¹ᵁ U)).base := by
      rw [Scheme.Opens.range_ι]
      rintro z ⟨w, rfl⟩
      have hr : (g ≫ Scheme.Opens.ι U).base w ∈ Set.range ⇑(Scheme.Opens.ι U).base :=
        Set.mem_range_self _
      rw [Scheme.Opens.range_ι, ← ht'] at hr
      simpa using hr
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange, ?_, ?_⟩
    · show IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange ≫ (π ∣_ U) = g
      rw [← cancel_mono (Scheme.Opens.ι U), Category.assoc, morphismRestrict_ι,
        ← Category.assoc, IsOpenImmersion.lift_fac]
      exact ht'
    · intro y hy
      have hy' : y ≫ (π ∣_ U) = g := hy
      have hyt : y ≫ Scheme.Opens.ι (π ⁻¹ᵁ U) = t := by
        refine htu _ ?_
        show (y ≫ Scheme.Opens.ι (π ⁻¹ᵁ U)) ≫ π = g ≫ Scheme.Opens.ι U
        rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hy']
      show y = IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange
      rw [← cancel_mono (Scheme.Opens.ι (π ⁻¹ᵁ U)), hyt, IsOpenImmersion.lift_fac]

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.IdealSheafOpenRestrictionSupplement
