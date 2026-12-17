import Desingularization.FunctorialResolution.Ingredients.CartierNormalizationProperties
import Desingularization.FunctorialResolution.ColonIdealSheaves.Localization
import Desingularization.FunctorialResolution.NormalizedBlowupIdeals.IntegralClosurePowers
import Desingularization.FunctorialResolution.BlowupLifting.EffectiveCartierPowers
import Desingularization.FunctorialResolution.NormalityUnderSmoothMaps
import Desingularization.FunctorialResolution.Ingredients.NormalizationSections
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.ColonIdealSheaves

open Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.IntegralClosurePowers

theorem le_preimage_top {N W : Scheme.{u}} (f : N ⟶ W) (V : N.Opens) : V ≤ f ⁻¹ᵁ (⊤ : W.Opens) := by
  simp

theorem comap_ideal_of_top_ideal_sheaf {N W : Scheme.{u}} [IsAffine W] (f : N ⟶ W) (J : Ideal Γ(W, ⊤))
    (V : N.affineOpens) :
    ((Scheme.IdealSheafData.ofIdealTop J).comap f).ideal V =
      J.map (f.appLE ⊤ V.1 (le_preimage_top f V.1)).hom := by
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ f ⟨⊤, isAffineOpen_top W⟩ V (le_preimage_top f V.1),
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map]
  congr 1
  ext x
  simp

theorem map_le_of_mem_integralClosure {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (hloc : ∀ (m : Ideal B) [m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m))
    (𝔞 𝔎 : Ideal A) (hicl : ∀ x ∈ 𝔎, x ∈ integralClosureSet 𝔞) {t : B} (ht : t ∈ nonZeroDivisors B)
    (hV : 𝔞.map φ = Ideal.span {t}) : 𝔎.map φ ≤ Ideal.span {t} := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  have h1 : φ x ∈ integralClosureIdeal (Ideal.span {t} * ⊤) := by
    rw [Ideal.mul_top, ← hV]
    exact Desingularization.FunctorialResolution.IdealIntegralClosure.map_mem_integralClosure_map φ 𝔞 (hicl x hx)
  rw [Desingularization.FunctorialResolution.NormalizedBlowupIdeals.integralClosureIdeal_span_mul hloc ht] at h1
  exact Ideal.mem_comap.2 ((Ideal.mul_le.2 fun a ha b _ => Ideal.mul_mem_right b _ ha) h1)

theorem eq_span_mul_colon {B : Type u} [CommRing B] {K : Ideal B} {t : B} (hK : K ≤ Ideal.span {t}) :
    K = Ideal.span {t} * K.colon ((Ideal.span {t} : Ideal B) : Set B) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 (hK hx)
    have hy : y ∈ K.colon ((Ideal.span {t} : Ideal B) : Set B) := by
      rw [Submodule.mem_colon]
      intro s hs
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hs
      rw [smul_eq_mul, show y * (c * t) = c * (y * t) by ring]
      exact K.mul_mem_left c hx
    rw [show y * t = t * y by ring]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hy
  · rw [Ideal.mul_le]
    intro a ha z hz
    rw [Submodule.mem_colon] at hz
    have := hz a ha
    rwa [smul_eq_mul, mul_comm] at this

end Desingularization.FunctorialResolution.ColonIdealSheaves

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.IntegralClosurePowers Desingularization.FunctorialResolution.ColonIdealSheaves

private theorem germ_appLE_top {N W : Scheme.{u}} (f : N ⟶ W) (V : N.Opens) (y : N) (hy : y ∈ V) (a : Γ(W, ⊤)) :
    (N.presheaf.germ V y hy).hom ((f.appLE ⊤ V (le_preimage_top f V)).hom a) =
      (N.presheaf.germ (f ⁻¹ᵁ ⊤) y (by simp)).hom ((f.app ⊤).hom a) := by
  rw [Scheme.Hom.appLE]
  simp only [CommRingCat.comp_apply]
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]

theorem principal_colon_factorization : Desingularization.FunctorialResolution.Ingredients.ResidualIdealOfIntegralDependence.{u} := by
  intro N W _ f 𝔞 𝔎 n hNoeth hNorm hEC hK
  have : IsLocallyNoetherian N := hNoeth
  choose U g hxU hg hUg using hEC
  have hA : ∀ x, 𝔞.map (f.appLE ⊤ (U x).1 (le_preimage_top f _)).hom = Ideal.span {g x} := fun x =>
    (comap_ideal_of_top_ideal_sheaf f 𝔞 (U x)).symm.trans (hUg x)
  have hAn : ∀ x, (𝔞 ^ n).map (f.appLE ⊤ (U x).1 (le_preimage_top f _)).hom = Ideal.span {g x ^ n} := by
    intro x
    rw [Ideal.map_pow, hA x, Ideal.span_singleton_pow]
  have hgn : ∀ x, g x ^ n ∈ nonZeroDivisors Γ(N, (U x).1) := fun x => pow_mem (hg x) n
  have hLU : ∀ x, ((Scheme.IdealSheafData.ofIdealTop (𝔞 ^ n)).comap f).ideal (U x) = Ideal.span {g x ^ n} :=
    fun x => (comap_ideal_of_top_ideal_sheaf f _ (U x)).trans (hAn x)
  have hKle : ∀ x, ((Scheme.IdealSheafData.ofIdealTop 𝔎).comap f).ideal (U x) ≤ Ideal.span {g x ^ n} := by
    intro x
    rw [comap_ideal_of_top_ideal_sheaf]
    exact map_le_of_mem_integralClosure _ (Desingularization.FunctorialResolution.IntegralClosurePowers.isNormal_localization_maximal_sections
      hNorm (U x).2) (𝔞 ^ n) 𝔎 hK (hgn x) (hAn x)
  have hcov : ⨆ x, ((U x : N.affineOpens) : N.Opens) = ⊤ :=
    eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxU x⟩
  refine ⟨colonIdealSheaf ((Scheme.IdealSheafData.ofIdealTop 𝔎).comap f)
    ((Scheme.IdealSheafData.ofIdealTop (𝔞 ^ n)).comap f),
    fun x => ⟨U x, g x ^ n, hxU x, hgn x, hLU x⟩, ?_, ?_⟩
  · apply Scheme.IdealSheafData.ext_of_iSup_eq_top U hcov
    intro x
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, colonIdealSheaf_ideal, hLU x]
    exact eq_span_mul_colon (hKle x)
  · intro y hy H
    set V := U y with hV
    set g0 := g y ^ n with hg0
    set ι := (N.presheaf.germ V.1 y (hxU y)).hom with hι
    set KK := colonIdealSheaf ((Scheme.IdealSheafData.ofIdealTop 𝔎).comap f)
      ((Scheme.IdealSheafData.ofIdealTop (𝔞 ^ n)).comap f) with hKK
    have hzl := (Scheme.IdealSheafData.mem_support_iff_of_mem (hxU y)).1 hy
    rw [Scheme.mem_zeroLocus_iff] at hzl
    have hC : (KK.ideal V).map ι ≤ IsLocalRing.maximalIdeal (N.presheaf.stalk y) := by
      rw [Ideal.map_le_iff_le_comap]
      intro s hs
      have h1 := hzl s hs
      rw [Scheme.mem_basicOpen _ s y (hxU y)] at h1
      exact (IsLocalRing.mem_maximalIdeal _).2 h1
    have := (hNorm y).1
    have ht0 : ι g0 ≠ 0 := by
      intro h0
      let pt : V.1 := ⟨y, hxU y⟩
      let _ := TopCat.Presheaf.algebra_section_stalk N.presheaf pt
      have := V.2.isLocalization_stalk pt
      obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff
        (V.2.primeIdealOf pt).asIdeal.primeCompl (N.presheaf.stalk (pt : N)) g0).1 h0
      have hm0 : (m : Γ(N, V.1)) = 0 := (mem_nonZeroDivisors_iff.1 (hgn y)).2 _ hm
      exact m.2 (hm0 ▸ Ideal.zero_mem _)
    have ht : ι g0 ∈ nonZeroDivisors (N.presheaf.stalk y) := mem_nonZeroDivisors_of_ne_zero ht0
    have hW := isAffineOpen_top W
    let qt : (⊤ : W.Opens) := ⟨f y, trivial⟩
    let _ := TopCat.Presheaf.algebra_section_stalk W.presheaf qt
    have := hW.isLocalization_stalk qt
    let e := IsLocalization.algEquiv (hW.primeIdealOf qt).asIdeal.primeCompl
      (Localization.AtPrime (hW.primeIdealOf qt).asIdeal) (W.presheaf.stalk (qt : W))
    let ψ : Localization.AtPrime (hW.primeIdealOf qt).asIdeal →+* N.presheaf.stalk y :=
      (f.stalkMap y).hom.comp e.toRingHom
    have hψ : ψ.comp (algebraMap Γ(W, ⊤) (Localization.AtPrime (hW.primeIdealOf qt).asIdeal)) =
        ι.comp (f.appLE ⊤ V.1 (le_preimage_top f _)).hom := by
      ext a
      simp only [RingHom.comp_apply, ψ, hι]
      rw [germ_appLE_top]
      have h1 : e.toRingHom (algebraMap _ _ a) = (W.presheaf.germ ⊤ (f y) trivial).hom a :=
        e.commutes a
      rw [h1]
      exact Scheme.Hom.germ_stalkMap_apply f ⊤ y trivial a
    have hAθ : (𝔞 ^ n).map (ι.comp (f.appLE ⊤ V.1 (le_preimage_top f _)).hom) = Ideal.span {ι g0} := by
      rw [← Ideal.map_map, hAn y, Ideal.map_span, Set.image_singleton]
    have hKKV : KK.ideal V = (((Scheme.IdealSheafData.ofIdealTop 𝔎).comap f).ideal V).colon
        ((Ideal.span {g0} : Ideal Γ(N, V.1)) : Set Γ(N, V.1)) := by
      rw [hKK, colonIdealSheaf_ideal, hLU y]
    have hKθ : 𝔎.map (ι.comp (f.appLE ⊤ V.1 (le_preimage_top f _)).hom) =
        Ideal.span {ι g0} * (KK.ideal V).map ι := by
      rw [← Ideal.map_map, ← comap_ideal_of_top_ideal_sheaf f 𝔎 V, hKKV]
      conv_lhs => rw [eq_span_mul_colon (hKle y)]
      rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]
    have hle : (𝔞 ^ n).map (ι.comp (f.appLE ⊤ V.1 (le_preimage_top f _)).hom) ≤
        integralClosureIdeal (𝔎.map (ι.comp (f.appLE ⊤ V.1 (le_preimage_top f _)).hom)) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      have h1 : algebraMap Γ(W, ⊤) (Localization.AtPrime (hW.primeIdealOf qt).asIdeal) a ∈
          integralClosureSet ((𝔞 ^ n).map (algebraMap Γ(W, ⊤) (Localization.AtPrime (hW.primeIdealOf qt).asIdeal))) :=
        Desingularization.FunctorialResolution.IdealIntegralClosure.mem_integralClosure_of_mem _
          (Ideal.mem_map_of_mem _ ha)
      have h1' := (Set.ext_iff.1 H _).2 h1
      have h2 := Desingularization.FunctorialResolution.IdealIntegralClosure.map_mem_integralClosure_map ψ _ h1'
      rw [Ideal.map_map, hψ] at h2
      have e2 : (ι.comp (f.appLE ⊤ V.1 (le_preimage_top f _)).hom) a =
          ψ (algebraMap Γ(W, ⊤) (Localization.AtPrime (hW.primeIdealOf qt).asIdeal) a) := by
        rw [← RingHom.comp_apply ψ, hψ]
      rw [Ideal.mem_comap, e2]
      exact h2
    have hmem : ι g0 ∈ integralClosureSet (Ideal.span {ι g0} * (KK.ideal V).map ι) := by
      rw [← hKθ]
      exact hle (hAθ ▸ Ideal.mem_span_singleton_self _)
    exact not_mem_integralClosure_span_mul ht hC (IsLocalRing.maximalIdeal.isMaximal _).ne_top hmem

end Desingularization.FunctorialResolution
