import Desingularization.FunctorialResolution.ChartRegularity.ChartMaps
import Desingularization.FunctorialResolution.ChartRegularity.StalkIsomorphisms
import Desingularization.FunctorialResolution.ColonIdealSheaves.PrincipalColonFactorization
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.PrimeSpanHeight.SpanOfRegularParameters
namespace Desingularization.FunctorialResolution.ChartRegularity.PointsOverCharts
open AlgebraicGeometry CategoryTheory

universe u

section

private theorem exists_local_equation_of_closed_set {N Y : Scheme.{u}} (ν : N ⟶ Y) {V' : N.Opens} (hV' : IsAffineOpen V')
    (Q : PrimeSpectrum Γ(N, V')) (hn : hV'.fromSpec Q ∈ V') (B : Set Y)
    (zY : Y.presheaf.stalk (ν (hV'.fromSpec Q)))
    (hB : ∀ (x' : Y) (h : x' ⤳ ν (hV'.fromSpec Q)), x' ∈ B ↔ ¬ IsUnit (Y.presheaf.stalkSpecializes h zY))
    (sv tv : Γ(N, V')) (ht : tv ∉ Q.asIdeal)
    (hst : ν.stalkMap (hV'.fromSpec Q) zY * N.presheaf.germ V' _ hn tv = N.presheaf.germ V' _ hn sv)
    (P : PrimeSpectrum Γ(N, V')) (hPQ : P ≤ Q) :
    ν (hV'.fromSpec P) ∈ B ↔ sv ∈ P.asIdeal := by
  have hspec : hV'.fromSpec P ⤳ hV'.fromSpec Q :=
    ((PrimeSpectrum.le_iff_specializes P Q).1 hPQ).map hV'.fromSpec.continuous
  have hP' : hV'.fromSpec P ∈ V' := by
    have h1 : hV'.fromSpec P ∈ Set.range hV'.fromSpec := Set.mem_range_self _
    rwa [hV'.range_fromSpec] at h1
  rw [hB _ (ν.base.hom.map_specializes hspec), ← isUnit_map_iff (ν.stalkMap (hV'.fromSpec P)).hom,
    Scheme.Hom.stalkSpecializes_stalkMap_apply ν _ _ hspec]
  have e1 := congrArg (N.presheaf.stalkSpecializes hspec) hst
  rw [map_mul, TopCat.Presheaf.germ_stalkSpecializes_apply, TopCat.Presheaf.germ_stalkSpecializes_apply] at e1
  have hmemb : ∀ f : Γ(N, V'), hV'.fromSpec P ∈ N.basicOpen f ↔ f ∉ P.asIdeal := fun f => by
    rw [← PrimeSpectrum.mem_basicOpen, ← hV'.fromSpec_preimage_basicOpen]
    rfl
  have hut : IsUnit (N.presheaf.germ V' _ hP' tv) :=
    (Scheme.mem_basicOpen _ _ _ hP').1 ((hmemb tv).2 fun h => ht (hPQ h))
  have key : IsUnit (N.presheaf.stalkSpecializes hspec (ν.stalkMap (hV'.fromSpec Q) zY)) ↔
      IsUnit (N.presheaf.germ V' _ hP' sv) := by
    rw [← e1, IsUnit.mul_iff]
    exact ⟨fun h => ⟨h, hut⟩, fun h => h.1⟩
  rw [key, ← Scheme.mem_basicOpen _ _ _ hP', hmemb, not_not]

theorem _root_.Desingularization.FunctorialResolution.ChartRegularity.fromSpec_mem_basicOpen {N X : Scheme.{u}} [IsAffine X] (π : N ⟶ X) {V' : N.Opens} (hV' : IsAffineOpen V')
    {T : Type u} [CommRing T] [Algebra Γ(X, ⊤) T] (Φ : Γ(N, V') ≃+* T)
    (hΦ : ∀ r, Φ ((π.appLE ⊤ V' (le_top.trans_eq (Scheme.Hom.preimage_top π).symm)).hom r) = algebraMap Γ(X, ⊤) T r)
    (𝔓 : Ideal T) [𝔓.IsPrime] (g : Γ(X, ⊤)) (hg : algebraMap Γ(X, ⊤) T g ∉ 𝔓) :
    π (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩) ∈ X.basicOpen g := by
  have hsQ : (π.appLE ⊤ V' (le_top.trans_eq (Scheme.Hom.preimage_top π).symm)).hom g ∉ 𝔓.comap Φ := by
    rw [Ideal.mem_comap, hΦ]
    exact hg
  have h1 : (⟨𝔓.comap Φ, inferInstance⟩ : PrimeSpectrum Γ(N, V')) ∈ PrimeSpectrum.basicOpen
      ((π.appLE ⊤ V' (le_top.trans_eq (Scheme.Hom.preimage_top π).symm)).hom g) :=
    (PrimeSpectrum.mem_basicOpen _ _).mpr hsQ
  rw [← hV'.fromSpec_preimage_basicOpen] at h1
  have hpt : hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩ ∈
      N.basicOpen ((π.appLE ⊤ V' (le_top.trans_eq (Scheme.Hom.preimage_top π).symm)).hom g) := h1
  rw [Scheme.basicOpen_appLE] at hpt
  exact hpt.2

private theorem exists_stalk_ringEquiv_localization {N : Scheme.{u}} {V' : N.Opens} (hV' : IsAffineOpen V') {T : Type u} [CommRing T]
    (Φ : Γ(N, V') ≃+* T) (𝔓 : Ideal T) [𝔓.IsPrime] (hn : hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩ ∈ V') :
    ∃ e : N.presheaf.stalk (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩) ≃+* Localization.AtPrime 𝔓,
      ∀ s, e (N.presheaf.germ V' _ hn s) = algebraMap T _ (Φ s) := by
  letI : Algebra Γ(N, V') (N.presheaf.stalk (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩)) :=
    TopCat.Presheaf.algebra_section_stalk N.presheaf ⟨_, hn⟩
  haveI : IsLocalization.AtPrime (N.presheaf.stalk (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩)) (𝔓.comap Φ) :=
    hV'.isLocalization_stalk' _ hn
  have hmapQ : (𝔓.comap Φ).primeCompl.map (Φ : Γ(N, V') ≃+* T).toMonoidHom = 𝔓.primeCompl := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      refine ⟨Φ.symm y, ?_, by simp⟩
      show Φ.symm y ∉ 𝔓.comap Φ
      rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
      exact hy
  refine ⟨(IsLocalization.algEquiv (𝔓.comap Φ).primeCompl _
    (Localization.AtPrime (𝔓.comap Φ))).toRingEquiv.trans (IsLocalization.ringEquivOfRingEquiv _ _ Φ hmapQ),
    fun s => ?_⟩
  show IsLocalization.ringEquivOfRingEquiv _ _ Φ hmapQ
    (IsLocalization.algEquiv (𝔓.comap Φ).primeCompl _ (Localization.AtPrime (𝔓.comap Φ))
      (algebraMap Γ(N, V') _ s)) = _
  rw [AlgEquiv.commutes, IsLocalization.ringEquivOfRingEquiv_eq]

private theorem isLocalization_comp_ringEquiv {S T : Type u} [CommRing S] [CommRing T] (Φ : S ≃+* T) (𝔓 : Ideal T) [𝔓.IsPrime] :
    letI := ((algebraMap T (Localization.AtPrime 𝔓)).comp (Φ : S →+* T)).toAlgebra
    IsLocalization (𝔓.comap Φ).primeCompl (Localization.AtPrime 𝔓) := by
  letI := ((algebraMap T (Localization.AtPrime 𝔓)).comp (Φ : S →+* T)).toAlgebra
  have hmapQ : (𝔓.comap Φ).primeCompl.map (Φ : S ≃+* T).toMonoidHom = 𝔓.primeCompl := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      refine ⟨Φ.symm y, ?_, by simp⟩
      show Φ.symm y ∉ 𝔓.comap Φ
      rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
      exact hy
  exact IsLocalization.isLocalization_of_algEquiv (𝔓.comap Φ).primeCompl
    (AlgEquiv.ofRingEquiv (f := IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (𝔓.comap Φ))
      (Localization.AtPrime 𝔓) Φ hmapQ) fun x => IsLocalization.ringEquivOfRingEquiv_eq hmapQ x)

private theorem map_ideal_eq_pow_mul_vanishingIdeal {N Y X : Scheme.{u}} [IsAffine X] (ν : N ⟶ Y) (p : Y ⟶ X) {V' : N.Opens}
    (hV' : IsAffineOpen V') {T : Type u} [CommRing T] [Algebra Γ(X, ⊤) T] (Φ : Γ(N, V') ≃+* T)
    (hΦ : ∀ r, Φ (((ν ≫ p).appLE ⊤ V' (le_top.trans_eq (Scheme.Hom.preimage_top (ν ≫ p)).symm)).hom r) =
      algebraMap Γ(X, ⊤) T r)
    {C : Type u} [CommRing C] [Algebra T C] [Algebra Γ(X, ⊤) C] [IsScalarTower Γ(X, ⊤) T C]
    (B : Set Y) (hB : IsClosed B) (I J : Ideal Γ(X, ⊤)) (d : ℕ)
    (hcol : (Scheme.IdealSheafData.ofIdealTop I).comap (ν ≫ p) =
      ((Scheme.IdealSheafData.ofIdealTop J).comap (ν ≫ p)) ^ d * _root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (ν ⁻¹' B)) :
    I.map (algebraMap Γ(X, ⊤) C) = (J.map (algebraMap Γ(X, ⊤) C)) ^ d *
      (PrimeSpectrum.vanishingIdeal (hV'.fromSpec ⁻¹' (ν ⁻¹' B))).map
        ((algebraMap T C).comp (Φ : Γ(N, V') →+* T)) := by
  have hcomp : ∀ K : Ideal Γ(X, ⊤),
      (K.map ((ν ≫ p).appLE ⊤ V' (le_top.trans_eq (Scheme.Hom.preimage_top (ν ≫ p)).symm)).hom).map
        ((algebraMap T C).comp (Φ : Γ(N, V') →+* T)) = K.map (algebraMap Γ(X, ⊤) C) := by
    intro K
    rw [Ideal.map_map]
    congr 1
    ext x
    show algebraMap T C (Φ _) = _
    rw [hΦ, ← IsScalarTower.algebraMap_apply]
  have h1 := congrArg (fun K => K.ideal ⟨V', hV'⟩) hcol
  simp only [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow, Pi.mul_apply, Pi.pow_apply,
    _root_.Desingularization.FunctorialResolution.ColonIdealSheaves.comap_ideal_of_top_ideal_sheaf, _root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal, Scheme.IdealSheafData.vanishingIdeal_ideal,
    (hB.preimage ν.continuous).closure_eq] at h1
  rw [← hcomp, ← hcomp, h1, Ideal.map_mul, Ideal.map_pow]
  rfl

theorem _root_.Desingularization.FunctorialResolution.ChartRegularity.isMonomialRegular_at_stalk {N Y X : Scheme.{u}} [IsAffine X] (ν : N ⟶ Y) (p : Y ⟶ X) {V' : N.Opens}
    (hV' : IsAffineOpen V') {T : Type u} [CommRing T] [Algebra Γ(X, ⊤) T] (Φ : Γ(N, V') ≃+* T)
    (hΦ : ∀ r, Φ (((ν ≫ p).appLE ⊤ V' (le_top.trans_eq (Scheme.Hom.preimage_top (ν ≫ p)).symm)).hom r) =
      algebraMap Γ(X, ⊤) T r)
    (𝔓 : Ideal T) [𝔓.IsPrime] (𝔞 : Ideal Γ(X, ⊤)) (f : Γ(X, ⊤))
    (hT : 𝔞.map (algebraMap Γ(X, ⊤) T) = Ideal.span {algebraMap Γ(X, ⊤) T f}) {r : ℕ}
    (𝔡 : Fin r → Ideal Γ(X, ⊤)) (d : ℕ) (B : Fin r → Set Y) (hB : ∀ D, IsClosed (B D))
    (hcol : ∀ D, (Scheme.IdealSheafData.ofIdealTop (𝔡 D)).comap (ν ≫ p) =
      ((Scheme.IdealSheafData.ofIdealTop 𝔞).comap (ν ≫ p)) ^ d * _root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (ν ⁻¹' B D))
    (hstk : IsIso (ν.stalkMap (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩)))
    (hreg : IsRegularLocalRing (Y.presheaf.stalk (ν (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩)))) (m : ℕ)
    (zY : Fin m → Y.presheaf.stalk (ν (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩)))
    (hzY : Ideal.span (Set.range zY) = IsLocalRing.maximalIdeal _)
    (hdimY : ringKrullDim (Y.presheaf.stalk (ν (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩))) = m)
    (τ : ∀ D, ν (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩) ∈ B D → Fin m)
    (hτ : ∀ D D' h h', τ D h = τ D' h' → D = D')
    (hτB : ∀ D h (x' : Y) (hx : x' ⤳ ν (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩)),
      x' ∈ B D ↔ ¬ IsUnit (Y.presheaf.stalkSpecializes hx (zY (τ D h)))) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular (C := Localization.AtPrime 𝔓) 𝔞 𝔡 d := by
  have hn : hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩ ∈ V' := by
    have h1 : hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩ ∈ Set.range hV'.fromSpec := Set.mem_range_self _
    rwa [hV'.range_fromSpec] at h1
  obtain ⟨e, he⟩ := exists_stalk_ringEquiv_localization hV' Φ 𝔓 hn
  letI : Algebra Γ(N, V') (Localization.AtPrime 𝔓) :=
    ((algebraMap T (Localization.AtPrime 𝔓)).comp (Φ : Γ(N, V') →+* T)).toAlgebra
  haveI : IsLocalization.AtPrime (Localization.AtPrime 𝔓) (𝔓.comap Φ) := isLocalization_comp_ringEquiv Φ 𝔓
  let E : Y.presheaf.stalk (ν (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩)) ≃+* Localization.AtPrime 𝔓 :=
    (asIso (ν.stalkMap (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩))).commRingCatIsoToRingEquiv.trans e
  have hE : ∀ x, E x = e (ν.stalkMap _ x) := fun x => rfl
  haveI hregC : IsRegularLocalRing (Localization.AtPrime 𝔓) := IsRegularLocalRing.of_ringEquiv E
  have hzC := _root_.Desingularization.FunctorialResolution.ChartRegularity.span_range_ringEquiv_eq_maximalIdeal E zY hzY
  have hdimC : ringKrullDim (Localization.AtPrime 𝔓) = m := (ringKrullDim_eq_of_ringEquiv E).symm.trans hdimY
  have hZcl : ∀ D, IsClosed (hV'.fromSpec ⁻¹' (ν ⁻¹' B D)) := fun D =>
    ((hB D).preimage ν.continuous).preimage hV'.fromSpec.continuous
  have hid : ∀ D, (𝔡 D).map (algebraMap Γ(X, ⊤) (Localization.AtPrime 𝔓)) =
      (𝔞.map (algebraMap Γ(X, ⊤) (Localization.AtPrime 𝔓))) ^ d *
        (PrimeSpectrum.vanishingIdeal (hV'.fromSpec ⁻¹' (ν ⁻¹' B D))).map
          (algebraMap Γ(N, V') (Localization.AtPrime 𝔓)) := fun D =>
    map_ideal_eq_pow_mul_vanishingIdeal ν p hV' Φ hΦ (C := Localization.AtPrime 𝔓) (B D) (hB D) (𝔡 D) 𝔞 d (hcol D)
  have ha : 𝔞.map (algebraMap Γ(X, ⊤) (Localization.AtPrime 𝔓)) =
      Ideal.span {algebraMap Γ(X, ⊤) (Localization.AtPrime 𝔓) f} := by
    rw [IsScalarTower.algebraMap_eq Γ(X, ⊤) T (Localization.AtPrime 𝔓), ← Ideal.map_map, hT, Ideal.map_span,
      Set.image_singleton]
    rfl
  refine _root_.Desingularization.FunctorialResolution.ChartRegularity.isMonomialRegular_of_regularSystem 𝔞 𝔡 d hregC _ m (fun i => E (zY i)) hzC hdimC ha
    (fun D => ν (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩) ∈ B D) τ hτ (fun D h => ?_) (fun D h => ?_)
  · obtain ⟨⟨sv, tv⟩, hmk⟩ := IsLocalization.mk'_surjective (𝔓.comap Φ).primeCompl (E (zY (τ D h)))
    have hstC : E (zY (τ D h)) * algebraMap Γ(N, V') (Localization.AtPrime 𝔓) tv =
        algebraMap Γ(N, V') (Localization.AtPrime 𝔓) sv := by
      rw [← hmk]
      exact IsLocalization.mk'_spec _ _ _
    have hst : ν.stalkMap (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩) (zY (τ D h)) *
        N.presheaf.germ V' _ hn tv = N.presheaf.germ V' _ hn sv := by
      apply e.injective
      rw [map_mul, he, he, ← hE]
      exact hstC
    have hu : IsUnit (algebraMap Γ(N, V') (Localization.AtPrime 𝔓) tv) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ (𝔓.comap Φ) tv).2 tv.2
    have hspan : Ideal.span {E (zY (τ D h))} =
        Ideal.span {algebraMap Γ(N, V') (Localization.AtPrime 𝔓) sv} := by
      rw [← hstC, Ideal.span_singleton_mul_right_unit hu]
    have hprime : (Ideal.span {algebraMap Γ(N, V') (Localization.AtPrime 𝔓) sv}).IsPrime := by
      rw [← hspan]
      have := _root_.Desingularization.NormalCrossings.CoordinateIdeals.isPrime_span_image hzC hdimC {τ D h}
      simpa using this
    have hv : (PrimeSpectrum.vanishingIdeal (hV'.fromSpec ⁻¹' (ν ⁻¹' B D))).map
        (algebraMap Γ(N, V') (Localization.AtPrime 𝔓)) =
          Ideal.span {algebraMap Γ(N, V') (Localization.AtPrime 𝔓) sv} :=
      _root_.Desingularization.FunctorialResolution.ChartRegularity.map_vanishingIdeal_eq_span (𝔓.comap Φ) _ (hZcl D) sv hprime
        (fun P hPQ => exists_local_equation_of_closed_set ν hV' ⟨𝔓.comap Φ, inferInstance⟩ hn (B D) (zY (τ D h)) (hτB D h) sv tv tv.2 hst
          P hPQ)
    rw [hid D, ha, hv, ← hspan]
  · have hv : (PrimeSpectrum.vanishingIdeal (hV'.fromSpec ⁻¹' (ν ⁻¹' B D))).map
        (algebraMap Γ(N, V') (Localization.AtPrime 𝔓)) = ⊤ :=
      _root_.Desingularization.FunctorialResolution.ChartRegularity.map_vanishingIdeal_eq_top_of_not_mem (𝔓.comap Φ) _ (hZcl D) h
    rw [hid D, ha, hv, Ideal.mul_top]

end

end Desingularization.FunctorialResolution.ChartRegularity.PointsOverCharts
