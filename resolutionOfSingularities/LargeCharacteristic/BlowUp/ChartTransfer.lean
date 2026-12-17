import LargeCharacteristic.Stage.Basic
import LargeCharacteristic.BlowUp.Properties
import LargeCharacteristic.BlowUp.Stalks

universe u

open CategoryTheory AlgebraicGeometry

namespace LargeCharacteristic.BlowUp

private theorem chartTransfer_fromSpec_mem {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (Q : PrimeSpectrum Γ(X, V)) : hV.fromSpec (Q : Spec Γ(X, V)) ∈ (V : Set X) := by
  have h : hV.fromSpec (Q : Spec Γ(X, V)) ∈ Set.range hV.fromSpec := ⟨_, rfl⟩
  rwa [hV.range_fromSpec] at h

private theorem chartTransfer_primeIdealOf_fromSpec {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) (Q : PrimeSpectrum Γ(X, V)) :
    hV.primeIdealOf ⟨_, chartTransfer_fromSpec_mem hV Q⟩ = Q :=
  hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, chartTransfer_fromSpec_mem hV Q⟩)

private theorem chartTransfer_mem_primesIn_iff {X : Scheme.{u}} (U₀ : Set X) (U : X.affineOpens)
    (Q : PrimeSpectrum Γ(X, U)) :
    Q.asIdeal ∈ primesIn U₀ U ↔ U.2.fromSpec (Q : Spec Γ(X, U)) ∈ U₀ := by
  constructor
  · rintro ⟨x, hx, hQ⟩
    have : U.2.primeIdealOf x = Q := PrimeSpectrum.ext hQ
    rw [← this]
    convert hx using 1
    exact IsAffineOpen.fromSpec_primeIdealOf _ x
  · intro hQ
    exact ⟨⟨_, chartTransfer_fromSpec_mem U.2 Q⟩, hQ,
      congrArg PrimeSpectrum.asIdeal (chartTransfer_primeIdealOf_fromSpec U.2 Q)⟩

private theorem chartTransfer_prod {ι R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S ≃+* T) (s : Finset ι) (a : ι → R) :
    ∏ i ∈ s, ψ (φ (a i)) = ψ (φ (∏ i ∈ s, a i)) := by
  rw [map_prod, map_prod]

private theorem chartTransfer_span_map {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] (E : R ≃+* S) {m : ℕ} (x : Fin m → R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R) :
    Ideal.span (Set.range fun i => E (x i)) = IsLocalRing.maximalIdeal S := by
  have hmax := IsLocalRing.map_maximalIdeal_of_surjective E.toRingHom E.surjective
  rw [← hmax, ← hx, Ideal.map_span, ← Set.range_comp]
  rfl

theorem regular_snc_of_charts {X W : Scheme.{u}} {J : X.IdealSheafData} {π : W ⟶ X}
    (hπ : IsBlowUp J π) (U₀ : X.Opens)
    (h : ∀ (U : X.affineOpens) (g : J.ideal U)
      (P : Ideal (blowUpChart (J.ideal U) (g : Γ(X, U)))) [P.IsPrime],
      IsRegularLocalRing (Localization.AtPrime P) ∧
        ∃ (m : ℕ) (a : Fin m → blowUpChart (J.ideal U) (g : Γ(X, U))) (S : Finset (Fin m)),
          Ideal.span (Set.range fun i => algebraMap _ (Localization.AtPrime P) (a i)) =
            IsLocalRing.maximalIdeal (Localization.AtPrime P) ∧
          ringKrullDim (Localization.AtPrime P) = (m : WithBot ℕ∞) ∧
          ∀ P' : Ideal (blowUpChart (J.ideal U) (g : Γ(X, U))), P'.IsPrime → P' ≤ P →
            (P'.comap (algebraMap Γ(X, U) (blowUpChart (J.ideal U) (g : Γ(X, U)))) ∈
                primesIn (U₀ : Set X) U ↔ ∏ i ∈ S, a i ∉ P')) :
    IsRegularScheme W ∧
      ∀ w : W, IsRegularLocalRing (W.presheaf.stalk w) ∧
        ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (S : Finset (Fin m)),
          Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (W.presheaf.stalk w) ∧
          ringKrullDim (W.presheaf.stalk w) = (m : WithBot ℕ∞) ∧
          ∀ (w' : W) (h : w' ⤳ w),
            (w' ∈ π ⁻¹ᵁ U₀ ↔ IsUnit ((W.presheaf.stalkSpecializes h).hom (∏ i ∈ S, z i))) := by
  classical
  have key : ∀ w : W, IsRegularLocalRing (W.presheaf.stalk w) ∧
      ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (S : Finset (Fin m)),
        Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (W.presheaf.stalk w) ∧
        ringKrullDim (W.presheaf.stalk w) = (m : WithBot ℕ∞) ∧
        ∀ (w' : W) (h : w' ⤳ w),
          (w' ∈ π ⁻¹ᵁ U₀ ↔ IsUnit ((W.presheaf.stalkSpecializes h).hom (∏ i ∈ S, z i))) := by
    intro w
    obtain ⟨V, hV, hxV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := π w) (U := (⊤ : X.Opens)) trivial
    let U : X.affineOpens := ⟨V, hV⟩
    obtain ⟨ι, hι, hιπ, hcov⟩ := isBlowUp_charts hπ U
    have hw : w ∈ π ⁻¹ᵁ (U : X.Opens) := hxV
    rw [← hcov Set.univ (by rw [Set.image_univ, Subtype.range_coe, Ideal.span_eq])] at hw
    simp only [TopologicalSpace.Opens.mem_iSup] at hw
    obtain ⟨g, -, P, rfl⟩ := hw
    have hιg : IsOpenImmersion (ι g) := hι g
    have hspec := stalk_isOpenImmersion_spec (ι g)
    obtain ⟨e, he⟩ := hspec
    have hPp : P.asIdeal.IsPrime := P.isPrime
    let A0 : CommRingCat.{u} := CommRingCat.of (blowUpChart (J.ideal U) (g : Γ(X, U)))
    have hcl : IsRegularLocalRing (Localization.AtPrime P.asIdeal) ∧
        ∃ (m : ℕ) (a : Fin m → A0) (S : Finset (Fin m)),
          Ideal.span (Set.range fun i => algebraMap A0 (Localization.AtPrime P.asIdeal) (a i)) =
            IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal) ∧
          ringKrullDim (Localization.AtPrime P.asIdeal) = (m : WithBot ℕ∞) ∧
          ∀ P' : Ideal A0, P'.IsPrime → P' ≤ P.asIdeal →
            (P'.comap (algebraMap Γ(X, U) (blowUpChart (J.ideal U) (g : Γ(X, U)))) ∈
                primesIn (U₀ : Set X) U ↔ ∏ i ∈ S, a i ∉ P') := @h U g P.asIdeal hPp
    obtain ⟨hreg, m, a, S, hspan, hdim, hsnc⟩ := hcl
    let E := (e P).commRingCatIsoToRingEquiv
    refine ⟨IsRegularLocalRing.of_ringEquiv E.symm, m,
      fun i => E.symm (algebraMap A0 (Localization.AtPrime P.asIdeal) (a i)), S, ?_, ?_, ?_⟩
    · exact chartTransfer_span_map E.symm _ hspan
    · rw [ringKrullDim_eq_of_ringEquiv E, hdim]
    · intro w' hw'
      have hgen := exists_le_of_specializes_isOpenImmersion (ι g) P w' hw'
      obtain ⟨P', hP'le, rfl⟩ := hgen
      have hP'p : P'.asIdeal.IsPrime := P'.isPrime
      have hc := he P P' hP'le (∏ i ∈ S, a i)
      have hprod := chartTransfer_prod (algebraMap A0 (Localization.AtPrime P.asIdeal)) E.symm S a
      have hu : IsUnit ((W.presheaf.stalkSpecializes hw').hom
            (∏ i ∈ S, E.symm (algebraMap A0 (Localization.AtPrime P.asIdeal) (a i)))) ↔
          IsUnit (algebraMap A0 (Localization.AtPrime P'.asIdeal) (∏ i ∈ S, a i)) := by
        let E' := (e P').commRingCatIsoToRingEquiv
        have h2 : E' ((W.presheaf.stalkSpecializes hw').hom
            (∏ i ∈ S, E.symm (algebraMap A0 (Localization.AtPrime P.asIdeal) (a i)))) =
            algebraMap A0 (Localization.AtPrime P'.asIdeal) (∏ i ∈ S, a i) :=
          (congrArg (fun x => E' ((W.presheaf.stalkSpecializes hw').hom x)) hprod).trans hc
        exact (isUnit_map_iff E' _).symm.trans (Iff.of_eq (congrArg IsUnit h2))
      have hloc : IsUnit (algebraMap A0 (Localization.AtPrime P'.asIdeal) (∏ i ∈ S, a i)) ↔
          ∏ i ∈ S, a i ∉ P'.asIdeal :=
        IsLocalization.AtPrime.isUnit_to_map_iff _ _ _
      have hmemU : (ι g) (P' : Spec A0) ∈ π ⁻¹ᵁ U₀ ↔
          P'.asIdeal.comap (algebraMap Γ(X, U) (blowUpChart (J.ideal U) (g : Γ(X, U)))) ∈
            primesIn (U₀ : Set X) U := by
        have h1 : π ((ι g) (P' : Spec A0)) = U.2.fromSpec ((Spec.map (CommRingCat.ofHom
            (algebraMap Γ(X, U) (blowUpChart (J.ideal U) (g : Γ(X, U)))))) (P' : Spec A0)) := by
          have := congrArg (fun f => f (P' : Spec A0)) (hιπ g)
          exact this
        show π ((ι g) (P' : Spec A0)) ∈ (U₀ : Set X) ↔ _
        exact (Iff.of_eq (congrArg (· ∈ (U₀ : Set X)) h1)).trans
          (chartTransfer_mem_primesIn_iff (U₀ : Set X) U
            ((Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U)
              (blowUpChart (J.ideal U) (g : Γ(X, U)))))) (P' : Spec A0))).symm
      exact hmemU.trans ((hsnc P'.asIdeal hP'p hP'le).trans (hloc.symm.trans hu.symm))
  exact ⟨fun w => (key w).1, key⟩

private theorem chartTransfer_cartier_spec {R B : CommRingCat.{u}} (ψ : R ⟶ B) (I : Ideal R) (f : B)
    (hI : I.map ψ.hom = Ideal.span {f}) (hf : f ∈ nonZeroDivisors B) :
    IsEffectiveCartier ((specIdealSheaf I).comap (Spec.map ψ)) := by
  intro x
  have htot : (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top).op ≫
      (Spec.map ψ).appLE ⊤ ⊤ (by simp) = ψ ≫ (Scheme.ΓSpecIso B).inv := by
    simp [Scheme.Hom.appLE]
    rfl
  refine ⟨⟨⊤, isAffineOpen_top _⟩, trivial, (Scheme.ΓSpecIso B).inv.hom f, ?_, ?_⟩
  · have h1 := inverseImageIdeal_ideal (specIdealSheaf I) (Spec.map ψ) ⟨⊤, isAffineOpen_top _⟩
      ⟨⊤, isAffineOpen_top _⟩ (by simp)
    change (inverseImageIdeal (specIdealSheaf I) (Spec.map ψ)).ideal _ = _
    rw [h1, specIdealSheaf, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, Ideal.map_map,
      ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
    erw [htot]
    rw [CommRingCat.hom_comp, ← Ideal.map_map, hI, Ideal.map_span, Set.image_singleton]
  · rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    let e := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv
    have hy' : e y * f = 0 := by
      have := congrArg e hy
      rw [map_mul, map_zero] at this
      convert this using 2
      exact (e.apply_symm_apply f).symm
    have := (mem_nonZeroDivisors_iff_right.mp hf) _ hy'
    exact e.injective (this.trans (map_zero e).symm)

theorem isEffectiveCartier_of_charts {X W : Scheme.{u}} {J : X.IdealSheafData} {π : W ⟶ X}
    (hπ : IsBlowUp J π) (I : X.IdealSheafData)
    (h : ∀ (U : X.affineOpens) (g : J.ideal U)
      (P : Ideal (blowUpChart (J.ideal U) (g : Γ(X, U)))) [P.IsPrime],
      ∃ s ∉ P, ∃ f : Localization.Away s,
        (I.ideal U).map (algebraMap Γ(X, U) (Localization.Away s)) = Ideal.span {f} ∧
          f ∈ nonZeroDivisors (Localization.Away s)) :
    IsEffectiveCartier (inverseImageIdeal I π) := by
  classical
  have key : ∀ w : W, ∃ (Y : Scheme.{u}) (o : Y ⟶ W) (_ : IsOpenImmersion o),
      w ∈ Set.range o ∧ IsEffectiveCartier (inverseImageIdeal I (o ≫ π)) := by
    intro w
    obtain ⟨V, hV, hxV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := π w) (U := (⊤ : X.Opens)) trivial
    let U : X.affineOpens := ⟨V, hV⟩
    obtain ⟨ι, hι, hιπ, hcov⟩ := isBlowUp_charts hπ U
    have hw : w ∈ π ⁻¹ᵁ (U : X.Opens) := hxV
    rw [← hcov Set.univ (by rw [Set.image_univ, Subtype.range_coe, Ideal.span_eq])] at hw
    simp only [TopologicalSpace.Opens.mem_iSup] at hw
    obtain ⟨g, -, P, hP⟩ := hw
    have hPp : P.asIdeal.IsPrime := P.isPrime
    obtain ⟨s, hs, f, hIs, hf⟩ := h U g P.asIdeal
    let R0 : CommRingCat.{u} := CommRingCat.of (blowUpChart (J.ideal U) (g : Γ(X, U)))
    let s0 : R0 := s
    let loc := Spec.map (CommRingCat.ofHom (algebraMap R0 (Localization.Away s0)))
    have hPloc : P ∈ loc.opensRange := by
      rw [Scheme.Hom.opensRange_localizationAway]
      exact hs
    obtain ⟨Q, hQ⟩ := hPloc
    refine ⟨_, loc ≫ ι g, inferInstance, ⟨Q, ?_⟩, ?_⟩
    · rw [Scheme.Hom.comp_apply, hQ, hP]
    · have hcomp : (loc ≫ ι g) ≫ π = Spec.map (CommRingCat.ofHom
          ((algebraMap R0 (Localization.Away s0)).comp
            (algebraMap Γ(X, U) (blowUpChart (J.ideal U) (g : Γ(X, U)))))) ≫ U.2.fromSpec := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Category.assoc, hιπ g]
      have hIs' : (I.ideal U).map ((algebraMap R0 (Localization.Away s0)).comp
          (algebraMap Γ(X, U) (blowUpChart (J.ideal U) (g : Γ(X, U))))) = Ideal.span {f} := by
        rw [← IsScalarTower.algebraMap_eq]
        exact hIs
      unfold inverseImageIdeal
      rw [hcomp, Scheme.IdealSheafData.comap_comp, comap_fromSpec_eq_specIdealSheaf]
      exact chartTransfer_cartier_spec _ (I.ideal U) f hIs' hf
  choose Y o ho hwo hC using key
  refine isEffectiveCartier_of_iSup_eq_top _ (fun w => (o w).opensRange) ?_ fun w => ?_
  · rw [eq_top_iff]
    intro w _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨w, hwo w⟩
  · rw [← Scheme.Hom.isoOpensRange_inv_comp, Scheme.IdealSheafData.comap_comp]
    have := hC w
    unfold inverseImageIdeal at this
    rw [Scheme.IdealSheafData.comap_comp] at this
    exact isEffectiveCartier_comap_of_isOpenImmersion this _

end LargeCharacteristic.BlowUp
