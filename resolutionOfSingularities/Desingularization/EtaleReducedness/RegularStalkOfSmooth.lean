import Desingularization.ToricNormalizationOfLogResolution

open AlgebraicGeometry CategoryTheory Limits IsLocalRing TensorProduct

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.LogResolutionHypotheses

theorem isRegularLocalRing_of_hasGoingDown {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] [Algebra.HasGoingDown R S]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p]
    [IsRegularLocalRing (Localization.AtPrime p)]
    (h : p.map (algebraMap R (Localization.AtPrime P)) = maximalIdeal (Localization.AtPrime P)) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hpP : p = P.comap (algebraMap R S) := Ideal.LiesOver.over
  let φ := Localization.localRingHom p P (algebraMap R S) hpP
  have hmap : (maximalIdeal (Localization.AtPrime p)).map φ = maximalIdeal (Localization.AtPrime P) := by
    rw [← h, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
    congr 1
    ext x
    simp only [RingHom.comp_apply, φ, Localization.localRingHom_to_map]
    exact (IsScalarTower.algebraMap_apply R S (Localization.AtPrime P) x).symm
  have hreg := (isRegularLocalRing_iff (Localization.AtPrime p)).mp inferInstance
  have hle : ((maximalIdeal (Localization.AtPrime P)).spanFinrank : WithBot ℕ∞) ≤
      ((maximalIdeal (Localization.AtPrime p)).spanFinrank : WithBot ℕ∞) := by
    rw [← hmap]
    exact_mod_cast Ideal.spanFinrank_map_le_of_fg φ (Ideal.fg_of_isNoetherianRing _)
  refine hle.trans ?_
  rw [hreg, IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p),
    IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P),
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P]
  exact_mod_cast le_self_add

theorem isPrime_map_away {A : Type*} [CommRing A] (f : A) (P : Ideal A) [P.IsPrime] (hf : f ∉ P) :
    (P.map (algebraMap A (Localization.Away f))).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (.powers f) _ _ ‹_›
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hf)

noncomputable def awayAtPrimeEquiv {A : Type*} [CommRing A] (f : A) (P : Ideal A) [P.IsPrime] (hf : f ∉ P)
    [(P.map (algebraMap A (Localization.Away f))).IsPrime] :
    Localization.AtPrime (P.map (algebraMap A (Localization.Away f))) ≃+* Localization.AtPrime P := by
  have hd : Disjoint ((Submonoid.powers f : Submonoid A) : Set A) (P : Set A) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hf
  have : IsLocalization.AtPrime (Localization.AtPrime (P.map (algebraMap A (Localization.Away f)))) P := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers f)
      (Localization.AtPrime (P.map (algebraMap A (Localization.Away f))))
      (P.map (algebraMap A (Localization.Away f)))
    exact (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) _ ‹_› hd).symm
  exact (IsLocalization.algEquiv P.primeCompl _ (Localization.AtPrime P)).toRingEquiv

theorem isRegularLocalRing_of_smooth (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [Algebra.Smooth K A] (P : Ideal A) [P.IsPrime] : IsRegularLocalRing (Localization.AtPrime P) := by
  have hs : Algebra.IsSmoothAt K P := by
    have hm : (⟨P, ‹_›⟩ : PrimeSpectrum A) ∈ Algebra.smoothLocus K A :=
      (Algebra.smoothLocus_eq_univ (R := K) (A := A)) ▸ Set.mem_univ _
    exact hm
  obtain ⟨f, hf, n, alg, hST, hSE⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := P)
  have := isPrime_map_away f P hf
  have : Algebra.Etale (MvPolynomial (Fin n) K) (Localization.Away f) := inferInstance
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsNoetherianRing (Localization.Away f) :=
    IsLocalization.isNoetherianRing (Submonoid.powers f) _ inferInstance
  have : (P.map (algebraMap A (Localization.Away f))).LiesOver
      ((P.map (algebraMap A (Localization.Away f))).under (MvPolynomial (Fin n) K)) := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver
    ((P.map (algebraMap A (Localization.Away f))).under (MvPolynomial (Fin n) K))
    (P.map (algebraMap A (Localization.Away f)))
  have : Algebra.IsUnramifiedAt (MvPolynomial (Fin n) K) (P.map (algebraMap A (Localization.Away f))) :=
    inferInstance
  have h := ((Algebra.isUnramifiedAt_iff_map_eq (MvPolynomial (Fin n) K)
    ((P.map (algebraMap A (Localization.Away f))).under (MvPolynomial (Fin n) K))
    (P.map (algebraMap A (Localization.Away f)))).mp inferInstance).2
  have := isRegularLocalRing_of_hasGoingDown _ _ h
  exact IsRegularLocalRing.of_ringEquiv (awayAtPrimeEquiv f P hf)

theorem isReduced_of_etale_of_isDomain (B S : Type*) [CommRing B] [IsDomain B] [CommRing S] [Algebra B S]
    [Algebra.Etale B S] : IsReduced S := by
  have : IsReduced (FractionRing B ⊗[B] S) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing B) (FractionRing B ⊗[B] S)
  have hinj : Function.Injective
      (LinearMap.rTensor S (Algebra.linearMap B (FractionRing B))) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (IsFractionRing.injective B (FractionRing B))
  have heq : ⇑(Algebra.TensorProduct.includeRight : S →ₐ[B] FractionRing B ⊗[B] S) =
      (LinearMap.rTensor S (Algebra.linearMap B (FractionRing B))) ∘ (TensorProduct.lid B S).symm := by
    funext s
    simp [Algebra.TensorProduct.includeRight_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul]
  have hinj' : Function.Injective (Algebra.TensorProduct.includeRight : S →ₐ[B] FractionRing B ⊗[B] S) := by
    rw [heq]
    exact hinj.comp (TensorProduct.lid B S).symm.injective
  exact isReduced_of_injective _ hinj'

theorem isReduced_of_smooth (K A : Type*) [Field K] [CommRing A] [Algebra K A] [Algebra.Smooth K A] :
    IsReduced A := by
  apply isReduced_ofLocalizationMaximal
  intro P hP
  have hs : Algebra.IsSmoothAt K P := by
    have hm : (⟨P, hP.isPrime⟩ : PrimeSpectrum A) ∈ Algebra.smoothLocus K A :=
      (Algebra.smoothLocus_eq_univ (R := K) (A := A)) ▸ Set.mem_univ _
    exact hm
  obtain ⟨f, hf, n, alg, hST, hSE⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := P)
  have := isPrime_map_away f P hf
  have : Algebra.Etale (MvPolynomial (Fin n) K) (Localization.Away f) := inferInstance
  have : IsReduced (Localization.Away f) := isReduced_of_etale_of_isDomain (MvPolynomial (Fin n) K) _
  exact isReduced_of_injective (awayAtPrimeEquiv f P hf).symm (awayAtPrimeEquiv f P hf).symm.injective

theorem isLocalization_away_fractionRing (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) :
    IsLocalization.Away ϖ (FractionRing O) := by
  have h0 : ϖ ≠ 0 := hϖ.ne_zero
  have : IsLocalization (nonZeroDivisors O) (Localization.Away ϖ) := by
    refine IsLocalization.of_le_of_exists_dvd (Submonoid.powers ϖ) _ ?_ ?_
    · rw [Submonoid.powers_le]
      exact mem_nonZeroDivisors_of_ne_zero h0
    · intro n hn
      obtain ⟨k, v, hk⟩ :=
        IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hn) hϖ
      refine ⟨ϖ ^ k, ⟨k, rfl⟩, ⟨↑v⁻¹, ?_⟩⟩
      rw [hk, mul_comm (v : O), mul_assoc, Units.mul_inv, mul_one]
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers ϖ)
    (IsLocalization.algEquiv (nonZeroDivisors O) (Localization.Away ϖ) (FractionRing O))

theorem stalk_of_smooth_field (K : Type u) [Field K] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of K)) [Smooth g] (y : Y) :
    IsRegularLocalRing (Y.presheaf.stalk y) ∧ IsReduced (Y.presheaf.stalk y) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have hs := HasRingHomProperty.appLE @Smooth g ‹Smooth g› ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ (by simp)
  let ψ : CommRingCat.of K ⟶ Γ(Y, V) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appLE ⊤ V (by simp)
  have hψ : RingHom.Smooth ψ.hom :=
    RingHom.Smooth.comp (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv)) hs
  algebraize [ψ.hom]
  have := isRegularLocalRing_of_smooth K Γ(Y, V) (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  have := isReduced_of_smooth K Γ(Y, V)
  let x : (V : Set Y) := ⟨y, hyV⟩
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf x
  have := hV.isLocalization_stalk x
  let e := IsLocalization.algEquiv (hV.primeIdealOf x).asIdeal.primeCompl
    (Y.presheaf.stalk (x : Y)) (Localization.AtPrime (hV.primeIdealOf x).asIdeal)
  have h1 : IsRegularLocalRing (Y.presheaf.stalk (x : Y)) :=
    IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv
  have h2 : IsReduced (Y.presheaf.stalk (x : Y)) := isReduced_of_injective e.toRingEquiv e.injective
  exact ⟨h1, h2⟩

theorem asIdeal_eq_bot_of_ne_closedPoint (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (p : PrimeSpectrum O) (hp : p ≠ closedPoint O) : p.asIdeal = ⊥ := by
  by_contra h
  have hmax : p.asIdeal.IsMaximal := Ideal.IsPrime.isMaximal p.isPrime h
  exact hp (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax))

theorem exists_logResolution : Desingularization.SemistableModelConstruction.ToricModels.LogResolutionHypothesesOfSpecialFiber.{u} := by
  intro O _ _ _ h0 X f hf B hB
  obtain ⟨-, -, -, hfl, hsm⟩ := hf
  have hF : ∀ x : X, Desingularization.HasFFiniteResidueFieldAt X x := by
    intro x p hp hc
    exfalso
    let φ : O →+* X.residueField x := (X.residue x).hom.comp ((X.presheaf.germ ⊤ x trivial).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom))
    have hu : IsUnit (p : O) := by
      by_contra h
      have hm : (p : O) ∈ maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).mpr h
      have h1 : ((p : ℕ) : ResidueField O) = 0 := by
        rw [← map_natCast (residue O)]
        exact (IsLocalRing.residue_eq_zero_iff _).mpr hm
      exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) h1
    have h2 := hu.map φ
    rw [map_natCast, CharP.cast_eq_zero] at h2
    exact not_isUnit_zero h2
  let ξ : Spec (CommRingCat.of O) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum O)
  have hξ : ∀ p : Spec (CommRingCat.of O), ξ ⤳ p := fun p =>
    (PrimeSpectrum.le_iff_specializes (R := O) _ _).mp ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp bot_le)
  have hint : interior (B : Set X) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨y, hyx, hy⟩ := Flat.generalizingMap f (hξ (f x))
    have hyB : y ∈ (B : Set X) := interior_subset (hyx.mem_open isOpen_interior hx)
    rw [hB] at hyB
    have h3 : ξ = closedPoint O := hy.symm.trans hyB
    exact IsDiscreteValuationRing.not_a_field O (congrArg PrimeSpectrum.asIdeal h3).symm
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have := isLocalization_away_fractionRing O hϖ
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) :=
    IsOpenImmersion.of_isLocalization ϖ
  have : Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) := hsm
  have hst := stalk_of_smooth_field (FractionRing O)
    (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))))
  let y0 : Spec (CommRingCat.of (FractionRing O)) :=
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (FractionRing O))
  have hy0 : Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))) y0 = ξ := by
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective O (FractionRing O))
  have hsing : Desingularization.singularLocus X ⊆ B := by
    intro x hx
    rw [hB]
    by_contra hxB
    apply hx
    have hgen : f x = ξ := PrimeSpectrum.ext (asIdeal_eq_bot_of_ne_closedPoint O (f x) hxB)
    obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback x y0 (hgen.trans hy0.symm)
    subst hz1
    have := (hst z).1
    exact IsRegularLocalRing.of_ringEquiv
      (asIso ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))).stalkMap
        z)).commRingCatIsoToRingEquiv.symm
  have hred : IsReduced X := by
    have : ∀ y, _root_.IsReduced ((pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap O (FractionRing O))))).presheaf.stalk y) := fun y => (hst y).2
    have : IsReduced (pullback f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) :=
      isReduced_of_isReduced_stalk _
    have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) := by
      rw [isDominant_iff, DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
      intro p
      exact (hξ p).mem_closed isClosed_closure (subset_closure ⟨y0, hy0⟩)
    have : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) :=
      IsSchemeTheoreticallyDominant.of_isDominant _
    have : Flat f := hfl
    exact IsSchemeTheoreticallyDominant.isReduced
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))))
  exact ⟨hred, hsing, hint, fun x _ => hF x⟩

end Desingularization.SemistableModelConstruction.ToricModels.LogResolutionHypotheses
