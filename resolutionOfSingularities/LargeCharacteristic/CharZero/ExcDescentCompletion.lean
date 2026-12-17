import LargeCharacteristic.Excellent.Descent.DescentTheorem
import LargeCharacteristic.CharZero.Defs
import LargeCharacteristic.CharZero.CompletionFacts
import LargeCharacteristic.CharZero.ClassDDBaseChange
import LargeCharacteristic.Mixed.GRingMixed

set_option linter.style.haveILetI false

noncomputable section

universe u

open IsLocalRing LargeCharacteristic.Descent

namespace LargeCharacteristic.CharZero

variable {k : Type u} [Field k] [CharZero k] {d : ℕ}
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

private theorem excDescentCompletion_charZero_residue (K : Type u) [Field K] [CharZero K]
    [Algebra K O] : CharZero (ResidueField (Completion O)) :=
  charZero_of_injective_ringHom (f := (residue (Completion O)).comp
    ((algebraMap O (Completion O)).comp (algebraMap K O))) (RingHom.injective _)

private theorem excDescentCompletion_infinite_residueField (hO : Excellent.ExcLocal k d O) :
    Infinite (ResidueField (Completion O)) := by
  obtain ⟨s, hs⟩ := hO.infinite_field
  let ψ : Polynomial k →+* ResidueField (Completion O) :=
    (residue (Completion O)).comp ((algebraMap O (Completion O)).comp (Polynomial.aeval s).toRingHom)
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hne
    have hu : IsUnit (algebraMap O (Completion O) (Polynomial.aeval s g)) := (hs g hne).map _
    have hm : algebraMap O (Completion O) (Polynomial.aeval s g) ∈ maximalIdeal (Completion O) :=
      (residue_eq_zero_iff _).mp hg
    exact hm hu
  exact Infinite.of_injective ψ hψ

private theorem excDescentCompletion_one_le_projectionRank {D : Type*} [CommRing D] [IsLocalRing D]
    {n : ℕ} {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ) :
    1 ≤ projectionRank D φ := by
  haveI : IsDomain (MvPowerSeries (Fin n) (ResidueField D)) := NoZeroDivisors.to_isDomain _
  letI := φ.toAlgebra
  haveI : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := hφ.finite
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  obtain ⟨r, hr, hrk⟩ :=
    (genericRank_eq_zero_iff (R := MvPowerSeries (Fin n) (ResidueField D)) (E := D)).mp h0
  apply hr
  apply hφ.injective
  have h1 := hrk 1
  rw [Algebra.smul_def, mul_one] at h1
  rw [map_zero]
  exact h1

private theorem excDescentCompletion_exists_projection (hO : Excellent.ExcLocal k d O) :
    ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (ResidueField (Completion O)) →+* Completion O),
      IsProjection (Completion O) φ ∧ IsTorsionFreeVia (Completion O) φ ∧
        ringKrullDim (Completion O) = n := by
  haveI := LargeCharacteristic.CharZero.completion_isNoetherianRing O
  haveI := excDescentCompletion_charZero_residue (O := O) k
  haveI := hO.isDomain
  obtain ⟨ι, hι⟩ := LargeCharacteristic.CharZero.exists_coefficientField (D := Completion O)
  obtain ⟨s, hmin, hcard⟩ :=
    Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal (Completion O))
  let t : Fin s.card → Completion O := fun i => (s.equivFin.symm i : Completion O)
  have hrange : Set.range t = (s : Set (Completion O)) := by
    ext x
    refine ⟨?_, fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp [t]⟩⟩
    rintro ⟨i, rfl⟩
    exact (s.equivFin.symm i).2
  have hspan_le : Ideal.span (s : Set (Completion O)) ≤ maximalIdeal (Completion O) := hmin.1.2
  have ht : ∀ i, t i ∈ maximalIdeal (Completion O) := fun i =>
    hspan_le (Ideal.subset_span (s.equivFin.symm i).2)
  have hrad : (Ideal.span (Set.range t)).radical = maximalIdeal (Completion O) := by
    rw [hrange]
    refine le_antisymm ((maximalIdeal.isMaximal _).isPrime.radical_le_iff.mpr hspan_le) ?_
    rw [← Ideal.sInf_minimalPrimes]
    exact le_sInf fun q hq => hmin.2 hq.1 (le_maximalIdeal hq.1.1.ne_top)
  have hn : ringKrullDim (Completion O) = (s.card : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hcard]
    rfl
  obtain ⟨Φ, ⟨hΦC, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal (Completion O)) t ht
  obtain ⟨hfin, hinj⟩ := cohen_finite_injective ι hι hn t ht hrad Φ hΦC hΦX
  have hproj : IsProjection (Completion O) Φ :=
    { injective := hinj
      isLocalHom := RingHom.IsIntegral.isLocalHom hfin.to_isIntegral hinj
      residue_apply_C := fun c => by
        have h := RingHom.congr_fun hΦC c
        rw [RingHom.comp_apply] at h
        rw [h]
        exact hι c
      finite := hfin }
  have hass : ∀ y ∈ associatedPrimes (Completion O) (Completion O),
      ringKrullDim (Completion O ⧸ y) = (s.card : WithBot ℕ∞) := by
    intro y hy
    have hy' : y ∈ associatedPrimes (Completion O)
        (Completion O ⧸ (⊥ : Ideal O).map (algebraMap O (Completion O))) := by
      rw [Ideal.map_bot,
        LinearEquiv.AssociatedPrimes.eq (Submodule.quotEquivOfEqBot (⊥ : Ideal (Completion O)) rfl)]
      exact hy
    rw [(Excellent.excFormalFibre_associatedPrimes hO.excellent (⊥ : Ideal O) y hy').2.2,
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot O),
      ← LargeCharacteristic.CharZero.completion_ringKrullDim O, hn]
  haveI : IsDomain (MvPowerSeries (Fin s.card) (ResidueField (Completion O))) :=
    NoZeroDivisors.to_isDomain _
  have hV : ringKrullDim (MvPowerSeries (Fin s.card) (ResidueField (Completion O))) =
      (s.card : WithBot ℕ∞) := by
    rw [ringKrullDim_mvPowerSeries, Fintype.card_fin]
  have htf : IsTorsionFreeVia (Completion O) Φ := by
    intro v e hve
    by_contra hne
    obtain ⟨hv, he⟩ := not_or.mp hne
    obtain ⟨y, hyass, hyle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing (Completion O) e he
    haveI hyP : y.IsPrime := hyass.isPrime
    have hΦv : Φ v ∈ y := hyle (by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
      exact hve)
    have hq : y.comap Φ ≠ ⊥ := fun h => hv (by
      have : v ∈ y.comap Φ := hΦv
      rwa [h, Ideal.mem_bot] at this)
    let θ := Ideal.quotientMap y Φ le_rfl
    have hθinj : Function.Injective θ := Ideal.quotientMap_injective
    have hθfin : θ.Finite := by
      refine RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (y.comap Φ)) ?_
      have hc : θ.comp (Ideal.Quotient.mk (y.comap Φ)) = (Ideal.Quotient.mk y).comp Φ :=
        RingHom.ext fun x => rfl
      rw [hc]
      exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hfin
    letI := θ.toAlgebra
    haveI : Module.Finite _ _ := hθfin
    haveI : Algebra.IsIntegral (MvPowerSeries (Fin s.card) (ResidueField (Completion O)) ⧸ y.comap Φ)
        (Completion O ⧸ y) := Algebra.IsIntegral.of_finite _ _
    have h1 := ringKrullDim_eq_of_isIntegral hθinj
    have h2 := ringKrullDim_quotient_lt (y.comap Φ) hq
      (by rw [hV]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    rw [h1, hass y hyass, hV] at h2
    exact lt_irrefl _ h2
  exact ⟨s.card, Φ, hproj, htf, hn⟩

private theorem excDescentCompletion_surjective_of_rank_one {D : Type*} [CommRing D] [IsLocalRing D]
    {n : ℕ} {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (htf : IsTorsionFreeVia D φ) (hr : projectionRank D φ = 1) : Function.Surjective φ := by
  classical
  haveI : IsDomain (MvPowerSeries (Fin n) (ResidueField D)) := NoZeroDivisors.to_isDomain _
  haveI : IsIntegrallyClosed (MvPowerSeries (Fin n) (ResidueField D)) :=
    (mvPowerSeries_isRegularLocalRing_isDomain (k := ResidueField D) (Fin n)).2.2.1
  letI := φ.toAlgebra
  haveI : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := hφ.finite
  have hrank : genericRank (MvPowerSeries (Fin n) (ResidueField D)) D = 1 := hr
  intro y
  obtain ⟨P, hP⟩ := exists_genericCharpoly_eq_map (R := MvPowerSeries (Fin n) (ResidueField D)) y
  have hinjK : Function.Injective (algebraMap (MvPowerSeries (Fin n) (ResidueField D))
      (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))) := IsFractionRing.injective _ _
  have hdeg : P.natDegree = 1 := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinjK, hP, genericCharpoly_natDegree, hrank]
  have hlead : P.coeff 1 = 1 := by
    apply hinjK
    rw [← Polynomial.coeff_map, hP, RingHom.map_one]
    have hm := genericCharpoly_monic (R := MvPowerSeries (Fin n) (ResidueField D)) y
    have hd := genericCharpoly_natDegree (R := MvPowerSeries (Fin n) (ResidueField D)) y
    rw [hrank] at hd
    rw [← hd]
    exact hm
  have hPeq : P = Polynomial.X + Polynomial.C (P.coeff 0) := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le, hlead, map_one, one_mul]
    simp
  have hCH := aeval_genericCharpoly (R := MvPowerSeries (Fin n) (ResidueField D)) y
  rw [← hP, Polynomial.aeval_map_algebraMap, hPeq] at hCH
  simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hCH
  have hz : (1 : FractionRing (MvPowerSeries (Fin n) (ResidueField D))) ⊗ₜ[MvPowerSeries (Fin n)
      (ResidueField D)] (y + φ (P.coeff 0)) = 0 := by
    rw [TensorProduct.tmul_add]
    convert hCH using 2
    rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, ← TensorProduct.tmul_smul,
      Algebra.smul_def, mul_one]
    rfl
  have hz' : TensorProduct.mk (MvPowerSeries (Fin n) (ResidueField D))
      (FractionRing (MvPowerSeries (Fin n) (ResidueField D))) D 1 (y + φ (P.coeff 0)) = 0 := hz
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff
    (nonZeroDivisors (MvPowerSeries (Fin n) (ResidueField D))) _).mp hz'
  rw [Submonoid.smul_def, Algebra.smul_def] at hs
  rcases htf s _ hs with h | h
  · exact absurd h (nonZeroDivisors.ne_zero s.2)
  · exact ⟨-P.coeff 0, by rw [map_neg]; linear_combination -h⟩

private theorem excDescentCompletion_exists_bijective_projection
    [IsRegularLocalRing (Completion O)] [CharZero (ResidueField (Completion O))] :
    ∃ (n : ℕ) (Φ : MvPowerSeries (Fin n) (ResidueField (Completion O)) →+* Completion O),
      IsProjection (Completion O) Φ ∧ Function.Bijective Φ ∧ projectionRank (Completion O) Φ = 1 ∧
        projectionIdeal (Completion O) Φ = maximalIdeal (Completion O) := by
  haveI := LargeCharacteristic.CharZero.completion_isNoetherianRing O
  obtain ⟨ι, hι⟩ := LargeCharacteristic.CharZero.exists_coefficientField (D := Completion O)
  obtain ⟨n, t, hn, ht⟩ := IsRegularLocalRing.exists_span_eq_maximalIdeal (Completion O)
  have htm : ∀ i, t i ∈ maximalIdeal (Completion O) := fun i => ht ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨Φ, ⟨hΦC, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal (Completion O)) t htm
  have hbij := cohen_bijective ι hι hn t ht Φ hΦC hΦX
  have hfin : Φ.Finite := RingHom.Finite.of_surjective _ hbij.2
  have hproj : IsProjection (Completion O) Φ :=
    { injective := hbij.1
      isLocalHom := RingHom.IsIntegral.isLocalHom hfin.to_isIntegral hbij.1
      residue_apply_C := fun c => by
        have h := RingHom.congr_fun hΦC c
        rw [RingHom.comp_apply] at h
        rw [h]
        exact hι c
      finite := hfin }
  have hrank : projectionRank (Completion O) Φ = 1 := by
    haveI : IsDomain (MvPowerSeries (Fin n) (ResidueField (Completion O))) :=
      NoZeroDivisors.to_isDomain _
    letI := Φ.toAlgebra
    let e : MvPowerSeries (Fin n) (ResidueField (Completion O)) ≃ₗ[MvPowerSeries (Fin n)
        (ResidueField (Completion O))] Completion O :=
      LinearEquiv.ofBijective (Algebra.linearMap _ _) hbij
    haveI : Module.Free (MvPowerSeries (Fin n) (ResidueField (Completion O))) (Completion O) :=
      Module.Free.of_equiv e
    haveI : Module.Finite (MvPowerSeries (Fin n) (ResidueField (Completion O))) (Completion O) :=
      Module.Finite.equiv e
    change genericRank (MvPowerSeries (Fin n) (ResidueField (Completion O))) (Completion O) = 1
    rw [genericRank_eq_finrank, ← e.finrank_eq, Module.finrank_self]
  have hideal : projectionIdeal (Completion O) Φ = maximalIdeal (Completion O) := by
    simp only [projectionIdeal, hΦX]
    exact ht
  exact ⟨n, Φ, hproj, hbij, hrank, hideal⟩

private theorem excDescentCompletion_isLocalCompletion (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    LocalInvariant.IsLocalCompletion (algebraMap R (AdicCompletion (maximalIdeal R) R)) := by
  haveI := LargeCharacteristic.CharZero.completion_isNoetherianRing R
  have h := flatLocal_quotient_pow_bijective (A := R) (B := AdicCompletion (maximalIdeal R) R)
    AdicCompletion.maximalIdeal_eq_map.symm (AdicCompletion.residueField_map_bijective R)
  refine ⟨inferInstance, fun n => (h n).1, fun n => ?_⟩
  intro z
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, hx⟩ := (h n).2 z
  refine ⟨x, ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq]
  have := (maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ n).neg_mem hx
  simpa [neg_sub] using this

private theorem excDescentCompletion_exists_map {A B : Type u} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (ρ : A →+* B) [IsLocalHom ρ] :
    ∃ θ : AdicCompletion (maximalIdeal A) A →+* AdicCompletion (maximalIdeal B) B,
      θ.comp (algebraMap A _) = (algebraMap B _).comp ρ := by
  have hm : maximalIdeal A ≤ (maximalIdeal B).comap ρ := fun x hx =>
    (mem_maximalIdeal _).mpr fun hu => (mem_maximalIdeal x).mp hx (isUnit_of_map_unit ρ x hu)
  have hpow : ∀ n : ℕ, maximalIdeal A ^ n ≤ (maximalIdeal B ^ n).comap ρ := fun n => by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hm) n
  let lev : (n : ℕ) → AdicCompletion (maximalIdeal A) A →+* B ⧸ maximalIdeal B ^ n := fun n =>
    (Ideal.quotientMap (maximalIdeal B ^ n) ρ (hpow n)).comp
      (AdicCompletion.evalₐ (maximalIdeal A) n : AdicCompletion (maximalIdeal A) A →+* _)
  have hlev : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorPow (maximalIdeal B) hmn).comp (lev n) = lev m := by
    intro m n hmn
    refine RingHom.ext fun x => ?_
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal A) A x
    have hc : c.val m - c.val n ∈ maximalIdeal A ^ m := by
      have h := SModEq.sub_mem.mp (c.property hmn)
      simpa [smul_eq_mul, Ideal.mul_top] using h
    have hc' : ρ (c.val n) - ρ (c.val m) ∈ maximalIdeal B ^ m := by
      have h := hpow m hc
      rw [Ideal.mem_comap, map_sub] at h
      simpa [neg_sub] using (maximalIdeal B ^ m).neg_mem h
    simp only [lev, RingHom.comp_apply, AlgHom.coe_toRingHom, AdicCompletion.evalₐ_mk,
      Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq.mpr hc'
  refine ⟨AdicCompletion.liftRingHom (maximalIdeal B) lev hlev, RingHom.ext fun a => ?_⟩
  simp only [RingHom.comp_apply]
  apply AdicCompletion.ext_evalₐ
  intro n
  simp [lev, AdicCompletion.algebraMap_apply]

private theorem excDescentCompletion_polynomial_map_maximalIdeal (P : Ideal (Polynomial O)) [P.IsPrime]
    (hP : P = (maximalIdeal O).map Polynomial.C) :
    (maximalIdeal O).map (algebraMap O (Localization.AtPrime P)) =
      maximalIdeal (Localization.AtPrime P) := by
  rw [IsScalarTower.algebraMap_eq O (Polynomial O) (Localization.AtPrime P), ← Ideal.map_map,
    Polynomial.algebraMap_eq, ← hP, Localization.AtPrime.map_eq_maximalIdeal]

private theorem excDescentCompletion_polynomial_isLocalHom (P : Ideal (Polynomial O)) [P.IsPrime]
    (hP : P = (maximalIdeal O).map Polynomial.C) :
    IsLocalHom (algebraMap O (Localization.AtPrime P)) := by
  refine ⟨fun x hx => ?_⟩
  by_contra hnu
  have hxm : x ∈ maximalIdeal O := (mem_maximalIdeal x).mpr hnu
  have : algebraMap O (Localization.AtPrime P) x ∈ maximalIdeal (Localization.AtPrime P) := by
    rw [← excDescentCompletion_polynomial_map_maximalIdeal P hP]
    exact Ideal.mem_map_of_mem _ hxm
  exact (mem_maximalIdeal _).mp this hx

private theorem excDescentCompletion_isExcellentRing_of_finiteType {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.FiniteType R S] (h : IsExcellentRing R) :
    IsExcellentRing S := by
  have := h.1
  obtain ⟨n, f, hf⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType R S)
  exact ⟨Algebra.FiniteType.isNoetherianRing R S,
    Excellent.gRingStable_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)
      (Excellent.gRingStable_quotient _ (Mixed.gRingMixed_mvPolynomial h.2.1 n)),
    Excellent.finiteTypeStable_jTwo h.2.2.1, Excellent.finiteTypeStable_universallyCatenary h.2.2.2⟩

private theorem excDescentCompletion_polynomial_excLocal (hO : Excellent.ExcLocal k d O)
    (P : Ideal (Polynomial O)) [P.IsPrime] (hP : P = (maximalIdeal O).map Polynomial.C) :
    Excellent.ExcLocal k d (Localization.AtPrime P) ∧
      ringKrullDim (Localization.AtPrime P) = ringKrullDim O := by
  haveI := hO.isDomain
  haveI := excDescentCompletion_polynomial_isLocalHom P hP
  have hS := excDescentCompletion_polynomial_map_maximalIdeal P hP
  haveI : Module.Flat O (Localization.AtPrime P) :=
    Module.Flat.trans O (Polynomial O) (Localization.AtPrime P)
  have hdim : ringKrullDim (Localization.AtPrime P) = ringKrullDim O := by
    have hlo : (maximalIdeal (Localization.AtPrime P)).LiesOver (maximalIdeal O) :=
      ⟨(IsLocalRing.maximalIdeal_comap (algebraMap O (Localization.AtPrime P))).symm⟩
    have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal O)
      (maximalIdeal (Localization.AtPrime P))
    rw [hS, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h]
  refine ⟨{ isLocalRing := inferInstance
            isDomain := inferInstance
            excellent := ?_
            dim_le := hdim ▸ hO.dim_le
            infinite_field := ?_ }, hdim⟩
  · have hpoly : IsExcellentRing (Polynomial O) :=
      excDescentCompletion_isExcellentRing_of_finiteType (R := O) (S := Polynomial O) hO.excellent
    exact Excellent.isExcellentRing_localization P.primeCompl (Localization.AtPrime P) hpoly
  · obtain ⟨s, hs⟩ := hO.infinite_field
    exact ⟨algebraMap O _ s, fun g hg => by
      rw [Polynomial.aeval_algebraMap_apply]
      exact (hs g hg).map _⟩

private theorem excDescentCompletion_isClassDD (hO : Excellent.ExcLocal k d O) :
    IsClassDD (Completion O) := by
  obtain ⟨n, φ, hφ, htf, -⟩ := excDescentCompletion_exists_projection hO
  exact
    { isNoetherianRing := LargeCharacteristic.CharZero.completion_isNoetherianRing O
      isAdicComplete := inferInstance
      infinite_residueField := excDescentCompletion_infinite_residueField hO
      exists_projection := ⟨n, φ, hφ, htf⟩ }

theorem one_le_mu (hO : Excellent.ExcLocal k d O) : 1 ≤ mu O := by
  obtain ⟨n, φ, hφ, -, -⟩ := excDescentCompletion_exists_projection hO
  have hne : {r : ℕ | ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (ResidueField (Completion O)) →+*
      Completion O), IsProjection (Completion O) φ ∧ projectionRank (Completion O) φ = r}.Nonempty :=
    ⟨_, n, φ, hφ, rfl⟩
  obtain ⟨m, ψ, hψ, hr⟩ := Nat.sInf_mem hne
  unfold LargeCharacteristic.Descent.mu LargeCharacteristic.ClassDD.mu
  rw [← hr]
  exact excDescentCompletion_one_le_projectionRank hψ

theorem mu_eq_one_iff (hO : Excellent.ExcLocal k d O) : mu O = 1 ↔ IsRegularLocalRing O := by
  haveI := LargeCharacteristic.CharZero.completion_isNoetherianRing O
  haveI := excDescentCompletion_charZero_residue (O := O) k
  rw [← LargeCharacteristic.CharZero.completion_isRegularLocalRing_iff O]
  obtain ⟨n₀, φ₀, hφ₀, htf₀, -⟩ := excDescentCompletion_exists_projection hO
  constructor
  · intro h1
    have hne : {r : ℕ | ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (ResidueField (Completion O)) →+*
        Completion O), IsProjection (Completion O) φ ∧ projectionRank (Completion O) φ = r}.Nonempty :=
      ⟨_, n₀, φ₀, hφ₀, rfl⟩
    obtain ⟨m, ψ, hψ, hr⟩ := Nat.sInf_mem hne
    have hr1 : projectionRank (Completion O) ψ = 1 := by
      rw [hr]
      exact h1
    have hsurj := excDescentCompletion_surjective_of_rank_one hψ
      (unmixed_isTorsionFreeVia hφ₀ htf₀ hψ) hr1
    haveI := (mvPowerSeries_isRegularLocalRing_isDomain (k := ResidueField (Completion O)) (Fin m)).1
    exact IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective ψ ⟨hψ.injective, hsurj⟩)
  · intro hreg
    obtain ⟨n, Φ, hproj, -, hrank, -⟩ :=
      excDescentCompletion_exists_bijective_projection (O := O)
    exact le_antisymm ((ClassDD.mu_le hproj).trans hrank.le) (one_le_mu hO)

theorem polynomial_localization (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O) (hdesc : DescentAt g O)
    (P : Ideal (Polynomial O)) [P.IsPrime] (hP : P = (maximalIdeal O).map Polynomial.C) :
    io g (Localization.AtPrime P) = io g O ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 →
        ideal g (Localization.AtPrime P) a =
          (ideal g O a).map (algebraMap O (Localization.AtPrime P))) ∧
      centre g (Localization.AtPrime P) = (centre g O).map (algebraMap O (Localization.AtPrime P)) := by
  haveI := excDescentCompletion_polynomial_isLocalHom P hP
  obtain ⟨hO', -⟩ := excDescentCompletion_polynomial_excLocal hO P hP
  haveI := LargeCharacteristic.CharZero.completion_isNoetherianRing O
  haveI := LargeCharacteristic.CharZero.completion_isNoetherianRing (Localization.AtPrime P)
  haveI := excDescentCompletion_charZero_residue (O := O) k
  haveI := excDescentCompletion_charZero_residue (O := Localization.AtPrime P) k
  have hD₁ := excDescentCompletion_isClassDD hO
  have hD₂ := excDescentCompletion_isClassDD hO'
  have hdim₁ : ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [LargeCharacteristic.CharZero.completion_ringKrullDim O]
    exact hO.dim_le.trans_lt (by exact_mod_cast (by omega : d + 1 < d + 2))
  have hdim₂ : ringKrullDim (Completion (Localization.AtPrime P)) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [LargeCharacteristic.CharZero.completion_ringKrullDim (Localization.AtPrime P)]
    exact hO'.dim_le.trans_lt (by exact_mod_cast (by omega : d + 1 < d + 2))
  have hι₁ := excDescentCompletion_isLocalCompletion O
  have hι₂ := excDescentCompletion_isLocalCompletion (Localization.AtPrime P)
  haveI : Module.Flat O (Localization.AtPrime P) :=
    Module.Flat.trans O (Polynomial O) (Localization.AtPrime P)
  have hflat : ((algebraMap (Localization.AtPrime P) (Completion (Localization.AtPrime P))).comp
      (algebraMap O (Localization.AtPrime P))).Flat :=
    RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  obtain ⟨θ, hθ⟩ := excDescentCompletion_exists_map (algebraMap O (Localization.AtPrime P))
  have hS := excDescentCompletion_polynomial_map_maximalIdeal P hP
  obtain ⟨hio, hd, hps⟩ := LargeCharacteristic.CharZero.ClassDD.io_eq_of_sep hD₁ hD₂ g hg hdim₁ hdim₂
    (algebraMap O (Localization.AtPrime P)) hι₁ hι₂ hflat hθ hS
  have hcm : ∀ I : Ideal O, ((I.map (algebraMap O (Completion O))).map θ).comap
      (algebraMap (Localization.AtPrime P) (Completion (Localization.AtPrime P))) =
      I.map (algebraMap O (Localization.AtPrime P)) := by
    intro I
    rw [Ideal.map_map, hθ, ← Ideal.map_map]
    exact flatLocal_comap_map_eq (A := Localization.AtPrime P)
      (B := Completion (Localization.AtPrime P)) _
  refine ⟨hio, fun a ha ha1 => ?_, ?_⟩
  · show (ClassDD.dIdeal (Completion (Localization.AtPrime P)) g a).comap _ = _
    rw [hd a ha ha1, ← hdesc.map_ideal a ha ha1, hcm]
  · show (ClassDD.pStar (Completion (Localization.AtPrime P)) g).comap _ = _
    rw [hps, ← hdesc.map_centre, hcm]

theorem isClassDD_completion (hO : Excellent.ExcLocal k d O) : IsClassDD (Completion O) :=
  excDescentCompletion_isClassDD hO

end LargeCharacteristic.CharZero

end
