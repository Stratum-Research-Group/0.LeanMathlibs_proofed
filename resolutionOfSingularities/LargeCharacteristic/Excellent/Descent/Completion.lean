import LargeCharacteristic.Excellent.Descent.Defs
import LargeCharacteristic.Excellent.FiniteTypeStable
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.Excellent.FormalFibre
import LargeCharacteristic.Foundations.FiniteAlgebraRank
import LargeCharacteristic.Foundations.FiniteAlgebraRoots
import LargeCharacteristic.Foundations.CompleteLocal
import LargeCharacteristic.LocalInvariant.Independence
import LargeCharacteristic.LocalInvariant.BaseChangeSemicontinuity

set_option linter.style.haveILetI false

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open IsLocalRing LargeCharacteristic.Descent

universe u

variable {k : Type u} [Field k] {d : ℕ}
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

private theorem completionFacts_charP_residue (p : ℕ) [CharP k p] :
    CharP (ResidueField (Completion O)) p :=
  charP_of_injective_ringHom (f := (residue (Completion O)).comp
    ((algebraMap O (Completion O)).comp (algebraMap k O))) (RingHom.injective _) p

private theorem completionFacts_charP (p : ℕ) [CharP k p] : CharP (Completion O) p :=
  charP_of_injective_ringHom (f := (algebraMap O (Completion O)).comp (algebraMap k O))
    (RingHom.injective _) p

private theorem completionFacts_infinite_residueField (hO : ExcLocal k d O) :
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

private theorem completionFacts_one_le_projectionRank {D : Type*} [CommRing D] [IsLocalRing D]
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

private theorem completionFacts_exists_projection (p : ℕ) [Fact p.Prime] [CharP k p]
    (hO : ExcLocal k d O) :
    ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (ResidueField (Completion O)) →+* Completion O),
      IsProjection (Completion O) φ ∧ IsTorsionFreeVia (Completion O) φ ∧
        ringKrullDim (Completion O) = n := by
  haveI : CharP O p := charP_of_injective_algebraMap (algebraMap k O).injective p
  haveI := completion_isNoetherianRing O p
  haveI := completionFacts_charP (k := k) (O := O) p
  haveI := completionFacts_charP_residue (k := k) (O := O) p
  haveI := hO.isDomain
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := Completion O)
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
    rw [(excFormalFibre_associatedPrimes hO.excellent (⊥ : Ideal O) y hy').2.2,
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot O), ← completion_ringKrullDim O p, hn]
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
    have h2 := ringKrullDim_quotient_lt (y.comap Φ) hq (by rw [hV]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    rw [h1, hass y hyass, hV] at h2
    exact lt_irrefl _ h2
  exact ⟨s.card, Φ, hproj, htf, hn⟩

private theorem completionFacts_surjective_of_rank_one {D : Type*} [CommRing D] [IsLocalRing D]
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

private theorem completionFacts_exists_bijective_projection (p : ℕ) [Fact p.Prime] [CharP k p]
    [IsRegularLocalRing (Completion O)] :
    ∃ (n : ℕ) (Φ : MvPowerSeries (Fin n) (ResidueField (Completion O)) →+* Completion O),
      IsProjection (Completion O) Φ ∧ Function.Bijective Φ ∧ projectionRank (Completion O) Φ = 1 ∧
        projectionIdeal (Completion O) Φ = maximalIdeal (Completion O) := by
  haveI : CharP O p := charP_of_injective_algebraMap (algebraMap k O).injective p
  haveI := completion_isNoetherianRing O p
  haveI := completionFacts_charP (k := k) (O := O) p
  haveI := completionFacts_charP_residue (k := k) (O := O) p
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := Completion O)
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

private theorem completionFacts_isPIndependent_comp {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p)
    {ι ι' : Type*} {b : ι → R} (hb : IsPIndependent p b) {f : ι' → ι}
    (hf : Function.Injective f) : IsPIndependent p (b ∘ f) := by
  classical
  intro a ha h0
  have hF : Function.Injective (fun μ : ι' →₀ ℕ => μ.mapDomain f) := Finsupp.mapDomain_injective hf
  set a' : (ι →₀ ℕ) →₀ R := a.mapDomain (fun μ : ι' →₀ ℕ => μ.mapDomain f) with ha'
  have hmono : ∀ μ : ι' →₀ ℕ, PBasis.monomial b (μ.mapDomain f) = PBasis.monomial (b ∘ f) μ := by
    intro μ
    unfold PBasis.monomial
    rw [Finsupp.prod_mapDomain_index_inj hf]
    rfl
  have hcomb : PBasis.combination p b a' = PBasis.combination p (b ∘ f) a := by
    unfold PBasis.combination
    rw [ha', Finsupp.sum_mapDomain_index_inj hF]
    simp only [hmono]
  have hres : ∀ μ ∈ a'.support, PBasis.IsRestricted p μ := by
    intro μ hμ
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ)
    intro i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      rw [Finsupp.mapDomain_apply_of_injective hf]
      exact ha ν hν j
    · rw [Finsupp.mapDomain_notin_range _ _ hi]
      exact hp
  have hz := hb a' hres (hcomb.trans h0)
  apply Finsupp.mapDomain_injective hF
  rw [← ha', hz, Finsupp.mapDomain_zero]

private theorem completionFacts_isLocalCompletion (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    LocalInvariant.IsLocalCompletion (algebraMap R (AdicCompletion (maximalIdeal R) R)) := by
  haveI := completion_isNoetherianRing R p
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

private theorem completionFacts_exists_map {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] (ρ : A →+* B) [IsLocalHom ρ] :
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

private theorem completionFacts_polynomial_map_maximalIdeal (P : Ideal (Polynomial O)) [P.IsPrime]
    (hP : P = (maximalIdeal O).map Polynomial.C) :
    (maximalIdeal O).map (algebraMap O (Localization.AtPrime P)) =
      maximalIdeal (Localization.AtPrime P) := by
  rw [IsScalarTower.algebraMap_eq O (Polynomial O) (Localization.AtPrime P), ← Ideal.map_map,
    Polynomial.algebraMap_eq, ← hP, Localization.AtPrime.map_eq_maximalIdeal]

private theorem completionFacts_polynomial_isLocalHom (P : Ideal (Polynomial O)) [P.IsPrime]
    (hP : P = (maximalIdeal O).map Polynomial.C) :
    IsLocalHom (algebraMap O (Localization.AtPrime P)) := by
  refine ⟨fun x hx => ?_⟩
  by_contra hnu
  have hxm : x ∈ maximalIdeal O := (mem_maximalIdeal x).mpr hnu
  have : algebraMap O (Localization.AtPrime P) x ∈ maximalIdeal (Localization.AtPrime P) := by
    rw [← completionFacts_polynomial_map_maximalIdeal P hP]
    exact Ideal.mem_map_of_mem _ hxm
  exact (mem_maximalIdeal _).mp this hx

private theorem completionFacts_polynomial_isPSeparable (p : ℕ) [Fact p.Prime]
    [CharP (ResidueField O) p] (P : Ideal (Polynomial O)) [P.IsPrime]
    (hP : P = (maximalIdeal O).map Polynomial.C)
    [IsLocalHom (algebraMap O (Localization.AtPrime P))] :
    IsPSeparable p (ResidueField.map (algebraMap O (Localization.AtPrime P))) := by
  have hp := (Fact.out : p.Prime)
  let F := FractionRing (MvPolynomial Unit (ResidueField O))
  let i' : ResidueField O →+* F :=
    (algebraMap (MvPolynomial Unit (ResidueField O)) F).comp MvPolynomial.C
  haveI : CharP F p := charP_of_injective_ringHom (f := i') (RingHom.injective _) p
  have hi' : IsPSeparable p i' := by
    obtain ⟨B, hB⟩ := exists_isPBasis (p := p) (ResidueField O)
    have hfull := PBasis.isPBasis_fractionRing_mvPolynomial hB Unit
    have hsub := completionFacts_isPIndependent_comp hp.pos hfull.isPIndependent Sum.inl_injective
    refine (isPSeparable_iff_exists_isPBasis i').mpr ⟨B, hB, ?_⟩
    exact hsub
  let g0 : Polynomial O →+* F :=
    (algebraMap (MvPolynomial Unit (ResidueField O)) F).comp
      (((MvPolynomial.uniqueAlgEquiv (ResidueField O) Unit).symm : Polynomial (ResidueField O) →+*
        MvPolynomial Unit (ResidueField O)).comp (Polynomial.mapRingHom (residue O)))
  have hker : ∀ s, g0 s = 0 → s ∈ P := by
    intro s hs
    have h1 : Polynomial.mapRingHom (residue O) s = 0 := by
      have h2 := IsFractionRing.injective (MvPolynomial Unit (ResidueField O)) F
        (hs.trans (map_zero _).symm)
      exact (MvPolynomial.uniqueAlgEquiv (ResidueField O) Unit).symm.injective
        (h2.trans (map_zero _).symm)
    have h3 : s ∈ RingHom.ker (Polynomial.mapRingHom (residue O)) := h1
    rwa [Polynomial.ker_mapRingHom, IsLocalRing.ker_residue, ← hP] at h3
  have hunit : ∀ s : P.primeCompl, IsUnit (g0 s) := fun s =>
    isUnit_iff_ne_zero.mpr fun h => s.2 (hker _ h)
  let f0 : Localization.AtPrime P →+* F := IsLocalization.lift hunit
  have hf0 : ∀ x, f0 (algebraMap (Polynomial O) (Localization.AtPrime P) x) = g0 x :=
    fun x => IsLocalization.lift_eq hunit x
  have hmax : ∀ a ∈ maximalIdeal (Localization.AtPrime P), f0 a = 0 := by
    intro a ha
    rw [← Localization.AtPrime.map_eq_maximalIdeal] at ha
    refine Submodule.span_induction (hx := ha) ?_ (map_zero _) (fun _ _ _ _ h1 h2 => by
      rw [map_add, h1, h2, add_zero]) (fun r _ _ h => by rw [smul_eq_mul, map_mul, h, mul_zero])
    rintro _ ⟨x, hx, rfl⟩
    rw [hf0]
    by_contra hne
    have hg : g0 x ≠ 0 := hne
    have : x ∈ RingHom.ker g0 := by
      rw [hP] at hx
      have h5 : Polynomial.mapRingHom (residue O) x = 0 := by
        ext n
        rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero,
          residue_eq_zero_iff]
        exact Ideal.mem_map_C_iff.mp hx n
      show g0 x = 0
      simp only [g0, RingHom.comp_apply, h5, map_zero]
    exact hg this
  haveI : IsLocalHom f0 := ⟨fun a ha => by
    by_contra hna
    exact ha.ne_zero (hmax a ((mem_maximalIdeal a).mpr hna))⟩
  let e' : ResidueField (Localization.AtPrime P) →+* F := IsLocalRing.ResidueField.lift f0
  have he' : e'.comp (ResidueField.map (algebraMap O (Localization.AtPrime P))) = i' := by
    refine RingHom.ext fun c => ?_
    obtain ⟨o, rfl⟩ := residue_surjective c
    rw [RingHom.comp_apply, ResidueField.map_residue]
    change f0 (algebraMap O (Localization.AtPrime P) o) = _
    rw [IsScalarTower.algebraMap_apply O (Polynomial O) (Localization.AtPrime P), hf0]
    simp [g0, i', Polynomial.algebraMap_eq]
  exact IsPSeparable.of_comp (j₂ := e') (by rw [he']; exact hi')

private theorem completionFacts_polynomial_eftLocal {k : Type u} [Field k] {d : ℕ} [Algebra k O]
    (p : ℕ) [Fact p.Prime] [CharP k p] (hO : ExcLocal k d O) (P : Ideal (Polynomial O)) [P.IsPrime]
    (hP : P = (maximalIdeal O).map Polynomial.C) :
    ExcLocal k d (Localization.AtPrime P) ∧
      ringKrullDim (Localization.AtPrime P) = ringKrullDim O := by
  haveI := hO.isDomain
  haveI : CharP O p := charP_of_injective_algebraMap (algebraMap k O).injective p
  haveI := completionFacts_polynomial_isLocalHom P hP
  have hS := completionFacts_polynomial_map_maximalIdeal P hP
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
      isExcellentRing_of_finiteType (p := p) (R := O) (S := Polynomial O) (CharP.cast_eq_zero O p)
        hO.excellent
    exact isExcellentRing_localization P.primeCompl (Localization.AtPrime P) hpoly
  · obtain ⟨s, hs⟩ := hO.infinite_field
    exact ⟨algebraMap O _ s, fun g hg => by
      rw [Polynomial.aeval_algebraMap_apply]
      exact (hs g hg).map _⟩

theorem isClassDD_completion (p : ℕ) [Fact p.Prime] [CharP k p] (hO : ExcLocal k d O) : IsClassDD (Completion O) := by
  haveI : CharP O p := charP_of_injective_algebraMap (algebraMap k O).injective p
  obtain ⟨n, φ, hφ, htf, -⟩ := completionFacts_exists_projection p hO
  exact
    { isNoetherianRing := completion_isNoetherianRing O p
      isAdicComplete := inferInstance
      infinite_residueField := completionFacts_infinite_residueField hO
      exists_projection := ⟨n, φ, hφ, htf⟩ }

theorem one_le_mu (p : ℕ) [Fact p.Prime] [CharP k p] (hO : ExcLocal k d O) : 1 ≤ mu O := by
  obtain ⟨n, φ, hφ, -, -⟩ := completionFacts_exists_projection p hO
  have hne : {r : ℕ | ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (ResidueField (Completion O)) →+*
      Completion O), IsProjection (Completion O) φ ∧ projectionRank (Completion O) φ = r}.Nonempty :=
    ⟨_, n, φ, hφ, rfl⟩
  obtain ⟨m, ψ, hψ, hr⟩ := Nat.sInf_mem hne
  unfold mu ClassDD.mu
  rw [← hr]
  exact completionFacts_one_le_projectionRank hψ

theorem mu_eq_one_iff (p : ℕ) [Fact p.Prime] [CharP k p] (hO : ExcLocal k d O) : mu O = 1 ↔ IsRegularLocalRing O := by
  haveI : CharP O p := charP_of_injective_algebraMap (algebraMap k O).injective p
  haveI := completion_isNoetherianRing O p
  haveI := completionFacts_charP (k := k) (O := O) p
  haveI := completionFacts_charP_residue (k := k) (O := O) p
  rw [← completion_isRegularLocalRing_iff O p]
  obtain ⟨n₀, φ₀, hφ₀, htf₀, -⟩ := completionFacts_exists_projection p hO
  constructor
  · intro h1
    have hne : {r : ℕ | ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (ResidueField (Completion O)) →+*
        Completion O), IsProjection (Completion O) φ ∧ projectionRank (Completion O) φ = r}.Nonempty :=
      ⟨_, n₀, φ₀, hφ₀, rfl⟩
    obtain ⟨m, ψ, hψ, hr⟩ := Nat.sInf_mem hne
    have hr1 : projectionRank (Completion O) ψ = 1 := by
      rw [hr]
      exact h1
    have hsurj := completionFacts_surjective_of_rank_one hψ (unmixed_isTorsionFreeVia hφ₀ htf₀ hψ) hr1
    haveI := (mvPowerSeries_isRegularLocalRing_isDomain (k := ResidueField (Completion O)) (Fin m)).1
    exact IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective ψ ⟨hψ.injective, hsurj⟩)
  · intro hreg
    obtain ⟨n, Φ, hproj, -, hrank, -⟩ := completionFacts_exists_bijective_projection (k := k) (O := O) p
    exact le_antisymm ((ClassDD.mu_le hproj).trans hrank.le) (one_le_mu p hO)

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem centre_eq_bot_of_mu_eq_one (g : Gauge (d + 2)) (hg : g.Good p) (hO : ExcLocal k d O)
    (hμ : mu O = 1) : centre g O = ⊥ ∧ ∀ a : ℝ, 0 < a → ideal g O a = ⊥ := by
  haveI : CharP O p := charP_of_injective_algebraMap (algebraMap k O).injective p
  haveI := completion_isNoetherianRing O p
  haveI := completionFacts_charP (k := k) (O := O) p
  haveI := completionFacts_charP_residue (k := k) (O := O) p
  haveI : IsRegularLocalRing (Completion O) :=
    (completion_isRegularLocalRing_iff O p).mpr ((mu_eq_one_iff p hO).mp hμ)
  haveI : IsDomain (Completion O) := IsRegularLocalRing.isDomain_of_charP (Completion O) p
  have hCD := isClassDD_completion p hO
  have hdimD : ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [completion_ringKrullDim O p]
    refine hO.dim_le.trans_lt ?_
    exact_mod_cast (by omega : d + 1 < d + 2)
  obtain ⟨n, Φ, hproj, hbij, hrank, hideal⟩ :=
    completionFacts_exists_bijective_projection (k := k) (O := O) p
  have hred : IsReductionProjection (Completion O) Φ :=
    ⟨hproj, 0, by rw [zero_add, pow_one, pow_zero, Ideal.one_eq_top, Ideal.mul_top, hideal]⟩
  let x : Fin 0 → Completion O := Fin.elim0
  have hx : Function.Surjective (MvPolynomial.eval₂Hom Φ x) := fun z =>
    ⟨MvPolynomial.C (Function.surjInv hbij.2 z), by
      rw [MvPolynomial.eval₂Hom_C]
      exact Function.surjInv_eq hbij.2 z⟩
  let f : MonicSystem (MvPowerSeries (Fin n) (ResidueField (Completion O))) (Fin 0) :=
    { deg := 1, f := Fin.elim0, monic := fun i => i.elim0, natDegree_eq := fun i => i.elim0,
      deg_pos := one_pos }
  have hf : IsCharacteristicSystem (Completion O) Φ x f :=
    { deg_eq := hrank.symm
      map_eq := fun i => i.elim0 }
  let C : Centre (Fin n) (ResidueField (Completion O)) := Centre.standard 0 fun _ => le_rfl
  have had : f.Admissible Fin.elim0 C := ⟨fun _ => zero_le_one, fun i => i.elim0⟩
  have hle : ENNReal.ofReal (g.psi C.w) ≤ ClassDD.inv (Completion O) g := by
    have hw : C.w = 0 := rfl
    rw [hw, Gauge.psi_zero, ENNReal.ofReal_zero]
    exact zero_le
  have hCa : ∀ a : ℝ, 0 < a → C.ideal a = ⊥ := by
    intro a ha
    refine Ideal.span_eq_bot.mpr ?_
    rintro _ ⟨b, hb, -⟩
    exfalso
    have h0 : exponentWeight C.w b = 0 := by
      simp [exponentWeight, C, Centre.standard]
    linarith
  have hd : ∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal (Completion O) g a = ⊥ := by
    intro a ha ha1
    rw [ClassDD.dIdeal_eq_of_admissible (p := p) hCD g hg hdimD hred hx hf had hle ha ha1, hCa a ha,
      Ideal.map_bot, sup_bot_eq, Set.range_eq_empty, Ideal.span_empty]
  have hmono : ∀ a : ℝ, 1 ≤ a → ClassDD.dIdeal (Completion O) g a ≤ ClassDD.dIdeal (Completion O) g 1 :=
    fun a ha => iInf₂_mono fun F _ => sup_le_sup_left (Ideal.map_mono (F.centre.ideal_antitone ha)) _
  have hinj : ∀ I : Ideal (Completion O), I = ⊥ → I.comap (algebraMap O (Completion O)) = ⊥ := by
    rintro I rfl
    have h := flatLocal_comap_map_eq (A := O) (B := Completion O) (⊥ : Ideal O)
    rwa [Ideal.map_bot] at h
  refine ⟨hinj _ ?_, fun a ha => hinj _ ?_⟩
  · rw [ClassDD.pStar, hd 1 one_pos le_rfl]
    exact (inferInstance : (⊥ : Ideal (Completion O)).IsPrime).radical
  · rcases le_total a 1 with ha1 | ha1
    · exact hd a ha ha1
    · exact le_bot_iff.mp ((hmono a ha1).trans (hd 1 one_pos le_rfl).le)

theorem polynomial_localization (g : Gauge (d + 2)) (hg : g.Good p) (hO : ExcLocal k d O) (hdesc : DescentAt g O)
    (P : Ideal (Polynomial O)) [P.IsPrime] (hP : P = (maximalIdeal O).map Polynomial.C) :
    io g (Localization.AtPrime P) = io g O ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 →
        ideal g (Localization.AtPrime P) a =
          (ideal g O a).map (algebraMap O (Localization.AtPrime P))) ∧
      centre g (Localization.AtPrime P) = (centre g O).map (algebraMap O (Localization.AtPrime P)) := by
  haveI : CharP O p := charP_of_injective_algebraMap (algebraMap k O).injective p
  haveI := completionFacts_polynomial_isLocalHom P hP
  obtain ⟨hO', -⟩ := completionFacts_polynomial_eftLocal p hO P hP
  haveI : CharP (Localization.AtPrime P) p :=
    charP_of_injective_algebraMap (algebraMap k (Localization.AtPrime P)).injective p
  haveI := completion_isNoetherianRing O p
  haveI := completion_isNoetherianRing (Localization.AtPrime P) p
  haveI := completionFacts_charP_residue (k := k) (O := O) p
  haveI := completionFacts_charP_residue (k := k) (O := Localization.AtPrime P) p
  haveI : CharP (ResidueField O) p :=
    charP_of_injective_ringHom (f := (residue O).comp (algebraMap k O)) (RingHom.injective _) p
  have hD₁ := isClassDD_completion p hO
  have hD₂ := isClassDD_completion p hO'
  have hdim₁ : ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [completion_ringKrullDim O p]
    exact hO.dim_le.trans_lt (by exact_mod_cast (by omega : d + 1 < d + 2))
  have hdim₂ : ringKrullDim (Completion (Localization.AtPrime P)) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [completion_ringKrullDim (Localization.AtPrime P) p]
    exact hO'.dim_le.trans_lt (by exact_mod_cast (by omega : d + 1 < d + 2))
  have hι₁ := completionFacts_isLocalCompletion O p
  have hι₂ := completionFacts_isLocalCompletion (Localization.AtPrime P) p
  haveI : Module.Flat O (Localization.AtPrime P) :=
    Module.Flat.trans O (Polynomial O) (Localization.AtPrime P)
  have hflat : ((algebraMap (Localization.AtPrime P) (Completion (Localization.AtPrime P))).comp
      (algebraMap O (Localization.AtPrime P))).Flat :=
    RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  obtain ⟨θ, hθ⟩ := completionFacts_exists_map (algebraMap O (Localization.AtPrime P))
  have hj := completionFacts_polynomial_isPSeparable p P hP
  have hS := completionFacts_polynomial_map_maximalIdeal P hP
  obtain ⟨hio, hd, hps⟩ := ClassDD.io_eq_of_sep (p := p) hD₁ hD₂ g hg hdim₁ hdim₂
    (algebraMap O (Localization.AtPrime P)) hι₁ hι₂ hflat hθ hS hj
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

end Descent

end LargeCharacteristic.Excellent

end
