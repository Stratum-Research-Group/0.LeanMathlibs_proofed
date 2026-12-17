import LargeCharacteristic.Foundations.PBasisFacts

namespace LargeCharacteristic

open scoped TensorProduct

variable {p : ℕ}

section SeparablePointHelpers

variable {R : Type*} [CommRing R]

private theorem sepPoint_map_combination [Fact p.Prime] {S : Type*} [CommRing S] (φ : R →+* S)
    {ι : Type*} (b : ι → R) (a : (ι →₀ ℕ) →₀ R) :
    φ (PBasis.combination p b a) =
      PBasis.combination p (fun i => φ (b i)) (Finsupp.mapRange φ (map_zero φ) a) := by
  have hp := (Fact.out : p.Prime)
  unfold PBasis.combination PBasis.monomial
  rw [Finsupp.sum_mapRange_index (fun μ => by simp [zero_pow hp.ne_zero]), map_finsuppSum]
  refine Finsupp.sum_congr fun μ _ => ?_
  simp [Finsupp.prod, map_prod]

private theorem sepPoint_exists_isPBasis [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    ∃ B : Set k, IsPBasis p (Subtype.val : B → k) := by
  obtain ⟨B, -, hB⟩ := PBasis.exists_isPBasis_superset (p := p) (s := (∅ : Set k))
    (isPIndependent_of_isEmpty (Fact.out : p.Prime).ne_zero _)
  exact ⟨B, hB⟩

private theorem sepPoint_combination_equiv {ι ι' : Type*} (e : ι ≃ ι') (b : ι' → R)
    (a : (ι →₀ ℕ) →₀ R) :
    PBasis.combination p (b ∘ e) a =
      PBasis.combination p b (Finsupp.equivMapDomain (Finsupp.equivCongrLeft e) a) := by
  unfold PBasis.combination PBasis.monomial
  rw [Finsupp.sum_equivMapDomain]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [Finsupp.equivCongrLeft_apply, Finsupp.prod_equivMapDomain]
  rfl

private theorem sepPoint_isRestricted_equiv {ι ι' : Type*} (e : ι ≃ ι') {μ : ι →₀ ℕ}
    (hμ : PBasis.IsRestricted p μ) :
    PBasis.IsRestricted p (Finsupp.equivCongrLeft e μ) := by
  intro i
  rw [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  exact hμ _

private theorem sepPoint_isPIndependent_of_equiv {ι ι' : Type*} (e : ι ≃ ι') {b : ι' → R}
    (h : IsPIndependent p (b ∘ e)) : IsPIndependent p b := by
  intro a ha h0
  let E := Finsupp.equivCongrLeft (M := ℕ) e
  have key : Finsupp.equivMapDomain E (Finsupp.equivMapDomain E.symm a) = a := by
    ext μ; simp
  have h1 := h (Finsupp.equivMapDomain E.symm a) (fun μ hμ => by
      have hμ' : E μ ∈ a.support := by
        simpa [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] using hμ
      have := sepPoint_isRestricted_equiv (p := p) e.symm (ha _ hμ')
      have hE : Finsupp.equivCongrLeft e.symm (E μ) = μ := by
        ext i; simp [E, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
      rwa [hE] at this)
    (by rw [sepPoint_combination_equiv, key]; exact h0)
  rw [← key, h1]
  ext μ; simp [Finsupp.equivMapDomain_apply]

private theorem sepPoint_isPGenerating_of_equiv {ι ι' : Type*} (e : ι ≃ ι') {b : ι' → R}
    (h : IsPGenerating p (b ∘ e)) : IsPGenerating p b := by
  intro x
  obtain ⟨a, ha, hx⟩ := h x
  refine ⟨Finsupp.equivMapDomain (Finsupp.equivCongrLeft e) a, fun μ hμ => ?_, ?_⟩
  · have hμ' : (Finsupp.equivCongrLeft e).symm μ ∈ a.support := by
      simpa [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] using hμ
    have := sepPoint_isRestricted_equiv (p := p) e (ha _ hμ')
    rwa [Equiv.apply_symm_apply] at this
  · rw [← sepPoint_combination_equiv, hx]

end SeparablePointHelpers

section SeparablePointCore

open Polynomial

private theorem separablePoint_infinite (k : Type*) [Field k] [IsSepClosed k] : Infinite k := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite k
  let f : k[X] := X ^ Fintype.card k - X - 1
  have hder : derivative f = -1 := by
    simp [f, derivative_X_pow]
  have hsep : f.Separable := ⟨0, -1, by rw [hder]; ring⟩
  have hdeg : f.degree ≠ 0 := by
    intro h
    have := congrArg derivative (eq_C_of_degree_eq_zero h)
    rw [derivative_C, hder] at this
    exact neg_ne_zero.mpr one_ne_zero this
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root f hdeg hsep
  have h1 : eval x f = -1 := by simp [f, FiniteField.pow_card]
  rw [hx.eq_zero] at h1
  exact one_ne_zero (neg_eq_zero.mp h1.symm)

private theorem separablePoint_core {k C : Type*} [Field k] [IsSepClosed k] [CommRing C]
    [IsDomain C] [Algebra k C] [Algebra.FiniteType k C] (s : Finset (FractionRing C))
    (hs : IsTranscendenceBasis k ((↑) : s → FractionRing C))
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k (s : Set (FractionRing C)))
      (FractionRing C)) :
    Nonempty (C →ₐ[k] k) := by
  classical
  have := separablePoint_infinite k
  let K := FractionRing C
  let x : s → K := (↑)
  let P := MvPolynomial s k
  let Q := FractionRing P
  have hinj : Function.Injective (MvPolynomial.aeval x : P →ₐ[k] K) :=
    algebraicIndependent_iff_injective_aeval.1 hs.1
  letI : Algebra P K := (MvPolynomial.aeval x : P →ₐ[k] K).toRingHom.toAlgebra
  have hPK : ∀ a : P, algebraMap P K a = MvPolynomial.aeval x a := fun _ => rfl
  have hinj' : Function.Injective (algebraMap P K) := hinj
  letI : Algebra Q K := (IsFractionRing.lift hinj').toAlgebra
  have : IsScalarTower P Q K :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap hinj' a).symm
  have : IsScalarTower k P K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hPK]; exact ((MvPolynomial.aeval x).commutes c).symm
  have : Module.IsTorsionFree P K := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj'

  have hr : Set.range x = (s : Set K) := by ext; simp [x]
  have hsepF : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) K := by
    rw [hr]; exact hsep
  have he : (algebraMap Q K).comp (hs.1.aevalEquivField.symm.toRingEquiv : _ ≃+* Q) =
      (RingEquiv.refl K : K ≃+* K).toRingHom.comp
        (algebraMap (IntermediateField.adjoin k (Set.range x)) K) := by
    ext y
    exact hs.1.lift_reprField y
  have : Algebra.IsSeparable Q K := Algebra.IsSeparable.of_equiv_equiv _ (RingEquiv.refl K) he
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range x)) K := hs.isAlgebraic_field
  have : Algebra.EssFiniteType (IntermediateField.adjoin k (Set.range x)) K :=
    Algebra.EssFiniteType.of_comp k _ K
  have : Module.Finite (IntermediateField.adjoin k (Set.range x)) K :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : FiniteDimensional Q K := Module.Finite.of_equiv_equiv _ (RingEquiv.refl K) he
  obtain ⟨α, hα⟩ := Field.exists_primitive_element Q K
  have : Algebra.IsAlgebraic Q K := Algebra.IsAlgebraic.of_finite Q K
  have : Algebra.IsAlgebraic P Q := IsLocalization.isAlgebraic Q (nonZeroDivisors P)
  have : Algebra.IsAlgebraic P K := Algebra.IsAlgebraic.trans P Q K
  obtain ⟨y, hy0, hθ⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := P) α).exists_integral_multiple
  set θ : K := y • α with hθdef
  have hyK : algebraMap P K y ≠ 0 := (map_ne_zero_iff _ hinj').mpr hy0
  have hθtop : IntermediateField.adjoin Q {θ} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have hα' : α = (algebraMap P K y)⁻¹ * θ := by
      rw [hθdef, Algebra.smul_def, inv_mul_cancel_left₀ hyK]
    rw [hα']
    refine mul_mem (inv_mem ?_) (IntermediateField.mem_adjoin_simple_self Q θ)
    rw [IsScalarTower.algebraMap_apply P Q K]
    exact IntermediateField.algebraMap_mem _ _

  set g := minpoly P θ with hgdef
  have hgQ : minpoly Q θ = g.map (algebraMap P Q) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' Q hθ
  have hgsep : (g.map (algebraMap P Q)).Separable := by
    rw [← hgQ]; exact Algebra.IsSeparable.isSeparable Q θ
  obtain ⟨u, v, huv⟩ := hgsep
  obtain ⟨bU, hbU, hU⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors P) u
  obtain ⟨bV, hbV, hV⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors P) v
  set U := IsLocalization.integerNormalization (nonZeroDivisors P) u
  set V := IsLocalization.integerNormalization (nonZeroDivisors P) v
  have hid : Polynomial.C bV * U * g + Polynomial.C bU * V * derivative g = Polynomial.C (bU * bV) := by
    apply Polynomial.map_injective (algebraMap P Q) (IsFractionRing.injective P Q)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      hU, hV, Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
    linear_combination (Polynomial.C (algebraMap P Q bU) * Polynomial.C (algebraMap P Q bV)) * huv

  have hsub : (IntermediateField.adjoin Q {θ}).toSubalgebra = Algebra.adjoin Q {θ} :=
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic θ)
  have hden : ∀ z : K, ∃ b : P, b ≠ 0 ∧ b • z ∈ Algebra.adjoin P {θ} := by
    intro z
    have hz : z ∈ Algebra.adjoin Q {θ} := by
      rw [← hsub, hθtop]; exact IntermediateField.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨q, rfl⟩ := hz
    obtain ⟨b, hb, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors P) q
    refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors P) q, ?_⟩
    show Polynomial.aeval θ (IsLocalization.integerNormalization (nonZeroDivisors P) q) =
      b • Polynomial.aeval θ q
    rw [← Polynomial.aeval_map_algebraMap Q, hq]
    exact (Polynomial.aeval θ).map_smul_of_tower b q
  choose b hb0 hbmem using hden
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := k) (A := C)
  set D : P := bU * bV * ∏ c ∈ t, b (algebraMap C K c) with hDdef
  have hD0 : D ≠ 0 := mul_ne_zero (mul_ne_zero (nonZeroDivisors.ne_zero hbU)
    (nonZeroDivisors.ne_zero hbV)) (Finset.prod_ne_zero_iff.mpr fun c _ => hb0 _)
  obtain ⟨s0, hs0⟩ : ∃ s0 : s → k, MvPolynomial.eval s0 D ≠ 0 := by
    by_contra h
    push Not at h
    exact hD0 (MvPolynomial.funext fun z => by simpa using h z)
  set ψ0 : P →+* k := MvPolynomial.eval s0 with hψ0

  have hmonic : g.Monic := minpoly.monic hθ
  have hdeg : (g.map ψ0).degree ≠ 0 := by
    intro h
    have h' := Polynomial.natDegree_eq_of_degree_eq_some h
    rw [hmonic.natDegree_map] at h'
    exact (minpoly.natDegree_pos hθ).ne' h'
  have hc : ψ0 bU * ψ0 bV ≠ 0 := by
    intro h0
    apply hs0
    rw [hDdef, map_mul, map_mul, h0, zero_mul]
  have hsepψ : (g.map ψ0).Separable := by
    have hid' := congrArg (Polynomial.map ψ0) hid
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, map_mul] at hid'
    have hinv : Polynomial.C (ψ0 bU * ψ0 bV)⁻¹ * (Polynomial.C (ψ0 bU) * Polynomial.C (ψ0 bV)) = 1 := by
      rw [← Polynomial.C_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
    refine ⟨Polynomial.C (ψ0 bU * ψ0 bV)⁻¹ * Polynomial.C (ψ0 bV) * U.map ψ0,
      Polynomial.C (ψ0 bU * ψ0 bV)⁻¹ * Polynomial.C (ψ0 bU) * V.map ψ0, ?_⟩
    linear_combination Polynomial.C (ψ0 bU * ψ0 bV)⁻¹ * hid' + hinv
  obtain ⟨t0, ht0⟩ := IsSepClosed.exists_root (g.map ψ0) hdeg hsepψ
  have hroot : eval₂ ψ0 t0 g = 0 := by rw [← Polynomial.eval_map]; exact ht0

  let R : Subalgebra P K := Algebra.adjoin P {θ}
  let Ψ : R →+* k := (AdjoinRoot.lift ψ0 t0 hroot).comp
    (minpoly.equivAdjoin hθ).symm.toAlgHom.toRingHom
  have hΨ : ∀ a : P, Ψ (algebraMap P R a) = ψ0 a := by
    intro a
    show AdjoinRoot.lift ψ0 t0 hroot ((minpoly.equivAdjoin hθ).symm (algebraMap P R a)) = ψ0 a
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

  set d : K := algebraMap P K D with hddef
  have hd0 : d ≠ 0 := (map_ne_zero_iff _ hinj').mpr hD0
  have hdR : ∀ j : ℕ, d ^ j ∈ R := fun j => R.pow_mem (R.algebraMap_mem D) j
  let R' : Subalgebra P K :=
    { carrier := {z | ∃ n : ℕ, d ^ n * z ∈ R}
      mul_mem' := by
        rintro a c ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have := R.mul_mem hn hm
        rwa [show d ^ n * a * (d ^ m * c) = d ^ (n + m) * (a * c) by ring] at this
      add_mem' := by
        rintro a c ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have := R.add_mem (R.mul_mem (hdR m) hn) (R.mul_mem (hdR n) hm)
        rwa [show d ^ m * (d ^ n * a) + d ^ n * (d ^ m * c) = d ^ (n + m) * (a + c) by ring] at this
      algebraMap_mem' := fun a => ⟨0, by simpa using R.algebraMap_mem a⟩ }
  have hle : R ≤ R' := fun z hz => ⟨0, by simpa using hz⟩
  letI : Algebra R R' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hRR' : ∀ r : R, ((algebraMap R R' r : R') : K) = r := fun _ => rfl
  let dR : R := ⟨d, R.algebraMap_mem D⟩
  have hdinv : d⁻¹ ∈ R' := ⟨1, by rw [pow_one, mul_inv_cancel₀ hd0]; exact R.one_mem⟩
  have hunitR' : IsUnit (algebraMap R R' dR) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨d⁻¹, hdinv⟩, Subtype.ext ?_⟩
    show d * d⁻¹ = 1
    exact mul_inv_cancel₀ hd0
  have : IsLocalization.Away dR R' := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact hunitR'.pow n
    · rintro ⟨z, n, hn⟩
      refine ⟨(⟨d ^ n * z, hn⟩, ⟨dR ^ n, n, rfl⟩), Subtype.ext ?_⟩
      show z * d ^ n = d ^ n * z
      ring
    · intro a c h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      exact Subalgebra.inclusion_injective hle h
  have hΨd : IsUnit (Ψ dR) := by
    have : dR = algebraMap P R D := rfl
    rw [this, hΨ]
    exact isUnit_iff_ne_zero.mpr hs0
  let Φ0 : R' →+* k := IsLocalization.Away.lift dR hΨd

  have hgen : ∀ c ∈ t, algebraMap C K c ∈ R' := by
    intro c hc
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun c => b (algebraMap C K c)) hc
    refine ⟨1, ?_⟩
    have hmem := R.smul_mem (hbmem (algebraMap C K c)) (bU * bV * e)
    rw [pow_one, hddef, hDdef, he]
    convert hmem using 1
    rw [smul_smul, Algebra.smul_def,
      show bU * bV * e * b (algebraMap C K c) = bU * bV * (b (algebraMap C K c) * e) by ring]
  have hZ : ∀ c : C, algebraMap C K c ∈ R' := by
    have htop : (⊤ : Subalgebra k C) ≤
        (R'.restrictScalars k).comap (IsScalarTower.toAlgHom k C K) := by
      rw [← ht, Algebra.adjoin_le_iff]
      intro c hc
      exact hgen c hc
    intro c
    exact htop Algebra.mem_top
  let Φ : C →+* k := Φ0.comp ((algebraMap C K).codRestrict R' hZ)
  refine ⟨{ toRingHom := Φ, commutes' := fun c => ?_ }⟩
  have hcK : (algebraMap C K (algebraMap k C c)) = algebraMap P K (algebraMap k P c) :=
    (IsScalarTower.algebraMap_apply k C K c).symm.trans (IsScalarTower.algebraMap_apply k P K c)
  have hkey : (algebraMap C K).codRestrict R' hZ (algebraMap k C c) =
      algebraMap R R' (algebraMap P R (algebraMap k P c)) := Subtype.ext hcK
  show Φ0 ((algebraMap C K).codRestrict R' hZ (algebraMap k C c)) = c
  rw [hkey, IsLocalization.Away.lift_eq, hΨ, hψ0, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]

end SeparablePointCore

section SeparablePointPowers

private theorem sepPoint_mem_range_of_pow_prime_mem [Fact p.Prime] {k Ω : Type*} [Field k]
    [Field Ω] [CharP k p] [CharP Ω p] {j : k →+* Ω} (hj : IsPSeparable p j) {a : Ω}
    (ha : a ^ p ∈ j.range) : a ∈ j.range := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨c, hc⟩ := ha
  obtain ⟨B, hB⟩ := sepPoint_exists_isPBasis (p := p) k
  obtain ⟨A, hAr, hA⟩ := hB.isPGenerating c
  have hind := hj B hB.isPIndependent
  have h1 : PBasis.combination p (fun x : B => j x) (Finsupp.mapRange j (map_zero j) A) =
      PBasis.combination p (fun x : B => j x) (Finsupp.single 0 a) := by
    rw [← sepPoint_map_combination, hA, hc, PBasis.combination_single hp.ne_zero,
      PBasis.monomial_zero, mul_one]
  have h2 := hind.eq_of_combination_eq (fun μ hμ => hAr μ (Finsupp.support_mapRange hμ))
    (fun μ hμ => by
      have := Finsupp.support_single_subset hμ
      rw [Finset.mem_singleton] at this
      subst this
      exact PBasis.isRestricted_zero hp.pos) h1
  refine ⟨A 0, ?_⟩
  have := congrArg (· 0) h2
  simpa using this

private theorem sepPoint_combination_sum [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    {ι κ : Type*} (b : κ → R) (s : Finset ι) (T : ι → (κ →₀ ℕ) →₀ R) :
    PBasis.combination p b (∑ i ∈ s, T i) = ∑ i ∈ s, PBasis.combination p b (T i) := by
  have hp := (Fact.out : p.Prime)
  unfold PBasis.combination
  rw [Finsupp.sum_finsetSum_index]
  · intro μ; simp [zero_pow hp.ne_zero]
  · intro μ c₁ c₂; rw [add_pow_char, add_mul]

private theorem sepPoint_isPSeparable_algebraMap [Fact p.Prime] {k K : Type*} [Field k] [Field K]
    [CharP k p] [Algebra k K] [Algebra.IsSeparable k K] : IsPSeparable p (algebraMap k K) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨B, hB⟩ := sepPoint_exists_isPBasis (p := p) k
  exact (isPSeparable_iff_exists_isPBasis _).mpr
    ⟨B, hB, (IsPBasis.algebraMap_of_isSeparable (k' := K) hB).isPIndependent⟩

end SeparablePointPowers

section PowersAndPoints

variable {k K : Type*} [Field k] [Field K]

theorem separable_linearIndependent_pow [Fact p.Prime] [CharP k p] [CharP K p] (j : k →+* K)
    (hj : IsPSeparable p j) {ι : Type*} {y : ι → K}
    (hy : letI := j.toAlgebra; LinearIndependent k y) :
    letI := j.toAlgebra; LinearIndependent k (fun i => y i ^ p) := by
  classical
  letI := j.toAlgebra
  have hp := (Fact.out : p.Prime)
  have hy' := linearIndependent_iff'.mp hy
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  obtain ⟨B, hB⟩ := sepPoint_exists_isPBasis (p := p) k
  have hind := hj B hB.isPIndependent
  choose A hAr hA using fun i => hB.isPGenerating (g i)
  let T : ι → (B →₀ ℕ) →₀ K := fun i => Finsupp.mapRange (fun c => j c * y i) (by simp) (A i)
  have hTi : ∀ i, PBasis.combination p (fun x : B => j x) (T i) = y i ^ p * j (g i) := by
    intro i
    rw [← hA i, sepPoint_map_combination]
    unfold PBasis.combination
    rw [Finsupp.sum_mapRange_index (fun μ => by simp [zero_pow hp.ne_zero]),
      Finsupp.sum_mapRange_index (fun μ => by simp [zero_pow hp.ne_zero]), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun μ _ => ?_
    rw [mul_pow]; ring
  have hcomb : PBasis.combination p (fun x : B => j x) (∑ i ∈ s, T i) = 0 := by
    rw [sepPoint_combination_sum]
    simp_rw [hTi]
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
  have hT0 := hind _ (fun μ hμ => by
      obtain ⟨i, -, hμi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hμ)
      exact hAr i μ (Finsupp.support_mapRange hμi)) hcomb
  have hzero : ∀ μ, ∀ i ∈ s, A i μ = 0 := by
    intro μ
    refine hy' s (fun i => A i μ) ?_
    have := congrArg (· μ) hT0
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [T, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  have hAi : A i = 0 := by ext μ; exact hzero μ i hi
  rw [← hA i, hAi]
  simp [PBasis.combination]

theorem separable_exists_algHom [Fact p.Prime] [CharP k p] [IsSepClosed k] {C : Type*}
    [CommRing C] [IsDomain C] [Algebra k C] [Algebra.FiniteType k C]
    (hsep : IsPSeparable p (algebraMap k (FractionRing C))) : Nonempty (C →ₐ[k] k) := by
  have hp := (Fact.out : p.Prime)
  have : ExpChar k p := ExpChar.prime hp
  have H : ∀ s : Finset (FractionRing C), LinearIndepOn k id (s : Set (FractionRing C)) →
      LinearIndepOn k (fun x => x ^ p) (s : Set (FractionRing C)) := by
    intro s hs
    have : CharP (FractionRing C) p :=
      charP_of_injective_algebraMap (algebraMap k (FractionRing C)).injective p
    have e : (algebraMap k (FractionRing C)).toAlgebra =
        (inferInstance : Algebra k (FractionRing C)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    have h1 := separable_linearIndependent_pow (algebraMap k (FractionRing C)) hsep
      (y := fun z : (s : Set (FractionRing C)) => (z : FractionRing C)) (by rw [e]; exact hs)
    rw [e] at h1
    exact h1
  obtain ⟨s, hs, hs'⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hp H
  exact separablePoint_core s hs hs'

theorem separable_exists_common_zero [Fact p.Prime] [CharP k p] [CharP K p] [IsSepClosed k]
    (j : k →+* K) (hj : IsPSeparable p j) {τ : Type*} [Finite τ] (S : Set (MvPolynomial τ k))
    (h : ∃ z : τ → K, ∀ E ∈ S, MvPolynomial.eval₂ j z E = 0) :
    ∃ z : τ → k, ∀ E ∈ S, MvPolynomial.eval z E = 0 := by
  classical
  obtain ⟨z, hz⟩ := h
  letI := j.toAlgebra
  have : Fintype τ := Fintype.ofFinite τ
  let φ : MvPolynomial τ k →ₐ[k] K := MvPolynomial.aeval z
  have : Algebra.FiniteType k φ.range :=
    Algebra.FiniteType.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hinj : Function.Injective (algebraMap φ.range K) := Subtype.val_injective
  have hsepC : IsPSeparable p (algebraMap k (FractionRing φ.range)) := by
    apply IsPSeparable.of_comp (j₂ := IsFractionRing.lift hinj)
    have hcomp : (IsFractionRing.lift hinj).comp (algebraMap k (FractionRing φ.range)) = j := by
      ext c
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply k φ.range (FractionRing φ.range),
        IsFractionRing.lift_algebraMap]
      rfl
    rw [hcomp]
    exact hj
  obtain ⟨ψ⟩ := separable_exists_algHom (p := p) hsepC
  refine ⟨fun i => ψ (φ.rangeRestrict (MvPolynomial.X i)), fun E hE => ?_⟩
  have hρ : ψ.comp φ.rangeRestrict =
      MvPolynomial.aeval (fun i => ψ (φ.rangeRestrict (MvPolynomial.X i))) :=
    MvPolynomial.algHom_ext fun i => by simp
  have h0 : φ.rangeRestrict E = 0 :=
    Subtype.ext (by simpa [φ, MvPolynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hz E hE)
  rw [← MvPolynomial.coe_aeval_eq_eval, ← hρ]
  show ψ (φ.rangeRestrict E) = 0
  rw [h0, map_zero]

end PowersAndPoints

section Closures

theorem isPSeparable_algebraMap_separableClosure [Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] : IsPSeparable p (algebraMap k (SeparableClosure k)) := by
  have : CharP (SeparableClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (SeparableClosure k)).injective p
  obtain ⟨B, hB⟩ := sepPoint_exists_isPBasis (p := p) k
  exact (isPSeparable_iff_exists_isPBasis _).mpr
    ⟨B, hB, (IsPBasis.algebraMap_of_isSeparable (k' := SeparableClosure k) hB).isPIndependent⟩

theorem IsPSeparable.of_isSeparable_extension [Fact p.Prime] {k k' K K' : Type*} [Field k]
    [Field k'] [Field K] [Field K'] [CharP k p] [CharP k' p] [Algebra k K] [Algebra k' K']
    [Algebra.IsSeparable k K] [Algebra.IsSeparable k' K'] {j : k →+* k'} (hj : IsPSeparable p j)
    (J : K →+* K') (hJ : J.comp (algebraMap k K) = (algebraMap k' K').comp j) :
    IsPSeparable p J := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap k' K').injective p
  obtain ⟨B, hB⟩ := sepPoint_exists_isPBasis (p := p) k
  have hind := (hj.comp (sepPoint_isPSeparable_algebraMap (p := p) (k := k') (K := K')))
    B hB.isPIndependent
  have hBK := IsPBasis.algebraMap_of_isSeparable (k' := K) hB
  let f : B → K := fun x => algebraMap k K x
  have hf : Function.Injective f :=
    (algebraMap k K).injective.comp Subtype.val_injective
  let e := Equiv.ofInjective f hf
  have he : ∀ x, (e x : K) = f x := fun x => rfl
  refine (isPSeparable_iff_exists_isPBasis J).mpr ⟨Set.range f, ⟨?_, ?_⟩, ?_⟩
  · refine sepPoint_isPIndependent_of_equiv e ?_
    have : ((Subtype.val : Set.range f → K) ∘ e) = f := funext he
    rw [this]; exact hBK.isPIndependent
  · refine sepPoint_isPGenerating_of_equiv e ?_
    have : ((Subtype.val : Set.range f → K) ∘ e) = f := funext he
    rw [this]; exact hBK.isPGenerating
  · refine sepPoint_isPIndependent_of_equiv e ?_
    have : ((fun x : Set.range f => J x) ∘ e) = fun x : B => (algebraMap k' K').comp j x := by
      funext x
      simp only [Function.comp_apply, he, f]
      rw [← RingHom.comp_apply, hJ]
    rw [this]; exact hind

theorem IsPSeparable.mem_range_of_pow_mem [Fact p.Prime] {k Ω : Type*} [Field k] [Field Ω]
    [CharP k p] [CharP Ω p] {j : k →+* Ω} (hj : IsPSeparable p j) {a : Ω} {e : ℕ}
    (ha : a ^ (p ^ e) ∈ j.range) : a ∈ j.range := by
  induction e generalizing a with
  | zero => simpa using ha
  | succ e ih =>
    apply sepPoint_mem_range_of_pow_prime_mem hj
    apply ih
    rw [← pow_mul, ← pow_succ']
    exact ha

theorem finite_isSeparable_of_adjoin_pow_eq_top [Fact p.Prime] {K L : Type*} [Field K] [Field L]
    [CharP K p] [CharP L p] [Algebra K L] (hfg : (⊤ : IntermediateField K L).FG)
    (h : IntermediateField.adjoin K (Set.range fun x : L => x ^ p) = ⊤) :
    FiniteDimensional K L ∧ Algebra.IsSeparable K L := by
  have : Algebra.EssFiniteType K L := IntermediateField.fg_top_iff.mp hfg
  let S : IntermediateField K L :=
    { carrier := {x | KaehlerDifferential.D K L x = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        simp [Derivation.leibniz, ha, hb]
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        simp [ha, hb]
      algebraMap_mem' := fun r => by simp
      inv_mem' := fun x hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        simp [Derivation.leibniz_inv, hx] }
  have hS : IntermediateField.adjoin K (Set.range fun x : L => x ^ p) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    show KaehlerDifferential.D K L (x ^ p) = 0
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, CharP.cast_eq_zero, zero_smul]
  have hD : ∀ x : L, KaehlerDifferential.D K L x = 0 := fun x =>
    hS (by rw [h]; exact IntermediateField.mem_top)
  have : Algebra.FormallyUnramified K L := by
    refine ⟨(subsingleton_iff_forall_eq 0).mpr fun y => ?_⟩
    have : (⊤ : Submodule L Ω[L⁄K]) ≤ ⊥ := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      simp [hD x]
    exact this trivial
  exact ⟨Algebra.FormallyUnramified.finite_of_free K L, Algebra.FormallyUnramified.isSeparable K L⟩

end Closures

end LargeCharacteristic
