import Foliation.AllRanks.Local.TowerCharts.IntegralPartLocalNormal
import Foliation.Algebra.RegularLocalUFD
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts IsLocalRing UniqueFactorizationMonoid

section UFD

variable {α : Type*} [CommRing α] [IsDomain α] [UniqueFactorizationMonoid α]

theorem exists_unit_mul_prod_pow_of_pow_mul_prod_pow {r : ℕ} (p : Fin r → α) (hp : ∀ i, Prime (p i)) (hna : ∀ i j, Associated (p i) (p j) → i = j)
    {z w : α} (hw : IsUnit w) {D : ℕ} (hD : 0 < D) (a b : Fin r → ℕ)
    (h : z ^ D * ∏ i, p i ^ a i = w * ∏ i, p i ^ b i) :
    ∃ c : Fin r → ℕ, (∀ i, D * c i + a i = b i) ∧ ∃ w' : α, IsUnit w' ∧ z = w' * ∏ i, p i ^ c i := by
  classical
  letI : StrongNormalizationMonoid α := UniqueFactorizationMonoid.normalizationMonoid
  have hp0 : ∀ i, p i ≠ 0 := fun i => (hp i).ne_zero
  have hmon0 : ∀ e : Fin r → ℕ, (∏ i, p i ^ e i) ≠ 0 := fun e =>
    Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (hp0 i))
  have hz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hD.ne', zero_mul] at h
    exact mul_ne_zero hw.ne_zero (hmon0 b) h.symm
  let M : (Fin r → ℕ) → Multiset α := fun e => ∑ i, e i • ({normalize (p i)} : Multiset α)
  have hNF : ∀ e : Fin r → ℕ, normalizedFactors (∏ i, p i ^ e i) = M e := by
    intro e
    rw [Finset.prod_eq_multiset_prod, normalizedFactors_multiset_prod]
    · rw [Multiset.map_map]
      simp only [Function.comp_def, normalizedFactors_pow, normalizedFactors_irreducible (hp _).irreducible]
      rw [← Finset.sum_eq_multiset_sum]
    · intro hm
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hm
      exact pow_ne_zero _ (hp0 i) hi
  have hnorm : ∀ i j, normalize (p i) = normalize (p j) → i = j := fun i j hij =>
    hna i j (normalize_eq_normalize_iff_associated.1 hij)
  have hcount : ∀ (e : Fin r → ℕ) (j : Fin r), (M e).count (normalize (p j)) = e j := by
    intro e j
    simp only [M, Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [if_neg (fun h => hij (hnorm j i h).symm), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hmemM : ∀ (e : Fin r → ℕ) q, q ∈ M e → ∃ i, q = normalize (p i) := by
    intro e q hq
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hq
    exact ⟨i, Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul hi)⟩
  have key : D • normalizedFactors z + M a = M b := by
    have := congrArg normalizedFactors h
    rw [normalizedFactors_mul (pow_ne_zero _ hz) (hmon0 a), normalizedFactors_mul hw.ne_zero (hmon0 b),
      normalizedFactors_pow, normalizedFactors_of_isUnit hw, zero_add, hNF, hNF] at this
    exact this
  let c : Fin r → ℕ := fun j => (normalizedFactors z).count (normalize (p j))
  have hFz : normalizedFactors z = M c := by
    ext q
    by_cases hq : ∃ j, q = normalize (p j)
    · obtain ⟨j, rfl⟩ := hq
      rw [hcount]
    · have h1 : q ∉ normalizedFactors z := by
        intro hqz
        have hqb : q ∈ M b := by
          rw [← key]
          exact Multiset.mem_add.2 (Or.inl (Multiset.mem_nsmul.2 ⟨hD.ne', hqz⟩))
        exact hq (hmemM b q hqb)
      have h2 : q ∉ M c := fun hm => hq (hmemM c q hm)
      rw [Multiset.count_eq_zero.2 h1, Multiset.count_eq_zero.2 h2]
  refine ⟨c, fun i => ?_, ?_⟩
  · have := congrArg (Multiset.count (normalize (p i))) key
    rw [Multiset.count_add, Multiset.count_nsmul, hcount, hcount] at this
    exact this
  · have hass : Associated z (∏ i, p i ^ c i) :=
      (associated_iff_normalizedFactors_eq_normalizedFactors hz (hmon0 c)).2 (by rw [hFz, hNF])
    obtain ⟨u, hu⟩ := hass
    refine ⟨((u⁻¹ : αˣ) : α), Units.isUnit _, ?_⟩
    rw [← hu, mul_comm, mul_assoc, Units.mul_inv, mul_one]

end UFD

section Chart

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D}

theorem mem_Ktil_of_pow_chartRootOrder_eq_one {ζ : E} (h : ζ ^ C.chartRootOrder = 1) : ζ ∈ C.chartGaloisExtension :=
  IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl h)))

theorem xPrimeE_mem_Ktil (i : Fin C.r) : C.xPrimeE i ∈ C.chartGaloisExtension :=
  IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem n_mem_Ktil (i : Fin D.numBoundary) : D.n i ∈ C.chartGaloisExtension :=
  IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨i, rfl⟩))

theorem mem_Ktil_of_mem_rootSet {z : E} (hz : z ∈ C.rootSet) : z ∈ C.chartGaloisExtension :=
  IntermediateField.subset_adjoin _ _ (Or.inr hz)

theorem laurentMonomial_mem_Ktil (b : Fin C.r → ℤ) : C.laurentMonomial b ∈ C.chartGaloisExtension :=
  C.chartGaloisExtension.toSubfield.prod_mem (fun j _ => C.chartGaloisExtension.toSubfield.zpow_mem (xPrimeE_mem_Ktil j) _)

theorem monomial_mem_Ktil (b : Fin C.r → ℕ) : C.monomial b ∈ C.chartGaloisExtension :=
  C.chartGaloisExtension.toSubfield.prod_mem (fun j _ => C.chartGaloisExtension.toSubfield.pow_mem (xPrimeE_mem_Ktil j) _)

theorem mem_Ktil_of_isHomogeneous {y : E} (hy : D.IsHomogeneous y) : y ∈ C.chartGaloisExtension := by
  obtain ⟨k₀, hk₀, al, rfl⟩ := hy
  exact C.chartGaloisExtension.mul_mem (mem_Ktil_of_mem_K hk₀)
    (C.chartGaloisExtension.toSubfield.prod_mem (fun i _ => C.chartGaloisExtension.toSubfield.zpow_mem (n_mem_Ktil i) _))

theorem sigmaE_eq_n_div_laurentMonomial (hA : C.MonomialCondition) (i : Fin D.numBoundary) : C.sigmaE i = D.n i / C.laurentMonomial (C.boundaryExponent i) := by
  rw [hA.2.2.2.2.2.2.2.2.2 i, mul_div_cancel_right₀ _ (laurentMonomial_ne_zero hA _)]; rfl

theorem sigmaE_mem_Ktil (hA : C.MonomialCondition) (i : Fin D.numBoundary) : C.sigmaE i ∈ C.chartGaloisExtension := by
  rw [sigmaE_eq_n_div_laurentMonomial hA i]; exact C.chartGaloisExtension.div_mem (n_mem_Ktil i) (laurentMonomial_mem_Ktil _)

theorem a_mem_rootSet (hB : C.CoordinateCondition) (p : Fin C.c) (ha : C.center p ≠ 0) : C.center p ∈ C.rootSet := by
  obtain ⟨-, -, hrest⟩ := hB p
  rcases hrest with h | ⟨-, -, -, hirr, hroot, -⟩
  · exact absurd h ha
  refine ⟨p, ha, ?_⟩
  have hP0 : (C.centerPoly p).map (algebraMap _ E) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hirr.ne_zero
  rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hroot

theorem a_mem_Ktil (hB : C.CoordinateCondition) (p : Fin C.c) : C.center p ∈ C.chartGaloisExtension := by
  by_cases ha : C.center p = 0
  · rw [ha]; exact C.chartGaloisExtension.zero_mem
  · exact mem_Ktil_of_mem_rootSet (a_mem_rootSet hB p ha)

theorem uE_eq_sub_div_laurentMonomial (hA : C.MonomialCondition) (hB : C.CoordinateCondition) (p : Fin C.c) : C.uE p = (C.y p - C.center p) / C.laurentMonomial (C.radiusExponent p) := by
  rw [← (hB p).1, mul_div_cancel_right₀ _ (laurentMonomial_ne_zero hA _)]; rfl

theorem uE_mem_Ktil (hA : C.MonomialCondition) (hB : C.CoordinateCondition) (p : Fin C.c) : C.uE p ∈ C.chartGaloisExtension := by
  rw [uE_eq_sub_div_laurentMonomial hA hB p]
  exact C.chartGaloisExtension.div_mem (C.chartGaloisExtension.sub_mem (mem_Ktil_of_isHomogeneous (hB p).2.1) (a_mem_Ktil hB p)) (laurentMonomial_mem_Ktil _)

theorem tt_mem_Ktil [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) (j : Fin C.d) : C.transcendenceBasis j ∈ C.chartGaloisExtension :=
  mem_Ktil_of_mem_K (tt_mem_K hV hR j)

theorem vars_mem_Ktil (hA : C.MonomialCondition) (hB : C.CoordinateCondition) (v : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c) :
    ((C.vars v : C.R) : E) ∈ C.chartGaloisExtension := by
  rcases v with i | i | p
  · exact xPrimeE_mem_Ktil i
  · exact sigmaE_mem_Ktil hA i
  · exact uE_mem_Ktil hA hB p

theorem vars_mem_S (hA : C.MonomialCondition) (hB : C.CoordinateCondition) (v : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c) :
    ((C.vars v : C.R) : E) ∈ C.S := ⟨(C.vars v).2, vars_mem_Ktil hA hB v⟩

theorem exists_powerSeries_hom_vars (hH : IsHenselizationAtOrigin C.κ C.R C.vars) [IsLocalRing C.R] (v : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c) :
    ∃ ψ : C.R →+* PowerSeries C.κ, ψ (C.vars v) = PowerSeries.X ∧ (∀ v', v' ≠ v → ψ (C.vars v') = 0) ∧
      ∀ z ∈ maximalIdeal C.R, ψ z ∈ Ideal.span {(PowerSeries.X : PowerSeries C.κ)} := by
  classical
  obtain ⟨-, hHL, hy, hspan, hUP⟩ := hH
  letI : HenselianLocalRing (PowerSeries C.κ) := Curves.Local.Derivations.mvPowerSeries_henselian Unit C.κ
  let b : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c → PowerSeries C.κ := fun v' => if v' = v then PowerSeries.X else 0
  have hX : PowerSeries.X ∈ maximalIdeal (PowerSeries C.κ) := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨w, hw⟩
    have := congrArg (PowerSeries.coeff 0) w.mul_inv
    rw [hw, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_one] at this
    exact zero_ne_one this
  have hb : ∀ v', b v' ∈ maximalIdeal (PowerSeries C.κ) := fun v' => by
    simp only [b]; split_ifs
    · exact hX
    · exact Ideal.zero_mem _
  obtain ⟨ψ, ⟨-, hψv⟩, -⟩ := hUP (PowerSeries C.κ) b hb
  refine ⟨ψ, by rw [hψv]; simp [b], fun v' hv' => by rw [hψv]; simp [b, hv'], fun z hz => ?_⟩
  have hle : Ideal.map ψ (maximalIdeal C.R) ≤ Ideal.span {(PowerSeries.X : PowerSeries C.κ)} := by
    rw [← hspan, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨v', rfl⟩, rfl⟩
    rw [SetLike.mem_coe, hψv]
    simp only [b]; split_ifs
    · exact Ideal.subset_span rfl
    · exact Ideal.zero_mem _
  exact hle (Ideal.mem_map_of_mem ψ hz)

theorem vars_not_mem_maximalIdeal_sq (hH : IsHenselizationAtOrigin C.κ C.R C.vars) [IsLocalRing C.R] (v : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c) :
    C.vars v ∉ maximalIdeal C.R ^ 2 := by
  obtain ⟨ψ, hψv, -, hψm⟩ := exists_powerSeries_hom_vars hH v
  intro hmem
  have hmap : Ideal.map ψ (maximalIdeal C.R ^ 2) ≤ Ideal.span {(PowerSeries.X : PowerSeries C.κ) ^ 2} := by
    rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
    apply Ideal.pow_right_mono ?_ 2
    rw [Ideal.map_le_iff_le_comap]
    intro z hz; exact hψm z hz
  have h := hmap (Ideal.mem_map_of_mem ψ hmem)
  rw [hψv, Ideal.mem_span_singleton'] at h
  obtain ⟨g, hg⟩ := h
  have := congrArg (PowerSeries.coeff 1) hg
  rw [mul_comm, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X] at this
  simp at this

theorem vars_not_associated (hH : IsHenselizationAtOrigin C.κ C.R C.vars) [IsLocalRing C.R] {v v' : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c} (hne : v ≠ v') :
    ¬ Associated (C.vars v) (C.vars v') := by
  obtain ⟨ψ, hψv, hψo, -⟩ := exists_powerSeries_hom_vars hH v
  rintro ⟨w, hw⟩
  have := congrArg ψ hw
  rw [map_mul, hψv, hψo v' (Ne.symm hne)] at this
  have hu : IsUnit (ψ w) := (Units.isUnit w).map ψ
  have hX0 : (PowerSeries.X : PowerSeries C.κ) ≠ 0 := PowerSeries.X_ne_zero
  exact hu.ne_zero ((mul_eq_zero.1 this).resolve_left hX0)

theorem vars_mem_maximalIdeal (hH : IsHenselizationAtOrigin C.κ C.R C.vars) [IsLocalRing C.R] (v : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c) :
    C.vars v ∈ maximalIdeal C.R := by
  obtain ⟨-, hHL, hy, -⟩ := hH
  exact hy v

theorem uniqueFactorizationMonoid_R [CharZero k] (hH : IsHenselizationAtOrigin C.κ C.R C.vars) : UniqueFactorizationMonoid C.R := by
  haveI := isRegularLocalRing_R hH
  exact (Algebra.uniqueFactorization_of_isRegularLocalRing C.R).2

theorem monomialParam_prime [CharZero k] (hH : IsHenselizationAtOrigin C.κ C.R C.vars) (i : Fin C.r) : Prime (C.monomialParam i) := by
  haveI := uniqueFactorizationMonoid_R hH
  haveI := isLocalRing_R hH
  apply UniqueFactorizationMonoid.irreducible_iff_prime.1
  have hm : C.monomialParam i ∈ maximalIdeal C.R := vars_mem_maximalIdeal hH (.inl i)
  refine ⟨fun hu => (mem_maximalIdeal _).1 hm hu, fun a b hab => ?_⟩
  by_contra hcon
  push_neg at hcon
  apply vars_not_mem_maximalIdeal_sq hH (.inl i)
  show C.monomialParam i ∈ maximalIdeal C.R ^ 2
  rw [hab, sq]
  exact Ideal.mul_mem_mul ((mem_maximalIdeal _).2 hcon.1) ((mem_maximalIdeal _).2 hcon.2)

theorem monomialParam_eq_of_associated (hH : IsHenselizationAtOrigin C.κ C.R C.vars) [IsLocalRing C.R] (i j : Fin C.r) (h : Associated (C.monomialParam i) (C.monomialParam j)) :
    i = j := by
  by_contra hne
  exact vars_not_associated hH (v := .inl i) (v' := .inl j) (fun h' => hne (Sum.inl_injective h')) h

theorem isUnitMulMonomial_of_pow_eq_unit_mul_monomial [CharZero k] (hH : IsHenselizationAtOrigin C.κ C.R C.vars) (hA : C.MonomialCondition) {z : E} (hz : z ∈ C.R)
    {D' : ℕ} (hD : 0 < D') {w : C.R} (hw : IsUnit w) (c : Fin C.r → ℤ) (h : z ^ D' = (w : E) * C.laurentMonomial c) :
    ∃ b : Fin C.r → ℕ, (∀ i, (D' : ℤ) * b i = c i) ∧ ∃ w' : C.R, IsUnit w' ∧ z = (w' : E) * C.monomial b := by
  haveI := uniqueFactorizationMonoid_R hH
  let cp : Fin C.r → ℕ := fun i => (c i).toNat
  let cm : Fin C.r → ℕ := fun i => (-c i).toNat
  have hcz : ∀ i, c i = (cp i : ℤ) - (cm i : ℤ) := fun i => by simp only [cp, cm]; omega
  have hx0 := xPrimeE_ne_zero hA
  have hxmon : C.laurentMonomial c * C.monomial cm = C.monomial cp := by
    simp only [RationalChart.laurentMonomial, RationalChart.monomial, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have key : ∀ (x : E), x ≠ 0 → ∀ (a b : ℕ), x ^ ((a : ℤ) - b) * x ^ b = x ^ a := fun x hx a b => by
      rw [← zpow_natCast x b, ← zpow_add₀ hx, ← zpow_natCast]; congr 1; ring
    rw [hcz i]; exact key _ (hx0 i) _ _
  have hR : (⟨z, hz⟩ : C.R) ^ D' * ∏ i, C.monomialParam i ^ cm i = w * ∏ i, C.monomialParam i ^ cp i := by
    apply Subtype.ext
    have e1 : ((⟨z, hz⟩ : C.R) ^ D' * ∏ i, C.monomialParam i ^ cm i : C.R) = z ^ D' * C.monomial cm := by
      simp [RationalChart.monomial]
    have e2 : ((w * ∏ i, C.monomialParam i ^ cp i : C.R) : E) = (w : E) * C.monomial cp := by
      simp [RationalChart.monomial]
    rw [e1, e2, h, mul_assoc, hxmon]
  haveI := isLocalRing_R hH
  obtain ⟨b, hb, w', hw', hzb⟩ := exists_unit_mul_prod_pow_of_pow_mul_prod_pow C.monomialParam (monomialParam_prime hH) (monomialParam_eq_of_associated hH) hw hD cm cp hR
  refine ⟨b, fun i => ?_, w', hw', ?_⟩
  · have := hb i; rw [hcz i]; omega
  · have := congrArg Subtype.val hzb
    simpa [RationalChart.monomial] using this

end Chart

end Foliation.AllRanks.Local.TowerCharts
