import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.CodimOne.Local.DerivationExponentialFlowTaylor
import Foliation.CodimOne.Local.FlowRetractionNoetherian

universe u

open MvPowerSeries IsLocalRing

namespace Foliation.CodimOne.Local

section Hens

variable {κ : Type u} [Field κ] {R : Type u} [CommRing R] [Algebra κ R] {V : Type} [Fintype V] {y : V → R}

theorem sub_algebraMap_residue_mem_maximalIdeal [IsLocalRing R] (φ : R →ₐ[κ] κ) (z : R) : z - algebraMap κ R (φ z) ∈ maximalIdeal R := by
  have hker : RingHom.ker φ.toRingHom ≤ maximalIdeal R := by
    apply IsLocalRing.le_maximalIdeal
    intro h
    have : (1 : R) ∈ RingHom.ker φ.toRingHom := by rw [h]; trivial
    rw [RingHom.mem_ker] at this
    simp at this
  apply hker
  rw [RingHom.mem_ker]
  simp

theorem aeval_mem_maximalIdeal_pow_of_low_coeff_eq_zero [IsLocalRing R] (hy : ∀ v, y v ∈ maximalIdeal R) (n : ℕ) (q : MvPolynomial V κ)
    (hq : ∀ d : V →₀ ℕ, d.degree < n → q.coeff d = 0) : MvPolynomial.aeval y q ∈ maximalIdeal R ^ n := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Ideal.sum_mem _ fun d hd => Ideal.mul_mem_left _ _ ?_
  have h1 : ∏ i, y i ^ d i ∈ ∏ i, maximalIdeal R ^ d i :=
    Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hy i) _
  rw [Finset.prod_pow_eq_pow_sum] at h1
  refine Ideal.pow_le_pow_right ?_ h1
  rw [← Finsupp.degree_eq_sum]
  by_contra hlt
  exact (MvPolynomial.mem_support_iff.mp hd) (hq d (by omega))

theorem exists_polynomial_approximation_succ [IsLocalRing R] (φ : R →ₐ[κ] κ) (hy : ∀ v, y v ∈ maximalIdeal R)
    (hspan : Ideal.span (Set.range y) = maximalIdeal R) :
    ∀ (n : ℕ) (a : R), a ∈ maximalIdeal R ^ n → ∃ q : MvPolynomial V κ,
      (∀ d : V →₀ ℕ, d.degree < n → q.coeff d = 0) ∧ a - MvPolynomial.aeval y q ∈ maximalIdeal R ^ (n + 1) := by
  classical
  intro n
  induction n with
  | zero =>
    intro a _
    refine ⟨MvPolynomial.C (φ a), fun d hd => by omega, ?_⟩
    rw [MvPolynomial.aeval_C, zero_add, pow_one]
    exact sub_algebraMap_residue_mem_maximalIdeal φ a
  | succ n ih =>
    intro a ha
    rw [pow_succ'] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx b hb
      obtain ⟨qb, hqb, hb'⟩ := ih b hb
      rw [← hspan] at hx
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
      refine ⟨∑ v, MvPolynomial.C (φ (c v)) * (MvPolynomial.X v * qb), ?_, ?_⟩
      · intro d hd
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']
        split_ifs with hv
        · rw [hqb, MulZeroClass.mul_zero]
          have h1 : (d - Finsupp.single v 1) + Finsupp.single v 1 = d := by
            ext i
            by_cases hi : i = v
            · subst hi
              simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same]
              have : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
              omega
            · simp [Finsupp.single_eq_of_ne hi]
          have h2 := congrArg Finsupp.degree h1
          rw [map_add, Finsupp.degree_single] at h2
          omega
        · rw [MulZeroClass.mul_zero]
      · have key : (∑ v, c v • y v) * b -
            MvPolynomial.aeval y (∑ v, MvPolynomial.C (φ (c v)) * (MvPolynomial.X v * qb)) =
            ∑ v, ((c v - algebraMap κ R (φ (c v))) * y v * MvPolynomial.aeval y qb +
              c v * (y v * (b - MvPolynomial.aeval y qb))) := by
          simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, smul_eq_mul, Finset.sum_mul,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun v _ => by ring
        rw [key]
        refine Ideal.sum_mem _ fun v _ => add_mem ?_ ?_
        · have h3 := Ideal.mul_mem_mul (Ideal.mul_mem_mul (sub_algebraMap_residue_mem_maximalIdeal φ (c v)) (hy v))
            (aeval_mem_maximalIdeal_pow_of_low_coeff_eq_zero hy n qb hqb)
          have e : maximalIdeal R * maximalIdeal R * maximalIdeal R ^ n = maximalIdeal R ^ (n + 1 + 1) := by
            rw [pow_succ, pow_succ]; ring
          rwa [e] at h3
        · refine Ideal.mul_mem_left _ _ ?_
          have h3 := Ideal.mul_mem_mul (hy v) hb'
          rwa [← pow_succ'] at h3
    · rintro x y' ⟨q1, hq1, h1⟩ ⟨q2, hq2, h2⟩
      refine ⟨q1 + q2, fun d hd => by rw [MvPolynomial.coeff_add_apply, hq1 d hd, hq2 d hd, add_zero], ?_⟩
      rw [map_add]
      have := add_mem h1 h2
      convert this using 1; ring

theorem exists_polynomial_approximation_mod_maximalIdeal_pow [IsLocalRing R] (φ : R →ₐ[κ] κ) (hy : ∀ v, y v ∈ maximalIdeal R)
    (hspan : Ideal.span (Set.range y) = maximalIdeal R) :
    ∀ (n : ℕ) (z : R), ∃ q : MvPolynomial V κ, z - MvPolynomial.aeval y q ∈ maximalIdeal R ^ n := by
  intro n
  induction n with
  | zero => intro z; exact ⟨0, by simp⟩
  | succ n ih =>
    intro z
    obtain ⟨q, hq⟩ := ih z
    obtain ⟨q', -, hq'⟩ := exists_polynomial_approximation_succ φ hy hspan n _ hq
    refine ⟨q + q', ?_⟩
    rw [map_add]
    convert hq' using 1; ring

theorem completionMap_aeval (cmp : R →ₐ[κ] MvPowerSeries V κ) (hcmp : ∀ v, cmp (y v) = X v) (q : MvPolynomial V κ) :
    cmp (MvPolynomial.aeval y q) = (q : MvPowerSeries V κ) := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, AlgHom.commutes, MvPolynomial.coe_C, mvPowerSeries_algebraMap_eq_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, MvPolynomial.coe_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, hcmp, MvPolynomial.coe_mul, MvPolynomial.coe_X]

theorem maximalIdeal_pow_le_comap_completionMap [IsLocalRing R] (cmp : R →ₐ[κ] MvPowerSeries V κ) (hcmp : ∀ v, cmp (y v) = X v)
    (hspan : Ideal.span (Set.range y) = maximalIdeal R) (n : ℕ) :
    maximalIdeal R ^ n ≤ Ideal.comap cmp (varsIdeal V κ ^ n) := by
  have h1 : maximalIdeal R ≤ Ideal.comap cmp (varsIdeal V κ) := by
    rw [← hspan, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    show cmp (y v) ∈ varsIdeal V κ
    rw [hcmp]; exact X_mem_varsIdeal v
  exact le_trans (Ideal.pow_right_mono h1 n) (Ideal.le_comap_pow _ n)

theorem mem_sup_maximalIdeal_pow_of_completionMap_mem [IsLocalRing R] (φ : R →ₐ[κ] κ) (hy : ∀ v, y v ∈ maximalIdeal R)
    (hspan : Ideal.span (Set.range y) = maximalIdeal R) (cmp : R →ₐ[κ] MvPowerSeries V κ)
    (hcmp : ∀ v, cmp (y v) = X v) (w : V) (z : R) (hz : cmp z ∈ Ideal.span {(X w : MvPowerSeries V κ)}) (n : ℕ) :
    z ∈ Ideal.span {y w} ⊔ maximalIdeal R ^ n := by
  classical
  obtain ⟨q, hq⟩ := exists_polynomial_approximation_mod_maximalIdeal_pow φ hy hspan n z
  have hcw : cmp (z - MvPolynomial.aeval y q) ∈ varsIdeal V κ ^ n := maximalIdeal_pow_le_comap_completionMap cmp hcmp hspan n hq
  have hdvd : (X w : MvPowerSeries V κ) ∣ cmp z := Ideal.mem_span_singleton.mp hz
  have hcoef : ∀ d : V →₀ ℕ, d w = 0 → d.degree < n → q.coeff d = 0 := by
    intro d hdw hdn
    have h1 := (MvPowerSeries.X_dvd_iff.mp hdvd) d hdw
    have h2 := (mem_varsIdeal_pow_iff n _).mp hcw d hdn
    rw [map_sub, completionMap_aeval cmp hcmp, map_sub, h1, MvPolynomial.coeff_coe, zero_sub, neg_eq_zero] at h2
    exact h2
  have hqmem : MvPolynomial.aeval y q ∈ Ideal.span {y w} ⊔ maximalIdeal R ^ n := by
    have eq := MvPolynomial.as_sum q
    rw [eq, map_sum]
    refine Ideal.sum_mem _ fun d _ => ?_
    by_cases hdw : d w = 0
    · by_cases hdn : d.degree < n
      · rw [hcoef d hdw hdn, MvPolynomial.monomial_zero, map_zero]; exact zero_mem _
      · apply Ideal.mem_sup_right
        apply aeval_mem_maximalIdeal_pow_of_low_coeff_eq_zero hy n
        intro d' hd'
        rw [MvPolynomial.coeff_monomial]
        split_ifs with h
        · subst h; omega
        · rfl
    · apply Ideal.mem_sup_left
      have hd : d = (d - Finsupp.single w 1) + Finsupp.single w 1 := by
        ext i
        by_cases hi : i = w
        · subst hi
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne hi]
      rw [hd, MvPolynomial.monomial_add_single, pow_one, map_mul, MvPolynomial.aeval_X]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have : z = MvPolynomial.aeval y q + (z - MvPolynomial.aeval y q) := by ring
  rw [this]
  exact add_mem hqmem (Ideal.mem_sup_right hq)

theorem mem_of_forall_mem_sup_maximalIdeal_pow [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R) (hI : I ≤ maximalIdeal R) (z : R)
    (h : ∀ n : ℕ, z ∈ I ⊔ maximalIdeal R ^ n) : z ∈ I := by
  have hmax := (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hIt : I ≠ ⊤ := fun h' => hmax (top_le_iff.mp (h' ▸ hI))
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIt
  have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hmap : maximalIdeal R ≤ Ideal.comap (Ideal.Quotient.mk I) (maximalIdeal (R ⧸ I)) := by
    intro a ha
    show Ideal.Quotient.mk I a ∈ maximalIdeal (R ⧸ I)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hb
    have h2 : a * b' - 1 ∈ maximalIdeal R := hI hb
    have h1 : (1 : R) ∈ maximalIdeal R := by
      have := sub_mem (Ideal.mul_mem_right b' _ ha) h2
      simpa using this
    exact hmax ((Ideal.eq_top_iff_one _).mpr h1)
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (R ⧸ I))
    (IsLocalRing.maximalIdeal.isMaximal (R ⧸ I)).ne_top
  have hz : Ideal.Quotient.mk I z ∈ ⨅ n : ℕ, maximalIdeal (R ⧸ I) ^ n := by
    rw [Ideal.mem_iInf]; intro n
    obtain ⟨i, hi, w, hw, hiw⟩ := Submodule.mem_sup.mp (h n)
    rw [← hiw, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hi, zero_add]
    exact (le_trans (Ideal.pow_right_mono hmap n) (Ideal.le_comap_pow _ n)) hw
  rw [hK, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hz
  exact hz

end Hens

end Foliation.CodimOne.Local

namespace Foliation.CodimOne.Local

open PowerSeries Statement Local Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem flowRetraction_eq_expFlow {D : UniformizationData k Ω} {C : ChartData D} (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)) (v : ParamIndex C) :
    flowRetraction Vh v = expFlow Vh v := rfl

theorem chartCompletionMaximalIdeal_eq_varsIdeal {D : UniformizationData k Ω} (C : ChartData D) : chartCompletionMaximalIdeal C = varsIdeal (ParamIndex C) C.κ := rfl

theorem completedDerivation_firstParameter_eq_one {n : ℕ} {D : UniformizationData k Ω} {C : ChartData D} {hc : 0 < C.c} {V : logDerivations k C.R C.boundary}
    {cmp : C.R →ₐ[C.κ] ChartCompletion C} {Vh : Derivation k (ChartCompletion C) (ChartCompletion C)} (h : SlicingCompletionHypothesesWithoutForm n C hc V cmp Vh) :
    Vh (X (firstFreeParamIndex C hc)) = 1 := by
  obtain ⟨hS, hcmp, hext⟩ := h
  have hext' : ∀ a, Vh (cmp a) = cmp ((V : Derivation k C.R C.R) a) := hext
  rw [← hcmp (firstFreeParamIndex C hc), hext']
  have : C.params (firstFreeParamIndex C hc) = C.freeParam ⟨0, hc⟩ := rfl
  rw [this, hS.derivation_firstFreeParam_eq_one, map_one]

theorem flowRetraction_ringHom_properties : FlowRetractionOntoDerivationKernelNoetherian k Ω := by
  intro n D C hc V cmp Vh hN hL
  have hD := completedDerivation_firstParameter_eq_one hL
  obtain ⟨hS, hcmp, hext⟩ := hL
  dsimp only
  simp only [flowRetraction_eq_expFlow, chartCompletionMaximalIdeal_eq_varsIdeal]
  refine ⟨expFlow_add hD, expFlow_mul hD, expFlow_one hD, fun N f hf => expFlow_mem_varsIdeal_pow f N hf, derivation_expFlow_eq_zero hD,
    expFlow_sub_mem_span_X, fun f hf => expFlow_of_derivation_eq_zero hD hf, expFlow_eq_zero_iff hD, ?_, ?_⟩
  · intro z
    rw [expFlow_eq_zero_iff hD]
    constructor
    · intro hz
      obtain ⟨hH, hy, hspan, hUP⟩ := hS.isChart.isHenselizationAtOrigin
      obtain ⟨φ, -, -⟩ := hUP C.κ (fun _ => (0 : C.κ)) (fun _ => Ideal.zero_mem _)
      have hu : C.freeParam ⟨0, hc⟩ = C.params (firstFreeParamIndex C hc) := rfl
      apply mem_of_forall_mem_sup_maximalIdeal_pow _ _ z
      · intro m
        rw [hu]
        exact mem_sup_maximalIdeal_pow_of_completionMap_mem φ hy hspan cmp hcmp (firstFreeParamIndex C hc) z hz m
      · rw [Ideal.span_le, Set.singleton_subset_iff, hu]; exact hy _
    · intro hz
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      rw [map_mul]
      have : cmp (C.freeParam ⟨0, hc⟩) = X (firstFreeParamIndex C hc) := hcmp (firstFreeParamIndex C hc)
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · intro f hf N
    refine ⟨MvPolynomial.aeval C.params (truncTotal N f), ?_⟩
    rw [completionMap_aeval cmp hcmp]
    exact expFlow_truncTotal_dense hD f hf N

theorem flowRetraction_taylorExpansion_on_completion : TaylorExpansionAlongFlowWithoutForm k Ω := by
  intro n D C hc V cmp Vh hL
  have hD := completedDerivation_firstParameter_eq_one hL
  exact ⟨fun f N => sub_sum_taylorTerm_mem_span_X_pow hD N f, fun a ha hs j => taylorExpansion_unique hD j a ha hs, hD⟩

theorem flowRetraction_logCoordinate_unit : FlowRetractionBoundaryUnitMultipleWithoutForm k Ω := by
  intro n D C hc V cmp Vh hL v hv
  have hD := completedDerivation_firstParameter_eq_one hL
  obtain ⟨hS, hcmp, hext⟩ := hL
  have hext' : ∀ a, Vh (cmp a) = cmp ((V : Derivation k C.R C.R) a) := hext
  have hlog : ∃ b : ChartCompletion C, Vh (X v) = b * X v := by
    have hb : ∃ i, C.params v = C.boundary i := by
      rcases hv with hv | ⟨i, rfl⟩
      · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.mp hv
        exact ⟨.inl i, rfl⟩
      · exact ⟨.inr i, rfl⟩
    obtain ⟨i, hi⟩ := hb
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (V.2 i)
    refine ⟨cmp a, ?_⟩
    rw [← hcmp v, hext', hi, ← ha, map_mul, ← hi, hcmp v]
  obtain ⟨b, hb⟩ := hlog
  exact expFlow_logCoordinate hD v b hb

end Foliation.CodimOne.Local
