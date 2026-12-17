import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.AllRanks.Local.GoodLocus.IzumiLinearBoundCounting
import Foliation.Algebra.WeakIzumi

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Module WithZero Algebra

universe u

lemma exists_maximalIdeal_gens_of_finrank_cotangent_le {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (t : ℕ)
    (hemb : finrank (ResidueField R) (CotangentSpace R) ≤ t + 1) :
    ∃ y : Fin (t + 1) → R, Ideal.span (Set.range y) = maximalIdeal R := by
  classical
  let bV := Module.finBasis (ResidueField R) (CotangentSpace R)
  let w : Fin (t + 1) → CotangentSpace R := fun i =>
    if h : (i : ℕ) < finrank (ResidueField R) (CotangentSpace R) then bV ⟨i, h⟩ else 0
  let y' : Fin (t + 1) → maximalIdeal R := fun i => ((maximalIdeal R).toCotangent_surjective (w i)).choose
  have hy' : ∀ i, (maximalIdeal R).toCotangent (y' i) = w i :=
    fun i => ((maximalIdeal R).toCotangent_surjective (w i)).choose_spec
  refine ⟨fun i => (y' i : R), ?_⟩
  have hspan : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' Set.range y') = ⊤ := by
    rw [← Set.range_comp, eq_top_iff, ← bV.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ⟨⟨j, by omega⟩, ?_⟩
    simp only [Function.comp, hy', w]
    rw [dif_pos j.2]
  rw [CotangentSpace.span_image_eq_top_iff] at hspan
  have := congrArg (Submodule.map (maximalIdeal R).subtype) hspan
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at this
  refine Eq.trans ?_ this
  show Submodule.span R _ = Submodule.span R _
  congr 1
  rw [← Set.range_comp]
  rfl

theorem izumiLinear_of_trdeg {R : Type u} [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    [Infinite (ResidueField R)]
    (v : Valuation (FractionRing R) (WithZero (Multiplicative ℤ)))
    (h1 : ∀ r : R, v (algebraMap R (FractionRing R) r) ≤ 1)
    (hm : ∀ r ∈ maximalIdeal R, v (algebraMap R (FractionRing R) r) < 1) (n : ℕ)
    (hdim : ringKrullDim R = n)
    (htr : letI := (residueFieldMapToValuation v h1 hm).toAlgebra
      Algebra.trdeg (ResidueField R) (ResidueField v.valuationSubring) = ((n - 1 : ℕ) : Cardinal)) :
    ∃ C : ℕ, ∀ (f : R) (d : ℕ), f ∉ maximalIdeal R ^ (d + 1) → ∀ q : ℕ,
      v (algebraMap R (FractionRing R) f) ≤ WithZero.exp (-(q : ℤ)) → q ≤ C * (d + 1) := by
  classical
  let _ := (residueFieldMapToValuation v h1 hm).toAlgebra
  have hnotm : ∀ (f : R) (q : ℕ), f ∉ maximalIdeal R →
      v (algebraMap R (FractionRing R) f) ≤ WithZero.exp (-(q : ℤ)) → q = 0 := by
    intro f q hf hq
    by_contra hq0
    exact hf (valuationLevelIdeal_one_le_maximalIdeal v h1
      (valuationLevelIdeal_antitone v h1 (show 1 ≤ q by omega) ((mem_valuationLevelIdeal v h1).2 hq)))
  by_cases hm0 : maximalIdeal R = ⊥
  · refine ⟨0, fun f d hf q hq => ?_⟩
    have hfm : f ∉ maximalIdeal R := by
      intro hfm
      rw [hm0, Submodule.mem_bot] at hfm
      exact hf (hfm ▸ Submodule.zero_mem _)
    rw [hnotm f q hfm hq]
    exact Nat.zero_le _
  obtain ⟨s, hsm, hs0⟩ : ∃ s ∈ maximalIdeal R, s ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot hm0
  set K := FractionRing R
  set t := n - 1 with ht
  have hemb : finrank (ResidueField R) (CotangentSpace R) ≤ t + 1 := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R).1 inferInstance
    rw [hdim] at h
    have h' : finrank (ResidueField R) (CotangentSpace R) = n := by exact_mod_cast h
    omega

  obtain ⟨u, hu⟩ : ∃ u : Fin t → ResidueField v.valuationSubring,
      AlgebraicIndependent (ResidueField R) u := by
    have hinj : Function.Injective
        (algebraMap (ResidueField R) (ResidueField v.valuationSubring)) := RingHom.injective _
    have : FaithfulSMul (ResidueField R) (ResidueField v.valuationSubring) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
    obtain ⟨S, hS⟩ := exists_isTranscendenceBasis (ResidueField R) (ResidueField v.valuationSubring)
    have hcard : Cardinal.mk S = t := by rw [hS.cardinalMk_eq_trdeg, htr]
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 hcard
    exact ⟨fun i => (e.symm i : ResidueField v.valuationSubring), hS.1.comp _ e.symm.injective⟩

  choose wV hwV using fun i => IsLocalRing.residue_surjective (R := v.valuationSubring) (u i)
  have hwunit : ∀ i, IsUnit (wV i) := fun i => by
    by_contra hnu
    have h0 : residue v.valuationSubring (wV i) = 0 := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hnu)
    exact hu.ne_zero i (by rw [← hwV i, h0])
  have hwv : ∀ i, v (wV i : K) = 1 := fun i => valuation_eq_one_of_isUnit_valuationSubring v (hwunit i)
  choose g h hh hgh using fun i => IsFractionRing.div_surjective (A := R) (wV i : K)
  have hhne : ∀ i, algebraMap R K (h i) ≠ 0 := fun i =>
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hh i)
  have hg : ∀ i, algebraMap R K (g i) = (wV i : K) * algebraMap R K (h i) := fun i => by
    rw [← hgh i, div_mul_cancel₀ _ (hhne i)]

  set H := s * ∏ i, h i with hH
  have hH0 : algebraMap R K H ≠ 0 := by
    rw [hH, map_mul, map_prod]
    exact mul_ne_zero (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hs0)) (Finset.prod_ne_zero_iff.2 fun i _ => hhne i)
  have hHle : v (algebraMap R K H) ≤ exp (-1) := by
    rw [hH, map_mul, map_mul]
    calc _ ≤ exp (-1) * 1 := mul_le_mul' (withZeroMulInt_le_exp_neg_one_of_lt_one (hm s hsm)) (h1 _)
      _ = _ := mul_one _
  obtain ⟨C, hC1, hCv⟩ : ∃ C : ℕ, 1 ≤ C ∧ v (algebraMap R K H) = exp (-(C : ℤ)) := by
    have hv0 : v (algebraMap R K H) ≠ 0 := (Valuation.ne_zero_iff v).2 hH0
    obtain ⟨c, hc⟩ : ∃ c, v (algebraMap R K H) = exp c := ⟨log _, (exp_log hv0).symm⟩
    rw [hc, exp_le_exp] at hHle
    refine ⟨(-c).toNat, by omega, ?_⟩
    rw [hc]; congr 1; omega

  let P : (n' : ℕ) → (Fin t → Fin (n' + 1)) → R := fun n' α =>
    s ^ n' * ∏ i, (g i ^ (α i : ℕ) * h i ^ (n' - α i))
  have hPK : ∀ n' α, algebraMap R K (P n' α) =
      algebraMap R K H ^ n' * ∏ i, (wV i : K) ^ (α i : ℕ) := by
    intro n' α
    simp only [P]
    rw [map_mul, map_pow, map_prod, hH, map_mul, map_prod, mul_pow, ← Finset.prod_pow, mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have ha : (α i : ℕ) ≤ n' := Nat.lt_succ_iff.1 (α i).2
    rw [map_mul, map_pow, map_pow, hg, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' ha,
      mul_comm]
  have hvP : ∀ n' α, v (algebraMap R K (P n' α)) = exp (-((n' * C : ℕ) : ℤ)) := by
    intro n' α
    rw [hPK, map_mul, map_pow, map_prod, hCv]
    simp only [map_pow, hwv, one_pow, Finset.prod_const_one, mul_one]
    rw [← exp_nsmul]
    congr 1
    push_cast
    ring
  have hP : ∀ n' α, P n' α ∈ valuationLevelIdeal v h1 (n' * C) := fun n' α =>
    (mem_valuationLevelIdeal v h1).2 (hvP n' α).le
  have hres : ∀ r : R, algebraMap (ResidueField R) (ResidueField v.valuationSubring) (residue R r) =
      residue v.valuationSubring (toValuationSubringOfLeOne v h1 r) := fun r => rfl
  have hind : ∀ n' (c : (Fin t → Fin (n' + 1)) → R),
      (∑ α, c α * P n' α) ∈ valuationLevelIdeal v h1 (n' * C + 1) → ∀ α, c α ∈ maximalIdeal R := by
    intro n' c hc α0
    set Z : v.valuationSubring :=
      ∑ α, toValuationSubringOfLeOne v h1 (c α) * ∏ i, wV i ^ (α i : ℕ) with hZ
    have hZK : (Z : K) = ∑ α, algebraMap R K (c α) * ∏ i, (wV i : K) ^ (α i : ℕ) := by
      rw [hZ]
      simp [toValuationSubringOfLeOne]
      rfl
    have hsumK : algebraMap R K (∑ α, c α * P n' α) = algebraMap R K H ^ n' * (Z : K) := by
      rw [hZK, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_mul, hPK]
      ring
    have hZv : v (Z : K) < 1 := by
      have h0 := (mem_valuationLevelIdeal v h1).1 hc
      rw [hsumK, map_mul, map_pow, hCv] at h0
      have e1 : exp (-(C : ℤ)) ^ n' = exp (-((n' * C : ℕ) : ℤ)) := by
        rw [← exp_nsmul]; congr 1; push_cast; ring
      have e2 : exp (-((n' * C + 1 : ℕ) : ℤ)) = exp (-((n' * C : ℕ) : ℤ)) * exp (-1) := by
        rw [← exp_add]; congr 1; push_cast; ring
      rw [e1, e2] at h0
      have h3 := mul_le_mul' (le_refl (exp (-((n' * C : ℕ) : ℤ)))⁻¹) h0
      rw [inv_mul_cancel_left₀ exp_ne_zero, inv_mul_cancel_left₀ exp_ne_zero] at h3
      exact h3.trans_lt (by rw [← exp_zero]; exact exp_lt_exp.2 (by norm_num))
    have hZres : residue v.valuationSubring Z = 0 := by
      rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
      intro hu'
      exact absurd (valuation_eq_one_of_isUnit_valuationSubring v hu') hZv.ne
    let ev : (Fin t → Fin (n' + 1)) → (Fin t →₀ ℕ) := fun α =>
      Finsupp.equivFunOnFinite.symm (fun i => (α i : ℕ))
    have hev : Function.Injective ev := by
      intro α β hαβ
      funext i
      apply Fin.ext
      have := congrArg (fun d : Fin t →₀ ℕ => d i) hαβ
      simpa [ev] using this
    let p : MvPolynomial (Fin t) (ResidueField R) :=
      ∑ α, MvPolynomial.monomial (ev α) (residue R (c α))
    have hp : MvPolynomial.aeval u p = 0 := by
      rw [← hZres, hZ]
      simp only [p, map_sum, MvPolynomial.aeval_monomial, map_mul, map_prod, map_pow, hwV]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), hres]
      simp [ev]
    have hp0 : p = 0 := hu.eq_zero_of_aeval_eq_zero p hp
    have hcoef : MvPolynomial.coeff (ev α0) p = residue R (c α0) := by
      simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single α0]
      · simp
      · intro β _ hβ
        rw [if_neg]
        exact fun h' => hβ (hev h')
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    rw [hp0, MvPolynomial.coeff_zero_apply] at hcoef
    exact (residue_eq_zero_iff _).1 hcoef.symm
  obtain ⟨y, hy⟩ := exists_maximalIdeal_gens_of_finrank_cotangent_le t hemb
  have hlin := izumiLinear_counting t y hy (valuationLevelIdeal v h1) (valuationLevelIdeal_antitone v h1) (valuationLevelIdeal_mul_le v h1)
    (maximalIdeal_le_valuationLevelIdeal_one v h1 hm) C hC1 P hP hind
  refine ⟨2 * C * ((2 * C) ^ t + 1), fun f d hf q hq => ?_⟩
  by_cases hfm : f ∈ maximalIdeal R
  swap
  · rw [hnotm f q hfm hq]; exact Nat.zero_le _
  have hex : ∃ j, f ∉ maximalIdeal R ^ (j + 1) := ⟨d, hf⟩
  have hfe' : f ∉ maximalIdeal R ^ (Nat.find hex + 1) := Nat.find_spec hex
  have hed : Nat.find hex ≤ d := Nat.find_min' hex hf
  have he1 : 1 ≤ Nat.find hex := by
    by_contra h0
    have h00 : Nat.find hex = 0 := by omega
    rw [h00, zero_add, pow_one] at hfe'
    exact hfe' hfm
  have hfe : f ∈ maximalIdeal R ^ Nat.find hex := by
    obtain ⟨e', he'⟩ : ∃ e', Nat.find hex = e' + 1 := ⟨Nat.find hex - 1, by omega⟩
    have h2 := Nat.find_min hex (show e' < Nat.find hex by omega)
    rw [not_not] at h2
    rw [he']; exact h2
  have h3 := hlin f (Nat.find hex) he1 hfe hfe' q ((mem_valuationLevelIdeal v h1).2 hq)
  calc q ≤ 2 * C * ((2 * C) ^ t + 1) * Nat.find hex := h3.le
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end Foliation.AllRanks.Local.GoodLocus
