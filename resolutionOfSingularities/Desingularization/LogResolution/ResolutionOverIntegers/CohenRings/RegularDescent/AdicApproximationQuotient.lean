import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CoefficientDivisibility
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DistinguishedQuotientHausdorff

open MvPowerSeries

variable {R : Type*} [CommRing R] {σ : Type*}

theorem mem_span_pow_of_le {q : R} {a b : ℕ} {x : R} (h : x ∈ Ideal.span {q} ^ a) (hab : b ≤ a) :
    x ∈ Ideal.span {q} ^ b :=
  Ideal.pow_le_pow_right hab h

theorem coeff_mem_span_pow_of_coeff_mul_mem (q : R) (Φ y : MvPowerSeries σ R)
    (hξ : ∀ (x : R) (M : ℕ), constantCoeff Φ * x ∈ Ideal.span {q} ^ M → x ∈ Ideal.span {q} ^ (M - 1))
    (K : ℕ) (hy : ∀ d : σ →₀ ℕ, coeff d (Φ * y) ∈ Ideal.span {q} ^ (K - d.degree)) :
    ∀ d : σ →₀ ℕ, coeff d y ∈ Ideal.span {q} ^ (K - (2 * d.degree + 1)) := by
  classical
  suffices H : ∀ k, ∀ d : σ →₀ ℕ, d.degree = k → coeff d y ∈ Ideal.span {q} ^ (K - (2 * k + 1)) from
    fun d => H _ d rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d hdk
    have h := hy d
    rw [coeff_mul, ← Finset.add_sum_erase _ _ (by simp : ((0 : σ →₀ ℕ), d) ∈ Finset.HasAntidiagonal.antidiagonal d)] at h
    have hrest : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).erase ((0 : σ →₀ ℕ), d), coeff x.1 Φ * coeff x.2 y ∈
        Ideal.span {q} ^ (K - 2 * k) := by
      refine Ideal.sum_mem _ fun x hx => ?_
      obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h1 : x.1 ≠ 0 := by
        intro h0
        apply hne
        rw [h0, zero_add] at hx
        exact Prod.ext h0 hx
      have h1' : 1 ≤ x.1.degree := by
        rw [Nat.one_le_iff_ne_zero]
        intro h
        exact h1 ((Finsupp.degree_eq_zero_iff _).1 h)
      have h2 : x.2.degree < k := by
        have := congrArg Finsupp.degree hx
        rw [map_add] at this
        omega
      exact Ideal.mul_mem_left _ _ (mem_span_pow_of_le (ih _ h2 x.2 rfl) (by omega))
    have hConstCoeffMulMem : constantCoeff Φ * coeff d y ∈ Ideal.span {q} ^ (K - 2 * k) := by
      have e : constantCoeff Φ * coeff d y = (coeff (0 : σ →₀ ℕ) Φ * coeff d y +
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).erase ((0 : σ →₀ ℕ), d), coeff x.1 Φ * coeff x.2 y) -
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).erase ((0 : σ →₀ ℕ), d), coeff x.1 Φ * coeff x.2 y := by
        rw [coeff_zero_eq_constantCoeff_apply]; ring
      rw [e]
      exact Ideal.sub_mem _ (mem_span_pow_of_le h (by omega)) hrest
    have := hξ _ _ hConstCoeffMulMem
    rwa [show K - 2 * k - 1 = K - (2 * k + 1) by omega] at this

theorem mem_span_of_adic_approx (q : R) [IsAdicComplete (Ideal.span {q}) R] (Φ f : MvPowerSeries σ R)
    (hξ : ∀ (x : R) (M : ℕ), constantCoeff Φ * x ∈ Ideal.span {q} ^ M → x ∈ Ideal.span {q} ^ (M - 1))
    (hf : ∀ k : ℕ, ∃ g : MvPowerSeries σ R, ∀ d : σ →₀ ℕ,
      coeff d (f - Φ * g) ∈ Ideal.span {q} ^ (k - d.degree)) :
    f ∈ Ideal.span {Φ} := by
  classical
  choose g hg using hf
  have hdiff : ∀ k k' : ℕ, k ≤ k' → ∀ e : σ →₀ ℕ,
      coeff e (g k - g k') ∈ Ideal.span {q} ^ (k - (2 * e.degree + 1)) := by
    intro k k' hk
    refine coeff_mem_span_pow_of_coeff_mul_mem q Φ (g k - g k') hξ k fun d => ?_
    have e1 : Φ * (g k - g k') = (f - Φ * g k') - (f - Φ * g k) := by ring
    rw [e1, map_sub]
    exact Ideal.sub_mem _ (mem_span_pow_of_le (hg k' d) (by omega)) (hg k d)
  have hlim : ∀ e : σ →₀ ℕ, ∃ L : R, ∀ k : ℕ,
      coeff e (g k) - L ∈ Ideal.span {q} ^ (k - (2 * e.degree + 1)) := by
    intro e
    obtain ⟨L, hL⟩ := (IsAdicComplete.toIsPrecomplete (I := Ideal.span {q}) (M := R)).prec
      (f := fun m => coeff e (g (m + (2 * e.degree + 1)))) (fun {m m'} hmm => by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
        have := hdiff _ _ (by omega : m + (2 * e.degree + 1) ≤ m' + (2 * e.degree + 1)) e
        rwa [Nat.add_sub_cancel] at this)
    refine ⟨L, fun k => ?_⟩
    by_cases hk : 2 * e.degree + 1 ≤ k
    · have := hL (k - (2 * e.degree + 1))
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
      rwa [Nat.sub_add_cancel hk] at this
    · rw [show k - (2 * e.degree + 1) = 0 by omega, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  choose L hL using hlim
  let G : MvPowerSeries σ R := fun e => L e
  have hG : ∀ e, coeff e G = L e := fun _ => rfl
  refine Ideal.mem_span_singleton'.2 ⟨G, ?_⟩
  rw [mul_comm, ← sub_eq_zero, ← neg_sub, neg_eq_zero]
  ext d
  rw [map_zero]
  refine (IsAdicComplete.toIsHausdorff (I := Ideal.span {q}) (M := R)).haus _ fun m => ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  set k := m + (2 * d.degree + 1)
  have e2 : f - Φ * G = (f - Φ * g k) + Φ * (g k - G) := by ring
  rw [e2, map_add]
  refine Ideal.add_mem _ (mem_span_pow_of_le (hg k d) (by omega)) ?_
  rw [coeff_mul]
  refine Ideal.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have : x.2.degree ≤ d.degree := by
    have := congrArg Finsupp.degree hx
    rw [map_add] at this
    omega
  refine Ideal.mul_mem_left _ _ ?_
  rw [map_sub, hG]
  exact mem_span_pow_of_le (hL x.2 k) (by omega)

theorem isHausdorff_map_quotient_span (q : R) [IsAdicComplete (Ideal.span {q}) R] (Φ : MvPowerSeries σ R)
    (hξ : ∀ (x : R) (M : ℕ), constantCoeff Φ * x ∈ Ideal.span {q} ^ M → x ∈ Ideal.span {q} ^ (M - 1)) :
    IsHausdorff (Ideal.map (Ideal.Quotient.mk (Ideal.span {Φ}))
      (Ideal.span {C q} ⊔ RingHom.ker (constantCoeff (σ := σ) (R := R)))) (MvPowerSeries σ R ⧸ Ideal.span {Φ}) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine mem_span_of_adic_approx q Φ f hξ fun k => ?_
  have hk := hx k
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hk
  obtain ⟨r, hr, hrf⟩ := hk
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hrf
  obtain ⟨g, hg⟩ := hrf
  refine ⟨-g, fun d => ?_⟩
  have hfr : f - Φ * -g = r := by linear_combination -hg
  rw [hfr]
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.coeffMemSpanPowSubDegree_of_mem_pow q k r hr d

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DistinguishedQuotientHausdorff
