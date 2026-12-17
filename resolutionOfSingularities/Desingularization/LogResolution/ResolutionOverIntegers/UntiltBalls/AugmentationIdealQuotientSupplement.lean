import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AugmentationIdealQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctorialitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.QuotientLiftAndChartBall
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AugmentationIdealQuotientSupplement
section

open MvPowerSeries

variable {σ : Type*} {R : Type*} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.coeff_eq_zero_of_coeff_mul_eq_zero (Φ y : MvPowerSeries σ R)
    (hΦ : ∀ a : R, constantCoeff Φ * a = 0 → a = 0) (m : ℕ)
    (hy : ∀ d : σ →₀ ℕ, d.degree < m → coeff d (Φ * y) = 0) :
    ∀ d : σ →₀ ℕ, d.degree < m → coeff d y = 0 := by
  classical
  suffices H : ∀ k, ∀ d : σ →₀ ℕ, d.degree = k → k < m → coeff d y = 0 from
    fun d hd => H _ d rfl hd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d hdk hkm
    have h := hy d (hdk ▸ hkm)
    rw [coeff_mul, Finset.sum_eq_single ((0 : σ →₀ ℕ), d)] at h
    · rw [coeff_zero_eq_constantCoeff_apply] at h
      exact hΦ _ h
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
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
      rw [ih _ h2 x.2 rfl (lt_trans h2 hkm), mul_zero]
    · intro h0
      exact absurd (by simp : ((0 : σ →₀ ℕ), d) ∈ Finset.antidiagonal d) h0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.coeff_mul_eq_of_coeff_eq_of_degree_le (Φ g g' : MvPowerSeries σ R) (d : σ →₀ ℕ)
    (h : ∀ e : σ →₀ ℕ, e.degree ≤ d.degree → coeff e g = coeff e g') :
    coeff d (Φ * g) = coeff d (Φ * g') := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  have : x.2.degree ≤ d.degree := by
    have := congrArg Finsupp.degree hx
    rw [map_add] at this
    omega
  rw [h x.2 this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.mem_span_singleton_of_approx (Φ f : MvPowerSeries σ R)
    (hΦ : ∀ a : R, constantCoeff Φ * a = 0 → a = 0)
    (hf : ∀ m : ℕ, ∃ g : MvPowerSeries σ R, ∀ d : σ →₀ ℕ, d.degree < m → coeff d (f - Φ * g) = 0) :
    f ∈ Ideal.span {Φ} := by
  choose g hg using hf
  have hstab : ∀ m m' : ℕ, m ≤ m' → ∀ e : σ →₀ ℕ, e.degree < m → coeff e (g m) = coeff e (g m') := by
    intro m m' hm e he
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.coeff_eq_zero_of_coeff_mul_eq_zero Φ (g m - g m') hΦ m (fun d hd => by
      have h1 := hg m d hd
      have h2 := hg m' d (lt_of_lt_of_le hd hm)
      rw [map_sub] at h1 h2
      rw [mul_sub, map_sub]
      linear_combination h2 - h1) e he
    rw [map_sub] at this
    exact sub_eq_zero.1 this
  let G : MvPowerSeries σ R := fun e => coeff e (g (e.degree + 1))
  have hG : ∀ e, coeff e G = coeff e (g (e.degree + 1)) := fun _ => rfl
  refine Ideal.mem_span_singleton.2 ⟨G, ?_⟩
  ext d
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.coeff_mul_eq_of_coeff_eq_of_degree_le Φ G (g (d.degree + 1)) d (fun e he => by
    rw [hG]; exact hstab _ _ (by omega) e (by omega))]
  have := hg (d.degree + 1) d (by omega)
  rw [map_sub] at this
  exact sub_eq_zero.1 this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.iInf_pow_augmentationIdealQuotient_eq_bot (Φ : MvPowerSeries σ R) (hΦ : ∀ a : R, constantCoeff Φ * a = 0 → a = 0) :
    ⨅ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.augmentationIdealQuotient Φ ^ i = ⊥ := by
  ext x
  simp only [Ideal.mem_iInf, Ideal.mem_bot]
  refine ⟨fun hx => ?_, fun hx i => by simp [hx]⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.mem_span_singleton_of_approx Φ f hΦ fun m => ?_
  have hm := hx m
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.augmentationIdealQuotient, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hm
  obtain ⟨r, hr, hrf⟩ := hm
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hrf
  obtain ⟨g, hg⟩ := hrf
  refine ⟨-g, fun d hd => ?_⟩
  have hfr : f - Φ * -g = r := by linear_combination -hg
  rw [hfr]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.coeff_eq_zero_of_mem_augmentationIdeal_pow hr d hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.ringHom_ext_of_formallyEtale_of_sub_mem {P S Q : Type*} [CommRing P] [CommRing S] [CommRing Q]
    (τ : P →+* S) (hτ : τ.FormallyEtale) (I : Ideal Q) (hI : ⨅ i, I ^ i = ⊥) (f g : S →+* Q)
    (h1 : f.comp τ = g.comp τ) (h0 : ∀ s, f s - g s ∈ I) : f = g := by
  let _ : Algebra P S := τ.toAlgebra
  let _ : Algebra P Q := (f.comp τ).toAlgebra
  have : Algebra.FormallyEtale P S := hτ
  let f' : S →ₐ[P] Q := { f with commutes' := fun _ => rfl }
  let g' : S →ₐ[P] Q := { g with commutes' := fun r => (RingHom.congr_fun h1 r).symm }
  have key : f' = g' := by
    refine Algebra.FormallyUnramified.ext_of_iInf (I := I) hI ?_
    intro x
    rw [Ideal.Quotient.eq]
    exact h0 x
  ext s : 1
  exact AlgHom.congr_fun key s

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AugmentationIdealQuotientSupplement
