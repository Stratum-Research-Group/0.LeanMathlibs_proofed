import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowerSeriesStrictLogChart

open PowerSeries IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime]

theorem C_dvd_iff_forall_dvd_coeff (a : ℤ_[p]) (f : PowerSeries ℤ_[p]) : C a ∣ f ↔ ∀ k, a ∣ coeff k f := by
  constructor
  · rintro ⟨g, rfl⟩ k
    rw [coeff_C_mul]; exact dvd_mul_right _ _
  · intro h
    choose q hq using h
    exact ⟨mk q, by ext k; rw [coeff_C_mul, coeff_mk, ← hq k]⟩

theorem natCast_eq_C (m : ℕ) : (m : PowerSeries ℤ_[p]) = C (m : ℤ_[p]) := (map_natCast C m).symm

theorem mem_span_p_pow_iff (n : ℕ) (f : PowerSeries ℤ_[p]) :
    f ∈ Ideal.span {(p : PowerSeries ℤ_[p])} ^ n ↔ ∀ k, (p : ℤ_[p]) ^ (n - 0) ∣ coeff k f := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, natCast_eq_C, ← map_pow, C_dvd_iff_forall_dvd_coeff]
  simp

theorem isPBasis_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {d : ℕ} (t : Fin d → A)
    (t' : Fin d → B) (ht : ∀ i, e (t i) = t' i) (h : NilpotentLifting.IsPBasis p t') : NilpotentLifting.IsPBasis p t := by
  have hm : ∀ α : Fin d → Fin p, e (NilpotentLifting.monomial t α) = NilpotentLifting.monomial t' α := by
    intro α; simp only [NilpotentLifting.monomial, map_prod, map_pow, ht]
  have hs : ∀ c : (Fin d → Fin p) → A, e (∑ α, c α ^ p * NilpotentLifting.monomial t α) = ∑ α, (e (c α)) ^ p * NilpotentLifting.monomial t' α := by
    intro c; simp only [map_sum, map_mul, map_pow, hm]
  intro a
  obtain ⟨c', hc', hu⟩ := h (e a)
  refine ⟨fun α => e.symm (c' α), ?_, ?_⟩
  · apply e.injective
    rw [hs, hc']
    simp
  · intro c hc
    have := hu (fun α => e (c α)) (by show e a = _; rw [← hs, ← hc])
    funext α
    rw [← this]
    simp

noncomputable abbrev reduceModP (p : ℕ) [Fact p.Prime] : PowerSeries ℤ_[p] →+* PowerSeries (ZMod p) :=
  PowerSeries.map PadicInt.toZMod

theorem ker_reduceModP : RingHom.ker (reduceModP p) = Ideal.span {(p : PowerSeries ℤ_[p])} := by
  ext f
  have h1 := mem_span_p_pow_iff (p := p) 1 f
  rw [pow_one] at h1
  rw [h1, RingHom.mem_ker]
  constructor
  · intro h k
    have hk : PadicInt.toZMod (coeff k f) = 0 := by
      rw [← coeff_map, h, map_zero]
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at hk
    simpa using hk
  · intro h
    ext k
    rw [coeff_map, map_zero, ← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
    simpa using h k

noncomputable def quotientSpanPEquivZMod (p : ℕ) [Fact p.Prime] :
    PowerSeries ℤ_[p] ⧸ Ideal.span {(p : PowerSeries ℤ_[p])} ≃+* PowerSeries (ZMod p) :=
  (Ideal.quotEquivOfEq ker_reduceModP.symm).trans
    (RingHom.quotientKerEquivOfSurjective (map_surjective _ (ZMod.ringHom_surjective _)))

theorem quotientSpanPEquivZMod_mk (f : PowerSeries ℤ_[p]) : quotientSpanPEquivZMod p (Ideal.Quotient.mk _ f) = reduceModP p f := rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowerSeriesStrictLogChart
