import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.InitialForms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.OrderInequalities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.QuotientDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.ApproximateQuotients
section

open MvPowerSeries

variable {A : Type*} [CommRing A] {n : ℕ} {F : MvPowerSeries (Fin n) A}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.mk_ne_zero_of_initialFormModulo_ne_zero [IsDomain A] {ξ : A} (hF : constantCoeff F = ξ) (hξ : ξ ≠ 0) {e : ℕ} {f : MvPowerSeries (Fin n) A}
    (hfo : (e : ℕ∞) ≤ f.order) (hfi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ e f ≠ 0) : Ideal.Quotient.mk (Ideal.span {F}) f ≠ 0 := by
  intro h
  apply hfi
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_succ_iff hF hξ hfo, h]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_of_eq_zero _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_approximate_quotient_step [IsDomain A] {ξ : A} (hF : constantCoeff F = ξ) (hξ : ξ ≠ 0) [IsDomain (A ⧸ Ideal.span {ξ})]
    (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HomogeneousCompletelyIntegrallyClosed (A ⧸ Ideal.span {ξ}) n) {a s c : MvPowerSeries (Fin n) A ⧸ Ideal.span {F}} (hs : s ≠ 0) (hc : c ≠ 0)
    (hai : ∀ k : ℕ, ∃ r, c * a ^ k = r * s ^ k) {e : ℕ} {f : MvPowerSeries (Fin n) A}
    (hfa : Ideal.Quotient.mk _ f = a) (hfo : (e : ℕ∞) ≤ f.order) (hfi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ e f ≠ 0) :
    ∃ t, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F (e + 1) (a - s * t) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.isDomain_quotient_span hF hξ
  obtain ⟨d, S, hS, hSo, hSi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_exact_representative hF hξ hs
  obtain ⟨γ, Cr, hC, hCo, hCi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_exact_representative hF hξ hc
  have ha0 : a ≠ 0 := hfa ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.mk_ne_zero_of_initialFormModulo_ne_zero hF hξ hfo hfi
  have hdiv : ∀ k : ℕ, ∃ (W : MvPowerSeries (Fin n) (A ⧸ Ideal.span {ξ})) (ρ : ℕ), W.IsHomogeneous ρ ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ γ Cr * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ e f ^ k = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ d S ^ k * W := by
    intro k
    obtain ⟨r, hr⟩ := hai k
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hr
      exact mul_ne_zero hc (pow_ne_zero k ha0) hr
    obtain ⟨ρ, R, hR, hRo, hRi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_exact_representative hF hξ hr0
    have e1 : Ideal.Quotient.mk (Ideal.span {F}) (Cr * f ^ k) = Ideal.Quotient.mk _ (R * S ^ k) := by
      rw [map_mul, map_mul, map_pow, map_pow, hC, hfa, hR, hS, hr]
    have o1 : ((γ + k * e : ℕ) : ℕ∞) ≤ (Cr * f ^ k).order :=
      le_trans (by rw [Nat.cast_add]; exact add_le_add hCo (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_pow_of_le_order hfo k)) le_order_mul
    have o2 : ((ρ + k * d : ℕ) : ℕ∞) ≤ (R * S ^ k).order :=
      le_trans (by rw [Nat.cast_add]; exact add_le_add hRo (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_pow_of_le_order hSo k)) le_order_mul
    have i1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ (γ + k * e) (Cr * f ^ k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ γ Cr * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ e f ^ k := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_mul ξ hCo (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_pow_of_le_order hfo k), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_pow ξ hfo]
    have i2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ (ρ + k * d) (R * S ^ k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ ρ R * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ d S ^ k := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_mul ξ hRo (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_pow_of_le_order hSo k), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_pow ξ hSo]
    have n1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ (γ + k * e) (Cr * f ^ k) ≠ 0 := by rw [i1]; exact mul_ne_zero hCi (pow_ne_zero _ hfi)
    have n2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ (ρ + k * d) (R * S ^ k) ≠ 0 := by rw [i2]; exact mul_ne_zero hRi (pow_ne_zero _ hSi)
    have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exact_representative_unique hF hξ e1 o1 n1 o2 n2).2
    rw [i1, i2] at this
    exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ ρ R, ρ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_isHomogeneous ξ ρ R, by rw [this, mul_comm]⟩
  obtain ⟨T, hT⟩ := hK _ _ _ e d γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_isHomogeneous ξ e f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_isHomogeneous ξ d S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_isHomogeneous ξ γ Cr)
    hfi hSi hCi hdiv
  have hT0 : T ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hT
    exact hfi hT
  obtain ⟨t, ht⟩ : ∃ t : ℕ, T.order = t := ⟨T.order.toNat, ((ne_zero_iff_order_finite).1 hT0).symm⟩
  have het : e = d + t := by
    have := congrArg MvPowerSeries.order hT
    rw [order_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.order_eq_of_isHomogeneous (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_isHomogeneous ξ e f) hfi,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.order_eq_of_isHomogeneous (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_isHomogeneous ξ d S) hSi, ht] at this
    exact_mod_cast this
  subst het
  have hT' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ (d + t) f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ d S * homogeneousComponent t T := by
    have h1 := isHomogeneous_iff_eq_homogeneousComponent.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_isHomogeneous ξ (d + t) f)
    rw [h1, hT, homogeneousComponent_mul_of_le_order (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_of_isHomogeneous (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_isHomogeneous ξ d S))
      (le_of_eq ht.symm)]
    congr 1
    exact (isHomogeneous_iff_eq_homogeneousComponent.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_isHomogeneous ξ d S)).symm
  classical
  let Tl : MvPowerSeries (Fin n) A := fun α =>
    if Finsupp.degree α = t then Classical.choose (Ideal.Quotient.mk_surjective (coeff α T)) else 0
  have hTl : ∀ α, coeff α Tl =
      if Finsupp.degree α = t then Classical.choose (Ideal.Quotient.mk_surjective (coeff α T)) else 0 := fun α => rfl
  have hTlo : (t : ℕ∞) ≤ Tl.order := nat_le_order fun α hα => by rw [hTl, if_neg (Nat.ne_of_lt hα)]
  have hTli : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ t Tl = homogeneousComponent t T := by
    ext α
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.coeff_initialFormModulo, coeff_homogeneousComponent]
    split_ifs with h
    · rw [hTl, if_pos h]
      exact Classical.choose_spec (Ideal.Quotient.mk_surjective (coeff α T))
    · rfl
  refine ⟨Ideal.Quotient.mk _ Tl, ?_⟩
  rw [← hfa, ← hS, ← map_mul, ← map_sub]
  have ho : ((d + t : ℕ) : ℕ∞) ≤ (S * Tl).order :=
    le_trans (by rw [Nat.cast_add]; exact add_le_add hSo hTlo) le_order_mul
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_succ_iff hF hξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_sub_of_le_order hfo ho)).2 ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_mul ξ hSo hTlo, hTli, hT', sub_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.almostIntegral_sub_mul {R : Type*} [CommRing R] {a s c : R} (hai : ∀ k : ℕ, ∃ r, c * a ^ k = r * s ^ k) (t : R) :
    ∀ k : ℕ, ∃ r, c * (a - s * t) ^ k = r * s ^ k := by
  choose r hr using hai
  intro k
  refine ⟨∑ m ∈ Finset.range (k + 1), r m * (-t) ^ (k - m) * (k.choose m : R), ?_⟩
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have e1 : s ^ k = s ^ m * s ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hmk]
  have h := hr m
  calc c * (a ^ m * (-(s * t)) ^ (k - m) * (k.choose m : R))
      = (c * a ^ m) * (s ^ (k - m) * (-t) ^ (k - m)) * (k.choose m : R) := by
        rw [show -(s * t) = s * -t by ring, mul_pow]; ring
    _ = r m * (-t) ^ (k - m) * (k.choose m : R) * s ^ k := by rw [h, e1]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_approximate_quotient [IsDomain A] {ξ : A} (hF : constantCoeff F = ξ) (hξ : ξ ≠ 0) [IsDomain (A ⧸ Ideal.span {ξ})]
    (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HomogeneousCompletelyIntegrallyClosed (A ⧸ Ideal.span {ξ}) n) {a s c : MvPowerSeries (Fin n) A ⧸ Ideal.span {F}} (hs : s ≠ 0) (hc : c ≠ 0)
    (hai : ∀ k : ℕ, ∃ r, c * a ^ k = r * s ^ k) : ∀ N : ℕ, ∃ t, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F N (a - s * t) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.isDomain_quotient_span hF hξ
  intro N
  induction N with
  | zero => exact ⟨0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_order_zero _⟩
  | succ N ih =>
    obtain ⟨t, ht⟩ := ih
    by_cases h0 : a - s * t = 0
    · exact ⟨t, by rw [h0]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_of_eq_zero _⟩
    obtain ⟨e, f, hf, hfo, hfi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_exact_representative hF hξ h0
    have heN : N ≤ e := by
      by_contra hlt
      apply hfi
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_succ_iff hF hξ hfo, hf]
      exact ht.mono (by omega)
    obtain ⟨t', ht'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_approximate_quotient_step hF hξ hK hs hc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.almostIntegral_sub_mul hai t) hf hfo hfi
    refine ⟨t + t', ?_⟩
    have e : a - s * (t + t') = (a - s * t) - s * t' := by ring
    rw [e]
    exact ht'.mono (by omega)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.ApproximateQuotients
