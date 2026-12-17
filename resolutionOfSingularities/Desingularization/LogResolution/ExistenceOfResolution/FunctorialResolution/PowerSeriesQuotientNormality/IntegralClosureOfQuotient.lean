import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.ApproximateQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.InitialForms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.OrderDivisibility
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.QuotientDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.IntegralClosureOfQuotient
section

open MvPowerSeries

variable {A : Type*} [CommRing A] {n : ℕ} {F : MvPowerSeries (Fin n) A}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.almostIntegral_of_isIntegral {G : Type*} [CommRing G] [IsDomain G] {a s : G} (hs : s ≠ 0)
    (hx : IsIntegral G (algebraMap G (FractionRing G) a / algebraMap G (FractionRing G) s)) :
    ∃ m : ℕ, ∀ k : ℕ, ∃ r, s ^ m * a ^ k = r * s ^ k := by
  set L := FractionRing G
  have hsL : algebraMap G L s ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hs)
  set x := algebraMap G L a / algebraMap G L s with hxdef
  have hxs : x * algebraMap G L s = algebraMap G L a := div_mul_cancel₀ _ hsL
  obtain ⟨p, hpm, hp⟩ := hx
  refine ⟨p.natDegree, fun k => ?_⟩
  set m := p.natDegree
  have hp1 : p ≠ 1 := by
    rintro rfl
    rw [Polynomial.eval₂_one] at hp
    exact one_ne_zero hp
  have hxk : x ^ k = (Polynomial.X ^ k %ₘ p).eval₂ (algebraMap G L) x := by
    have := congrArg (Polynomial.eval₂ (algebraMap G L) x)
      (Polynomial.modByMonic_add_div (Polynomial.X ^ k) p)
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hp, zero_mul, add_zero,
      Polynomial.eval₂_X_pow] at this
    exact this.symm
  have hlt := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) hpm hp1
  rw [Polynomial.eval₂_eq_sum_range' _ hlt] at hxk
  have hj : ∀ j, j ≤ m →
      algebraMap G L (s ^ m) * x ^ j = algebraMap G L (s ^ (m - j) * a ^ j) := by
    intro j hj
    have e : m = (m - j) + j := (Nat.sub_add_cancel hj).symm
    calc algebraMap G L (s ^ m) * x ^ j
        = (algebraMap G L s) ^ (m - j) * (x * algebraMap G L s) ^ j := by
          rw [map_pow]
          conv_lhs => rw [e]
          ring
      _ = _ := by rw [hxs, map_mul, map_pow, map_pow]
  set q := Polynomial.X ^ k %ₘ p
  refine ⟨∑ j ∈ Finset.range m, q.coeff j * (s ^ (m - j) * a ^ j),
    IsFractionRing.injective G L ?_⟩
  have h1 : algebraMap G L (s ^ m) * x ^ k =
      algebraMap G L (∑ j ∈ Finset.range m, q.coeff j * (s ^ (m - j) * a ^ j)) := by
    rw [hxk, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j hjm => ?_
    rw [map_mul, ← hj j (le_of_lt (Finset.mem_range.1 hjm))]
    ring
  calc algebraMap G L (s ^ m * a ^ k)
      = algebraMap G L (s ^ m) * x ^ k * (algebraMap G L s) ^ k := by
        rw [map_mul, mul_assoc, ← mul_pow, hxs, map_pow, map_pow]
    _ = _ := by rw [h1, map_mul, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.isIntegrallyClosed_quotient_span [IsDomain A] {ξ : A} (hF : constantCoeff F = ξ) (hξ : ξ ≠ 0)
    [IsDomain (A ⧸ Ideal.span {ξ})] (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HomogeneousCompletelyIntegrallyClosed (A ⧸ Ideal.span {ξ}) n) :
    IsIntegrallyClosed (MvPowerSeries (Fin n) A ⧸ Ideal.span {F}) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.isDomain_quotient_span hF hξ
  rw [isIntegrallyClosed_iff (FractionRing (MvPowerSeries (Fin n) A ⧸ Ideal.span {F}))]
  intro x hx
  obtain ⟨a, s, hs, rfl⟩ :=
    IsFractionRing.div_surjective (A := MvPowerSeries (Fin n) A ⧸ Ideal.span {F}) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨m, hai⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.almostIntegral_of_isIntegral hs0 hx
  obtain ⟨t, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_eq_mul_of_forall_hasOrderAtLeast hF hξ hs0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_approximate_quotient hF hξ hK hs0 (pow_ne_zero m hs0) hai)
  refine ⟨t, ?_⟩
  rw [ht, map_mul,
    mul_div_cancel_left₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs)]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.IntegralClosureOfQuotient
