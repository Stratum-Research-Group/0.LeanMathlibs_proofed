import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RestrictedModIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace GaussNormMultiplicativity

variable (V : PerfectCompleteValuation p O) {n : ℕ}

lemma coeff_zero_teichmuller (a : O) :
    (WittVector.constantCoeff : WittVector p O →+* O) (WittVector.teichmuller p a) = a := by
  simp [WittVector.constantCoeff_apply]

lemma coeff_zero_p : (WittVector.constantCoeff : WittVector p O →+* O) (p : WittVector p O) = 0 := by
  rw [map_natCast]; exact CharP.cast_eq_zero O p

lemma teichmuller_ne_zero {e : O} (he : e ≠ 0) : WittVector.teichmuller p e ≠ 0 := by
  intro h
  apply he
  have := congrArg (WittVector.constantCoeff : WittVector p O →+* O) h
  rwa [coeff_zero_teichmuller, map_zero] at this

lemma exists_eq_p_mul_of_coeff_zero_eq_zero {x : WittVector p O}
    (h : (WittVector.constantCoeff : WittVector p O →+* O) x = 0) :
    ∃ y, x = (p : WittVector p O) * y :=
  Ideal.mem_span_singleton.1 ((WittVector.mem_span_p_iff_coeff_zero_eq_zero x).2
    (by simpa [WittVector.constantCoeff_apply] using h))

lemma dvd_coeff_zero_of_mem_idealPPowTeichmuller {ϖ : O} {m : ℕ} {x : WittVector p O} (hx : x ∈ idealPPowTeichmuller ϖ (m + 1)) :
    ϖ ∣ (WittVector.constantCoeff : WittVector p O →+* O) x := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hx
  have := congrArg (WittVector.constantCoeff : WittVector p O →+* O) hab
  simp only [map_add, map_mul, map_pow, coeff_zero_p, coeff_zero_teichmuller] at this
  rw [← this, zero_pow (Nat.succ_ne_zero m)]
  exact ⟨(WittVector.constantCoeff : WittVector p O →+* O) b, by ring⟩

lemma teichmuller_mul_mem_idealPPowTeichmuller (ϖ : O) (m : ℕ) (x : WittVector p O) :
    WittVector.teichmuller p ϖ * x ∈ idealPPowTeichmuller ϖ m :=
  Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

include V in
lemma exists_eq_teichmuller_mul_of_p_pow_mul_eq {e : O} (he : e ≠ 0) (m : ℕ) :
    ∀ {a t : WittVector p O}, (p : WittVector p O) ^ m * a = WittVector.teichmuller p e * t →
      ∃ s, a = WittVector.teichmuller p e * s := by
  induction m with
  | zero => intro a t h; exact ⟨t, by simpa using h⟩
  | succ m ih =>
    intro a t h
    obtain ⟨s, hs⟩ := ih (a := (p : WittVector p O) * a) (t := t) (by rw [← h]; ring)
    exact UntiltDomain.exists_eq_teichmuller_mul_of_p_mul_eq V he hs

include V in
lemma mem_idealPPowTeichmuller_of_teichmuller_mul_mem {e ϖ : O} {m : ℕ} {z : WittVector p O} (he : e ≠ 0)
    (hz : WittVector.teichmuller p e * z ∈ idealPPowTeichmuller (ϖ * e) m) :
    z ∈ idealPPowTeichmuller ϖ m := by
  have := UntiltDomain.isDomain V
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hz
  rw [map_mul] at hab
  obtain ⟨s, hs⟩ := exists_eq_teichmuller_mul_of_p_pow_mul_eq V he m (a := a) (t := z - b * WittVector.teichmuller p ϖ)
    (by linear_combination hab)
  have hz' : z = s * (p : WittVector p O) ^ m + b * WittVector.teichmuller p ϖ := by
    apply mul_left_cancel₀ (teichmuller_ne_zero he)
    linear_combination -hab + (p : WittVector p O) ^ m * hs
  rw [hz', idealPPowTeichmuller]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

include V in
lemma mem_idealPPowTeichmuller_of_p_mul_mem_succ {ϖ : O} {m : ℕ} {y : WittVector p O} (hϖ : ϖ ≠ 0)
    (hy : (p : WittVector p O) * y ∈ idealPPowTeichmuller ϖ (m + 1)) :
    y ∈ idealPPowTeichmuller ϖ m := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hy
  obtain ⟨t, ht⟩ := UntiltDomain.exists_eq_teichmuller_mul_of_p_mul_eq V hϖ (z := y - a * (p : WittVector p O) ^ m) (m := b)
    (by linear_combination -hab)
  have hy' : y = a * (p : WittVector p O) ^ m + t * WittVector.teichmuller p ϖ := by
    linear_combination ht
  rw [hy', idealPPowTeichmuller]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

lemma coeff_mk (f : (Fin n →₀ ℕ) → WittVector p O) (I : Fin n →₀ ℕ) :
    MvPowerSeries.coeff I (f : MvPowerSeries (Fin n) (WittVector p O)) = f I := rfl

lemma algebraMap_eq_C (x : WittVector p O) :
    algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x =
      MvPowerSeries.C x := by
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

lemma coeff_algebraMap_mul (x : WittVector p O) (f : MvPowerSeries (Fin n) (WittVector p O))
    (I : Fin n →₀ ℕ) :
    MvPowerSeries.coeff I
        (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x * f) =
      x * MvPowerSeries.coeff I f := by
  rw [algebraMap_eq_C, MvPowerSeries.coeff_C_mul]

end GaussNormMultiplicativity

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
