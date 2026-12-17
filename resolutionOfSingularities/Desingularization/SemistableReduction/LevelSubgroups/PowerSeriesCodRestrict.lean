import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelSubgroups.FlowInvariants
import Desingularization.CompleteValuedFields.SupNormEvalTsum
namespace Desingularization.SemistableReduction.AnalyticFrames.HasseTaylorFlow
open PowerSeries

section
variable {A S T : Type*} [CommRing A] [CommRing S] [CommRing T]

lemma eq_of_map_eq_of_injective (ι : S →+* T) (hι : Function.Injective ι) {f g : PowerSeries S}
    (h : PowerSeries.map ι f = PowerSeries.map ι g) : f = g := by
  ext n
  apply hι
  have := congrArg (PowerSeries.coeff n) h
  simpa using this

lemma map_mk_eq_of_coeff (ι : S →+* T) (φ : A →+* PowerSeries T)
    (g : A → ℕ → S) (hg : ∀ a n, ι (g a n) = coeff n (φ a)) (a : A) :
    PowerSeries.map ι (PowerSeries.mk (g a)) = φ a := by
  ext n
  simp [hg]

noncomputable def powerSeriesCodRestrict (ι : S →+* T) (hι : Function.Injective ι) (φ : A →+* PowerSeries T)
    (g : A → ℕ → S) (hg : ∀ a n, ι (g a n) = coeff n (φ a)) : A →+* PowerSeries S where
  toFun a := PowerSeries.mk (g a)
  map_one' := eq_of_map_eq_of_injective ι hι (by rw [map_mk_eq_of_coeff ι φ g hg, map_one, map_one])
  map_mul' a b := eq_of_map_eq_of_injective ι hι (by rw [map_mul, map_mk_eq_of_coeff ι φ g hg, map_mk_eq_of_coeff ι φ g hg,
    map_mk_eq_of_coeff ι φ g hg, map_mul])
  map_zero' := eq_of_map_eq_of_injective ι hι (by rw [map_mk_eq_of_coeff ι φ g hg, map_zero, map_zero])
  map_add' a b := eq_of_map_eq_of_injective ι hι (by rw [map_add, map_mk_eq_of_coeff ι φ g hg, map_mk_eq_of_coeff ι φ g hg,
    map_mk_eq_of_coeff ι φ g hg, map_add])

lemma map_powerSeriesCodRestrict (ι : S →+* T) (hι : Function.Injective ι) (φ : A →+* PowerSeries T)
    (g : A → ℕ → S) (hg : ∀ a n, ι (g a n) = coeff n (φ a)) (a : A) :
    PowerSeries.map ι (powerSeriesCodRestrict ι hι φ g hg a) = φ a := map_mk_eq_of_coeff ι φ g hg a

end

section
variable {K R : Type*} [CommRing K] [CommRing R] (p : ℕ) [hp : Fact p.Prime]

lemma X_pow_prime_pow_dvd_sub_of_constantCoeff_eq [CharP (PowerSeries R) p] (φ₁ φ₂ : K →+* PowerSeries R)
    (h0 : ∀ y, constantCoeff (φ₁ y) = constantCoeff (φ₂ y)) (N : ℕ) (μ : K) :
    (X : PowerSeries R) ^ (p ^ N) ∣ φ₁ (μ ^ p ^ N) - φ₂ (μ ^ p ^ N) := by
  rw [map_pow, map_pow, ← sub_pow_char_pow]
  exact pow_dvd_pow_of_dvd (X_dvd_iff.2 (by rw [map_sub, h0, sub_self])) _

lemma eq_zero_of_forall_X_pow_prime_pow_dvd {f : PowerSeries R} (h : ∀ N, (X : PowerSeries R) ^ (p ^ N) ∣ f) : f = 0 := by
  ext n
  have := X_pow_dvd_iff.1 (h n) n (Nat.lt_pow_self hp.out.one_lt)
  simpa using this

lemma apply_eq_of_constantCoeff_eq_of_forall_exists_pow_eq [CharP (PowerSeries R) p] (φ₁ φ₂ : K →+* PowerSeries R)
    (h0 : ∀ y, constantCoeff (φ₁ y) = constantCoeff (φ₂ y)) (z : K)
    (hz : ∀ N, ∃ μ, μ ^ p ^ N = z) : φ₁ z = φ₂ z := by
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_X_pow_prime_pow_dvd p
  intro N
  obtain ⟨μ, rfl⟩ := hz N
  exact X_pow_prime_pow_dvd_sub_of_constantCoeff_eq p φ₁ φ₂ h0 N μ

theorem ringHom_ext_of_constantCoeff_eq_of_pBasis [CharP (PowerSeries R) p] {j : ℕ} (b : Fin j → K)
    (hb : ∀ y : K, ∃ c : (Fin j → Fin p) → K, y = ∑ I, (∏ i, b i ^ (I i : ℕ)) * c I ^ p)
    (φ₁ φ₂ : K →+* PowerSeries R) (h0 : ∀ y, constantCoeff (φ₁ y) = constantCoeff (φ₂ y))
    (hb' : ∀ i, φ₁ (b i) = φ₂ (b i)) : φ₁ = φ₂ := by
  have key : ∀ N y, (X : PowerSeries R) ^ (p ^ N) ∣ φ₁ y - φ₂ y := by
    intro N
    induction N with
    | zero => intro y; simpa [X_dvd_iff, sub_eq_zero] using h0 y
    | succ N ih =>
      intro y
      obtain ⟨c, rfl⟩ := hb y
      have : φ₁ (∑ I, (∏ i, b i ^ (I i : ℕ)) * c I ^ p) - φ₂ (∑ I, (∏ i, b i ^ (I i : ℕ)) * c I ^ p)
          = ∑ I, (∏ i, φ₂ (b i) ^ (I i : ℕ)) * (φ₁ (c I) - φ₂ (c I)) ^ p := by
        simp only [map_sum, map_mul, map_prod, map_pow, hb', ← Finset.sum_sub_distrib, sub_pow_char,
          mul_sub]
      rw [this]
      apply Finset.dvd_sum
      intro I _
      apply Dvd.dvd.mul_left
      rw [pow_succ, pow_mul]
      exact pow_dvd_pow_of_dvd (ih _) p
  ext y : 1
  rw [← sub_eq_zero]
  exact eq_zero_of_forall_X_pow_prime_pow_dvd p (fun N => key N y)

end

section
variable (p : ℕ) [hp : Fact p.Prime]

lemma zmod_choose_add_eq_zero_of_le_add {N l n : ℕ} (hl : l < p ^ N) (hn : n < p ^ N) (hq : p ^ N ≤ l + n) :
    ((l + n).choose l : ZMod p) = 0 := by
  have h1 : ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ (l + n)) =
      (Polynomial.X + 1) ^ (l + n - p ^ N) * (Polynomial.X ^ p ^ N + 1) := by
    have e : (Polynomial.X ^ p ^ N + 1 : Polynomial (ZMod p)) = (Polynomial.X + 1) ^ p ^ N := by
      rw [add_pow_char_pow, one_pow]
    rw [e, ← pow_add]
    congr 1
    omega
  have h2 := congrArg (fun f => Polynomial.coeff f l) h1
  simp only [Polynomial.coeff_X_add_one_pow, mul_add, mul_one, Polynomial.coeff_add,
    Polynomial.coeff_mul_X_pow'] at h2
  rw [h2, if_neg (by omega), zero_add, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

lemma natCast_choose_add_eq_zero_of_le_add {R : Type*} [CommRing R] [CharP R p] {N l n : ℕ} (hl : l < p ^ N)
    (hn : n < p ^ N) (hq : p ^ N ≤ l + n) : ((l + n).choose l : R) = 0 := by
  have := zmod_choose_add_eq_zero_of_le_add p hl hn hq
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at this
  exact (CharP.cast_eq_zero_iff R p _).2 this

end

end Desingularization.SemistableReduction.AnalyticFrames.HasseTaylorFlow
