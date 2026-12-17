import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.InvarianceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.LocalGenerators
open Polynomial

universe u

section

section
variable {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.mem_span_of_isIntegralOverIdeal_of_ne_zero {f x : A} (hf : f ≠ 0) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (Ideal.span {f}) x) : x ∈ Ideal.span {f} := by
  obtain ⟨n, c, hc, heq⟩ := hx
  have hc' : ∀ i, ∃ d : A, d * f ^ i = c i := fun i => by
    have := hc i
    rw [Ideal.span_singleton_pow] at this
    exact Ideal.mem_span_singleton'.mp this
  choose d hd using hc'
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp at heq
  let K := FractionRing A
  have hfK : algebraMap A K f ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective A K)]
  set y : K := algebraMap A K x / algebraMap A K f with hy
  let q : A[X] := ∑ i ∈ Finset.range n, C (d (n - i)) * X ^ i
  have hq : q.degree < n := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_
    intro i hi
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)
  have hint : IsIntegral A y := by
    refine ⟨X ^ n + q, Polynomial.monic_X_pow_add hq, ?_⟩
    have hmul : algebraMap A K f ^ n * Polynomial.eval₂ (algebraMap A K) y (X ^ n + q) = 0 := by
      simp only [q, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C]
      rw [mul_add, Finset.mul_sum]
      have e1 : algebraMap A K f ^ n * y ^ n = algebraMap A K (x ^ n) := by
        rw [hy, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hfK), map_pow]
      have e2 : ∀ i ∈ Finset.range n, algebraMap A K f ^ n * (algebraMap A K (d (n - i)) * y ^ i) =
          algebraMap A K (c (n - i) * x ^ i) := by
        intro i hi
        have hi' : i ≤ n := (Finset.mem_range.mp hi).le
        rw [← hd (n - i), map_mul, map_mul, map_pow, map_pow, hy, div_pow]
        have hsplit : algebraMap A K f ^ n = algebraMap A K f ^ (n - i) * algebraMap A K f ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hi']
        rw [hsplit, div_eq_mul_inv]
        have hFi : algebraMap A K f ^ i ≠ 0 := pow_ne_zero _ hfK
        linear_combination (algebraMap A K (d (n - i)) * algebraMap A K f ^ (n - i) * algebraMap A K x ^ i) *
          mul_inv_cancel₀ hFi
      rw [e1, Finset.sum_congr rfl e2, ← map_sum, ← map_add, heq, map_zero]
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd (pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hn) |>.mp h) hfK
    · exact h
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine Ideal.mem_span_singleton'.mpr ⟨a, ?_⟩
  apply IsFractionRing.injective A K
  rw [map_mul, ha, hy, div_mul_cancel₀ _ hfK]

end

section
variable {R : Type u} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.mem_span_of_isIntegralOverIdeal_of_regular (hreg : ∀ (P : Ideal R) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    {f x : R} (hf : f ∈ nonZeroDivisors R) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (Ideal.span {f}) x) : x ∈ Ideal.span {f} := by
  by_contra hne
  let Q : Ideal R := (Ideal.span {f}).colon {x}
  have hQ : Q ≠ ⊤ := fun h => hne (by
    have h1 : (1 : R) ∈ Q := h ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, one_smul] at h1
    exact h1)
  obtain ⟨P, hPmax, hQP⟩ := Ideal.exists_le_maximal Q hQ
  have := hPmax.isPrime
  have := hreg P
  have : IsIntegrallyClosed (Localization.AtPrime P) := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  have : IsDomain (Localization.AtPrime P) := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  let φ := algebraMap R (Localization.AtPrime P)
  have hf' : φ f ≠ 0 := by
    intro h0
    obtain ⟨⟨m, hm⟩, hmf⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ f).mp h0
    have hm0 : m = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff hf).mp hmf
    exact hm (hm0 ▸ P.zero_mem)
  have hx' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (Ideal.span {φ f}) (φ x) := by
    obtain ⟨n, c, hc, heq⟩ := hx
    refine ⟨n, fun i => φ (c i), fun i => ?_, ?_⟩
    · have h1 := Ideal.mem_map_of_mem φ (hc i)
      rwa [Ideal.map_pow, Ideal.map_span, Set.image_singleton] at h1
    · have h1 := congrArg φ heq
      simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using h1
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.mem_span_of_isIntegralOverIdeal_of_ne_zero hf' hx')
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl a
  have hspec := IsLocalization.mk'_spec (Localization.AtPrime P) r s
  have h2 : φ (r * f) = φ (s * x) := by
    rw [map_mul, map_mul, ← ha, ← hspec]
    ring
  obtain ⟨⟨t, ht⟩, htt⟩ := (IsLocalization.eq_iff_exists P.primeCompl _).mp h2
  have hts : t * s ∈ Q := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    have htt' : t * (r * f) = t * (↑s * x) := htt
    exact Ideal.mem_span_singleton'.mpr ⟨t * r, by linear_combination htt'⟩
  exact (hPmax.isPrime.mem_or_mem (hQP hts)).elim ht s.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.mem_of_isIntegralOverIdeal_of_le_span {f : R} (hf : f ∈ nonZeroDivisors R) {K : Ideal R} (hle : K ≤ Ideal.span {f})
    (hfK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal K f) : f ∈ K := by
  let b : Ideal R := K.colon {f}
  have hKb : K ≤ Ideal.span {f} * b := by
    intro y hy
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hle hy)
    refine Ideal.mem_span_singleton_mul.mpr ⟨r, ?_, by rw [mul_comm]; exact hr⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul, hr]
    exact hy
  obtain ⟨n, c, hc, heq⟩ := hfK
  have hd : ∀ i, ∃ d ∈ b ^ i, f ^ i * d = c i := fun i => by
    have h1 : c i ∈ (Ideal.span {f} * b) ^ i := Ideal.pow_right_mono hKb i (hc i)
    rw [mul_pow, Ideal.span_singleton_pow] at h1
    exact Ideal.mem_span_singleton_mul.mp h1
  choose d hdb hdc using hd
  have hsum : f ^ n * (1 + ∑ i ∈ Finset.range n, d (n - i)) = 0 := by
    rw [← heq, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := (Finset.mem_range.mp hi).le
    rw [← hdc (n - i)]
    have hsplit : f ^ n = f ^ (n - i) * f ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    rw [hsplit]
    ring
  have h1 : 1 + ∑ i ∈ Finset.range n, d (n - i) = 0 := by
    rw [mul_comm] at hsum
    exact (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hf n)).mp hsum
  have hb : ∑ i ∈ Finset.range n, d (n - i) ∈ b := by
    refine Ideal.sum_mem _ fun i hi => ?_
    have hi' : n - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    exact Ideal.pow_le_self hi' (hdb (n - i))
  have h1b : (1 : R) ∈ b := by
    have : (1 : R) = -∑ i ∈ Finset.range n, d (n - i) := by linear_combination h1
    rw [this]
    exact b.neg_mem hb
  rw [Submodule.mem_colon_singleton, one_smul] at h1b
  exact h1b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.exists_mul_eq_mul_of_pow_eq_span {f : R} (hf : f ∈ nonZeroDivisors R) {I : Ideal R} {n : ℕ}
    (hI : I ^ (n + 1) = Ideal.span {f}) (P : Ideal R) [hP : P.IsPrime] :
    ∃ a ∈ I, ∃ c ∈ I ^ n, ∃ r ∉ P, a * c = r * f := by
  by_contra h
  push Not at h
  have hle : I ^ (n + 1) ≤ P * Ideal.span {f} := by
    rw [pow_succ']
    refine Ideal.mul_le.mpr fun a ha c hc => ?_
    have hac : a * c ∈ Ideal.span {f} := by
      rw [← hI, pow_succ']
      exact Ideal.mul_mem_mul ha hc
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hac
    by_cases hrP : r ∈ P
    · rw [← hr]
      exact Ideal.mul_mem_mul hrP (Ideal.mem_span_singleton_self f)
    · exact absurd hr.symm (h a ha c hc r hrP)
  have hfm : f ∈ P * Ideal.span {f} := hle (hI ▸ Ideal.mem_span_singleton_self f)
  obtain ⟨q, hq, hqf⟩ := Ideal.mem_mul_span_singleton.mp hfm
  have h0 : (1 - q) * f = 0 := by rw [sub_mul, one_mul, hqf, sub_self]
  have h1 : 1 - q = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff hf).mp h0
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (by rw [show (1 : R) = q by linear_combination h1]; exact hq))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.map_eq_span_of_away {R' : Type u} [CommRing R'] [Algebra R R'] {r : R} [IsLocalization.Away r R']
    {f a c : R} (hf : f ∈ nonZeroDivisors R) {I : Ideal R} {n : ℕ} (hI : I ^ (n + 1) = Ideal.span {f})
    (ha : a ∈ I) (hc : c ∈ I ^ n) (hac : a * c = r * f) :
    I.map (algebraMap R R') = Ideal.span {algebraMap R R' a} ∧ algebraMap R R' a ∈ nonZeroDivisors R' := by
  set φ := algebraMap R R'
  have hf' : φ f ∈ nonZeroDivisors R' :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r) R' hf
  have hr' : IsUnit (φ r) := IsLocalization.Away.algebraMap_isUnit r
  have hac' : φ a * φ c = φ r * φ f := by rw [← map_mul, ← map_mul, hac]
  have hc' : ∀ z : R', z * φ c = 0 → z = 0 := fun z hz => by
    have h1 : (z * φ r) * φ f = 0 := by linear_combination (φ a) * hz - z * hac'
    have h2 := (mul_right_mem_nonZeroDivisors_eq_zero_iff hf').mp h1
    exact (hr'.mul_left_eq_zero).mp h2
  have ha' : ∀ z : R', z * φ a = 0 → z = 0 := fun z hz => by
    have h1 : (z * φ r) * φ f = 0 := by linear_combination (φ c) * hz - z * hac'
    have h2 := (mul_right_mem_nonZeroDivisors_eq_zero_iff hf').mp h1
    exact (hr'.mul_left_eq_zero).mp h2
  refine ⟨le_antisymm ?_ ?_, mem_nonZeroDivisors_iff_right.mpr ha'⟩
  · refine Ideal.map_le_iff_le_comap.mpr fun y hy => ?_
    have hyc : y * c ∈ Ideal.span {f} := by
      rw [← hI, pow_succ']
      exact Ideal.mul_mem_mul hy hc
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hyc
    have hs' : φ s * φ f = φ y * φ c := by rw [← map_mul, ← map_mul, hs]
    have h1 : (φ y * φ r - φ a * φ s) * φ c = 0 := by linear_combination (-(φ r)) * hs' - (φ s) * hac'
    have h3 := hc' _ h1
    have hu : φ r * ↑hr'.unit⁻¹ = 1 := hr'.mul_val_inv
    exact Ideal.mem_span_singleton'.mpr ⟨φ s * ↑hr'.unit⁻¹, by linear_combination (-(↑hr'.unit⁻¹ : R')) * h3 + (φ y) * hu⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem φ ha

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.LocalGenerators
