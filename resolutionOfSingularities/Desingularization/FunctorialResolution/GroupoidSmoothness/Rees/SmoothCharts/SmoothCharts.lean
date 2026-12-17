import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

section
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

noncomputable abbrev ChartRing (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : Type u :=
  Localization.Away (Q.chartParameter h₁ h₂)

noncomputable def toChartRing (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : Q.bigradedAlgebra →+* ChartRing Q h₁ h₂ :=
  (algebraMap (Q.Chart h₁ h₂) (ChartRing Q h₁ h₂)).comp (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂))

end

section
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma mk'_powers_eq_mul_invSelf_pow (f : A) (w : K) (L : ℕ) :
    IsLocalization.mk' (Localization.Away (algebraMap A K f)) w
      (⟨algebraMap A K f ^ L, L, rfl⟩ : Submonoid.powers (algebraMap A K f)) =
      algebraMap K _ w * IsLocalization.Away.invSelf (algebraMap A K f) ^ L := by
  rw [IsLocalization.mk'_eq_iff_eq_mul]
  simp only [map_pow]
  rw [mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf,
    one_pow, mul_one]

lemma algebraMap_mul_invSelf_eq_one (f : A) :
    algebraMap A (Localization.Away (algebraMap A K f)) f * IsLocalization.Away.invSelf (algebraMap A K f) = 1 := by
  rw [IsScalarTower.algebraMap_apply A K (Localization.Away (algebraMap A K f)), IsLocalization.Away.mul_invSelf]

lemma algebraMap_mul_invSelf_pow_mem_adjoin (𝔞 : Ideal A) (f : A) (k : ℕ) {c : A} (hc : c ∈ 𝔞 ^ k) :
    algebraMap A (Localization.Away (algebraMap A K f)) c * IsLocalization.Away.invSelf (algebraMap A K f) ^ k ∈
      Algebra.adjoin A {x | ∃ g ∈ 𝔞, x = algebraMap A (Localization.Away (algebraMap A K f)) g *
        IsLocalization.Away.invSelf (algebraMap A K f)} := by
  set ι : Localization.Away (algebraMap A K f) := IsLocalization.Away.invSelf (algebraMap A K f) with hι
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at hc
    refine Submodule.mul_induction_on (C := fun r => algebraMap A _ r * ι ^ (k + 1) ∈ _) hc
      (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · have : algebraMap A (Localization.Away (algebraMap A K f)) (x * y) * ι ^ (k + 1) =
          (algebraMap A _ x * ι ^ k) * (algebraMap A _ y * ι) := by rw [map_mul]; ring
      rw [this]; exact Subalgebra.mul_mem _ (ih hx) (Algebra.subset_adjoin ⟨y, hy, rfl⟩)
    · simp only [map_add, add_mul]; exact Subalgebra.add_mem _ hx hy

end

section
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem mk'_mem_normalizedBlowupChart (𝔞 : Ideal A) (f : A) {L : ℕ} {w : K} (hw : IsIntegralOverIdeal (𝔞 ^ L) w) :
    IsLocalization.mk' (Localization.Away (algebraMap A K f)) w
      (⟨algebraMap A K f ^ L, L, rfl⟩ : Submonoid.powers (algebraMap A K f)) ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f := by
  obtain ⟨n, a, ha, he⟩ := hw
  rw [mk'_powers_eq_mul_invSelf_pow]
  set ι : Localization.Away (algebraMap A K f) := IsLocalization.Away.invSelf (algebraMap A K f) with hι
  set B := Algebra.adjoin A {x | ∃ g ∈ 𝔞, x = algebraMap A (Localization.Away (algebraMap A K f)) g * ι}
  rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  have hc : ∀ i, algebraMap A (Localization.Away (algebraMap A K f)) (a (i + 1)) * ι ^ (L * (i + 1)) ∈ B :=
    fun i => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.algebraMap_mul_invSelf_pow_mem_adjoin 𝔞 f _ (by rw [pow_mul]; exact ha (i + 1))
  refine ⟨Polynomial.X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
    Polynomial.C (⟨_, hc i⟩ : B) * Polynomial.X ^ (n - i), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast (by omega : n - i < n + 1)
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    have key : ∀ i ∈ Finset.range (n + 1),
        algebraMap B (Localization.Away (algebraMap A K f)) ⟨_, hc i⟩ *
          (algebraMap K _ w * ι ^ L) ^ (n - i) =
        ι ^ (L * (n + 1)) * algebraMap K (Localization.Away (algebraMap A K f))
          (algebraMap A K (a (i + 1)) * w ^ (n - i)) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have hx : L * (i + 1) + L * (n - i) = L * (n + 1) := by rw [← mul_add]; congr 1; omega
      simp only [Subalgebra.algebraMap_mk, Algebra.algebraMap_self, RingHom.id_apply]
      rw [map_mul (algebraMap K _), map_pow (algebraMap K _), ← IsScalarTower.algebraMap_apply A K]
      calc _ = algebraMap A (Localization.Away (algebraMap A K f)) (a (i + 1)) *
            algebraMap K _ w ^ (n - i) * ι ^ (L * (i + 1) + L * (n - i)) := by
              rw [pow_add, mul_pow, ← pow_mul]; ring
        _ = _ := by rw [hx]; ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← map_sum]
    calc _ = ι ^ (L * (n + 1)) * algebraMap K (Localization.Away (algebraMap A K f)) (w ^ (n + 1) +
          ∑ i ∈ Finset.range (n + 1), algebraMap A K (a (i + 1)) * w ^ (n - i)) := by
            rw [map_add, mul_add, map_pow, mul_pow, ← pow_mul]; ring
      _ = 0 := by rw [he, map_zero, mul_zero]

end

section
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma normalizedBlowupChart_raise_exponent (𝔞 : Ideal A) {f : A} (hf : f ∈ 𝔞) {c : A} {M : ℕ} (hc : c ∈ 𝔞 ^ M) (j : ℕ) :
    c * f ^ j ∈ 𝔞 ^ (M + j) ∧
    algebraMap A (Localization.Away (algebraMap A K f)) c * IsLocalization.Away.invSelf (algebraMap A K f) ^ M =
      algebraMap A (Localization.Away (algebraMap A K f)) (c * f ^ j) *
        IsLocalization.Away.invSelf (algebraMap A K f) ^ (M + j) := by
  refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul hc (Ideal.pow_mem_pow hf j), ?_⟩
  have h1 := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.algebraMap_mul_invSelf_eq_one (K := K) f
  rw [map_mul, map_pow, pow_add]
  calc _ = algebraMap A (Localization.Away (algebraMap A K f)) c * IsLocalization.Away.invSelf (algebraMap A K f) ^ M *
        (algebraMap A _ f * IsLocalization.Away.invSelf (algebraMap A K f)) ^ j := by rw [h1, one_pow, mul_one]
    _ = _ := by ring

lemma exists_pow_form_of_mem_adjoin (𝔞 : Ideal A) {f : A} (hf : f ∈ 𝔞) {y : Localization.Away (algebraMap A K f)}
    (hy : y ∈ Algebra.adjoin A {x | ∃ g ∈ 𝔞, x = algebraMap A (Localization.Away (algebraMap A K f)) g *
        IsLocalization.Away.invSelf (algebraMap A K f)}) :
    ∃ (M : ℕ) (c : A), c ∈ 𝔞 ^ M ∧
      y = algebraMap A (Localization.Away (algebraMap A K f)) c * IsLocalization.Away.invSelf (algebraMap A K f) ^ M := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact ⟨1, g, by rwa [pow_one], by rw [pow_one]⟩
  | algebraMap r => exact ⟨0, r, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨M1, c1, h1, rfl⟩ := hx
    obtain ⟨M2, c2, h2, rfl⟩ := hy
    obtain ⟨m1, e1⟩ := normalizedBlowupChart_raise_exponent (K := K) 𝔞 hf h1 M2
    obtain ⟨m2, e2⟩ := normalizedBlowupChart_raise_exponent (K := K) 𝔞 hf h2 M1
    refine ⟨M1 + M2, c1 * f ^ M2 + c2 * f ^ M1, Ideal.add_mem _ m1 (by rwa [add_comm]), ?_⟩
    rw [e1, e2, map_add, add_mul, add_comm M2 M1]
  | mul x y _ _ hx hy =>
    obtain ⟨M1, c1, h1, rfl⟩ := hx
    obtain ⟨M2, c2, h2, rfl⟩ := hy
    exact ⟨M1 + M2, c1 * c2, by rw [pow_add]; exact Ideal.mul_mem_mul h1 h2, by rw [map_mul, pow_add]; ring⟩

theorem exists_of_mem_normalizedBlowupChart (𝔞 : Ideal A) {f : A} (hf : f ∈ 𝔞) {z : Localization.Away (algebraMap A K f)}
    (hz : z ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) :
    ∃ (L : ℕ) (w : K), IsIntegralOverIdeal (𝔞 ^ L) w ∧
      z = IsLocalization.mk' _ w (⟨algebraMap A K f ^ L, L, rfl⟩ : Submonoid.powers (algebraMap A K f)) := by
  have hFι := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.algebraMap_mul_invSelf_eq_one (K := K) f
  rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hz
  obtain ⟨p, hpm, hp⟩ := hz
  obtain ⟨⟨w0, s⟩, hz0⟩ := IsLocalization.mk'_surjective (Submonoid.powers (algebraMap A K f)) z
  obtain ⟨N, hN⟩ := s.2
  have hz0' : IsLocalization.mk' (Localization.Away (algebraMap A K f)) w0 s = z := hz0
  have hzW : z = algebraMap K _ w0 * IsLocalization.Away.invSelf (algebraMap A K f) ^ N := by
    rw [← mk'_powers_eq_mul_invSelf_pow, ← hz0']; congr 1; exact Subtype.ext hN.symm
  subst hzW
  have hcoef : ∀ i, ∃ (M : ℕ) (c : A), c ∈ 𝔞 ^ M ∧ ((p.coeff i : _) : Localization.Away (algebraMap A K f)) =
      algebraMap A _ c * IsLocalization.Away.invSelf (algebraMap A K f) ^ M :=
    fun i => exists_pow_form_of_mem_adjoin 𝔞 hf (p.coeff i).2
  choose Mf cf hcf hcf' using hcoef
  have hp' : ∑ i ∈ Finset.range (p.natDegree + 1), ((p.coeff i : _) : Localization.Away (algebraMap A K f)) *
      (algebraMap K _ w0 * IsLocalization.Away.invSelf (algebraMap A K f) ^ N) ^ i = 0 := by
    rw [← hp, Polynomial.eval₂_eq_sum_range]; rfl
  rw [Finset.sum_range_succ, hpm.coeff_natDegree, OneMemClass.coe_one, one_mul, add_comm] at hp'
  obtain ⟨coef, hcoef⟩ : ∃ coef : ℕ → Localization.Away (algebraMap A K f),
      ∀ i, coef i = ((p.coeff i : _) : Localization.Away (algebraMap A K f)) := ⟨_, fun _ => rfl⟩
  simp only [← hcoef] at hp'
  have hcf'' : ∀ i, coef i = algebraMap A _ (cf i) * IsLocalization.Away.invSelf (algebraMap A K f) ^ Mf i :=
    fun i => (hcoef i).trans (hcf' i)
  obtain ⟨d, hd⟩ : ∃ d, p.natDegree = d := ⟨_, rfl⟩
  rw [hd] at hp'
  clear hcf' hcoef hp hpm hz0 hz0' hd p
  set M := ∑ i ∈ Finset.range d, Mf i with hM
  have hMle : ∀ i < d, Mf i ≤ M := fun i hi =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (Mf j)) (Finset.mem_range.2 hi)
  have hc' : ∀ i < d, cf i * f ^ (M - Mf i) ∈ 𝔞 ^ M ∧
      coef i =
        algebraMap A _ (cf i * f ^ (M - Mf i)) * IsLocalization.Away.invSelf (algebraMap A K f) ^ M := by
    intro i hi
    obtain ⟨h1, h2⟩ := normalizedBlowupChart_raise_exponent (K := K) 𝔞 hf (hcf i) (M - Mf i)
    rw [Nat.add_sub_cancel' (hMle i hi)] at h1 h2
    exact ⟨h1, (hcf'' i).trans h2⟩
  set c' : ℕ → A := fun i => cf i * f ^ (M - Mf i) with hc'def
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · rw [hd0, pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at hp'
    have : Subsingleton (Localization.Away (algebraMap A K f)) := subsingleton_of_zero_eq_one hp'.symm
    exact ⟨0, 0, ⟨0, fun _ => 0, fun _ => Submodule.zero_mem _, by simp⟩, Subsingleton.elim _ _⟩
  obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  set E : K := (w0 * (algebraMap A K f) ^ M) ^ d + ∑ i ∈ Finset.range d,
    algebraMap A K (c' i * f ^ (M * (d - 1 - i) + N * (d - i))) * (w0 * (algebraMap A K f) ^ M) ^ i with hE
  have hGF : algebraMap K (Localization.Away (algebraMap A K f)) (algebraMap A K f) = (algebraMap A (Localization.Away (algebraMap A K f)) f) :=
    (IsScalarTower.algebraMap_apply A K (Localization.Away (algebraMap A K f)) f).symm
  have hEmap : algebraMap K (Localization.Away (algebraMap A K f)) E = (algebraMap A (Localization.Away (algebraMap A K f)) f) ^ ((M + N) * d) * (((algebraMap K (Localization.Away (algebraMap A K f)) w0) * (IsLocalization.Away.invSelf (algebraMap A K f)) ^ N) ^ d +
      ∑ i ∈ Finset.range d, coef i * ((algebraMap K (Localization.Away (algebraMap A K f)) w0) * (IsLocalization.Away.invSelf (algebraMap A K f)) ^ N) ^ i) := by
    rw [hE, map_add, map_sum, mul_add, Finset.mul_sum]
    congr 1
    · have key : (algebraMap A (Localization.Away (algebraMap A K f)) f) ^ (N * d) * (IsLocalization.Away.invSelf (algebraMap A K f)) ^ (N * d) = 1 := by rw [← mul_pow, hFι, one_pow]
      rw [map_pow, map_mul, map_pow, hGF]
      linear_combination (-((algebraMap K (Localization.Away (algebraMap A K f)) w0) ^ d * (algebraMap A (Localization.Away (algebraMap A K f)) f) ^ (M * d))) * key
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      obtain ⟨t, ht⟩ : ∃ t, d = i + 1 + t := ⟨d - 1 - i, by omega⟩
      have e1 : d - 1 - i = t := by omega
      have e2 : d - i = t + 1 := by omega
      rw [e1, e2, (hc' i hi').2]
      have key : (algebraMap A (Localization.Away (algebraMap A K f)) f) ^ (M + N * i) * (IsLocalization.Away.invSelf (algebraMap A K f)) ^ (M + N * i) = 1 := by rw [← mul_pow, hFι, one_pow]
      simp only [hc'def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply A K (Localization.Away (algebraMap A K f))]
      rw [ht]
      linear_combination (-(algebraMap A (Localization.Away (algebraMap A K f)) (cf i) * algebraMap A (Localization.Away (algebraMap A K f)) f ^ (M - Mf i) * (algebraMap K (Localization.Away (algebraMap A K f)) w0) ^ i * (algebraMap A (Localization.Away (algebraMap A K f)) f) ^ (M * i + M * t + N + N * t))) * key
  obtain ⟨⟨_, r, rfl⟩, hr⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap A K f)) (Localization.Away (algebraMap A K f)) E).1
    (by rw [hEmap, hp', mul_zero])
  have hr' : (algebraMap A K f) ^ r * E = 0 := hr
  set β : ℕ → A := fun i => c' i * f ^ (M * (d - 1 - i) + (N + r) * (d - i)) with hβ
  have hβmem : ∀ i < d, β i ∈ (𝔞 ^ (M + N + r)) ^ (d - i) := by
    intro i hi
    rw [← pow_mul]
    obtain ⟨t, ht⟩ : ∃ t, d = i + 1 + t := ⟨d - 1 - i, by omega⟩
    have : (M + N + r) * (d - i) = M + (M * (d - 1 - i) + (N + r) * (d - i)) := by
      rw [show d - 1 - i = t by omega, show d - i = t + 1 by omega]; ring
    rw [this, pow_add]; exact Ideal.mul_mem_mul (hc' i hi).1 (Ideal.pow_mem_pow hf _)
  have hw : (w0 * (algebraMap A K f) ^ (M + r)) ^ d + ∑ i ∈ Finset.range d, algebraMap A K (β i) * (w0 * (algebraMap A K f) ^ (M + r)) ^ i =
      (algebraMap A K f) ^ (r * d) * E := by
    rw [hE, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      obtain ⟨t, ht⟩ : ∃ t, d = i + 1 + t := ⟨d - 1 - i, by omega⟩
      simp only [hβ]
      rw [show d - 1 - i = t by omega, show d - i = t + 1 by omega]
      simp only [map_mul, map_pow]
      rw [ht]; ring
  refine ⟨M + N + r, w0 * (algebraMap A K f) ^ (M + r), ⟨m, fun k => if 1 ≤ k ∧ k ≤ d then β (d - k) else 0, ?_, ?_⟩, ?_⟩
  · intro k
    dsimp only
    split_ifs with hk
    · have := hβmem (d - k) (by omega); rwa [show d - (d - k) = k by omega] at this
    · exact Submodule.zero_mem _
  · have hsum : ∑ j ∈ Finset.range (m + 1), algebraMap A K (if 1 ≤ j + 1 ∧ j + 1 ≤ d then β (d - (j + 1)) else 0) *
        (w0 * (algebraMap A K f) ^ (M + r)) ^ (m - j) =
        ∑ i ∈ Finset.range d, algebraMap A K (β i) * (w0 * (algebraMap A K f) ^ (M + r)) ^ i := by
      rw [hm, ← Finset.sum_range_reflect (fun i => algebraMap A K (β i) * (w0 * (algebraMap A K f) ^ (M + r)) ^ i) (m + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [if_pos (by omega), show m + 1 - (j + 1) = m - j by omega, show m + 1 - 1 - j = m - j by omega]
    rw [hsum, ← hm, hw]
    have hrd : r * d = r * m + r := by rw [hm]; ring
    rw [hrd, pow_add, mul_assoc, hr', mul_zero]
  · rw [mk'_powers_eq_mul_invSelf_pow]
    have key : (algebraMap A (Localization.Away (algebraMap A K f)) f) ^ (M + r) * (IsLocalization.Away.invSelf (algebraMap A K f)) ^ (M + r) = 1 := by rw [← mul_pow, hFι, one_pow]
    simp only [map_mul, map_pow, hGF]
    linear_combination (-((algebraMap K (Localization.Away (algebraMap A K f)) w0) * (IsLocalization.Away.invSelf (algebraMap A K f)) ^ N)) * key

end

section
open Pointwise
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma algebraMap_integralOverIdeal_of_mem {I : Ideal A} {a : A} (ha : a ∈ I) : IsIntegralOverIdeal I (algebraMap A K a) := by
  refine ⟨0, fun i => if i = 1 then -a else 0, fun i => ?_, ?_⟩
  · by_cases h : i = 1
    · subst h; simpa using I.neg_mem ha
    · simp only [h, if_false]; exact Submodule.zero_mem _
  · simp

lemma algebraMap_mem_gradedPiece_of_mem_pow {𝔞 IS : Ideal A} {a b : ℕ} {Q : BigradedData A K} (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS)
    {j : ℕ} {x : A} (hx : x ∈ (𝔞 ^ a * IS ^ (b + 1)) ^ j) : algebraMap A K x ∈ Q.piece (0, j) := by
  have h2 := hQ.2 (0, j)
  have : algebraMap A K x ∈ (Q.piece (0, j) : Set K) := by
    rw [h2]
    show IsIntegralOverIdeal ((𝔞 ^ a * IS ^ b) ^ (0 + j) * IS ^ j) (algebraMap A K x)
    apply algebraMap_integralOverIdeal_of_mem
    have e : (𝔞 ^ a * IS ^ b) ^ (0 + j) * IS ^ j = (𝔞 ^ a * IS ^ (b + 1)) ^ j := by
      rw [zero_add, ← mul_pow, mul_assoc, ← pow_succ]
    rw [e]; exact hx
  exact this

variable (Q : BigradedData A K) {R' : Type*} [CommRing R'] (φ : Q.bigradedAlgebra →+* R')

open scoped Classical in
noncomputable def degreeEval (j : ℕ) (x : A) : R' :=
  if h : algebraMap A K x ∈ Q.piece (0, j) then φ (Q.generator h) else 0

variable {Q φ}

lemma degreeEval_eq {j : ℕ} {x : A} (hx : algebraMap A K x ∈ Q.piece (0, j)) : degreeEval Q φ j x = φ (Q.generator hx) :=
  dif_pos hx

lemma degreeEval_add {j : ℕ} {x y : A} (hx : algebraMap A K x ∈ Q.piece (0, j)) (hy : algebraMap A K y ∈ Q.piece (0, j)) :
    degreeEval Q φ j (x + y) = degreeEval Q φ j x + degreeEval Q φ j y := by
  have hxy : algebraMap A K (x + y) ∈ Q.piece (0, j) := by rw [map_add]; exact add_mem hx hy
  rw [degreeEval_eq hxy, degreeEval_eq hx, degreeEval_eq hy, ← map_add]
  congr 1
  apply Subtype.ext
  simp [BigradedData.generator, bigradedMonomial, map_add, AddMonoidAlgebra.single_add]

lemma degreeEval_mul {j l : ℕ} {x y : A} (hx : algebraMap A K x ∈ Q.piece (0, j)) (hy : algebraMap A K y ∈ Q.piece (0, l)) :
    degreeEval Q φ (j + l) (x * y) = degreeEval Q φ j x * degreeEval Q φ l y := by
  have hxy : algebraMap A K (x * y) ∈ Q.piece (0, j + l) := by
    have := Q.mul_mem_piece (0, j) (0, l) _ _ hx hy
    rw [map_mul]
    convert this using 2
  rw [degreeEval_eq hxy, degreeEval_eq hx, degreeEval_eq hy, ← map_mul]
  congr 1
  apply Subtype.ext
  simp [BigradedData.generator, bigradedMonomial, map_mul, AddMonoidAlgebra.single_mul_single]

lemma degreeEval_smul {j : ℕ} (t : A) {x : A} (hx : algebraMap A K x ∈ Q.piece (0, j)) :
    degreeEval Q φ j (t * x) = φ (algebraMap A Q.bigradedAlgebra t) * degreeEval Q φ j x := by
  have htx : algebraMap A K (t * x) ∈ Q.piece (0, j) := by
    have := (Q.piece (0, j)).smul_mem t hx
    rwa [Algebra.smul_def, ← map_mul] at this
  rw [degreeEval_eq htx, degreeEval_eq hx, ← map_mul]
  congr 1
  apply Subtype.ext
  simp only [BigradedData.generator, bigradedMonomial, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, map_mul]
  rw [AddMonoidAlgebra.coe_algebraMap]
  simp [AddMonoidAlgebra.single_mul_single]

lemma degreeEval_zero (j : ℕ) : degreeEval Q φ j (0 : A) = 0 := by
  have h0 : algebraMap A K 0 ∈ Q.piece (0, j) := by rw [map_zero]; exact zero_mem _
  rw [degreeEval_eq h0]
  have : Q.generator h0 = 0 := Subtype.ext (by simp [BigradedData.generator, bigradedMonomial])
  rw [this, map_zero]

lemma exists_prod_of_mem_set_pow (I : Ideal A) : ∀ (m : ℕ) (p : A), p ∈ (I : Set A) ^ m →
    ∃ l : Fin m → A, (∀ i, l i ∈ I) ∧ p = ∏ i, l i
  | 0, p, hp => by
    rw [pow_zero, Set.mem_one] at hp
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [hp]⟩
  | m + 1, p, hp => by
    rw [pow_succ, Set.mem_mul] at hp
    obtain ⟨x, hx, y, hy, rfl⟩ := hp
    obtain ⟨l, hl, rfl⟩ := exists_prod_of_mem_set_pow I m x hx
    refine ⟨Fin.snoc l y, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hy
      · simpa using hl i
    · rw [Fin.prod_univ_castSucc]; simp

variable (P : Ideal R') [hP : P.IsPrime]

lemma exists_pow_not_mem_of_mem_pow (I : Ideal A) (m : ℕ) (hm : 1 ≤ m) (c : A)
    (hc : ∀ y ∈ I ^ m, algebraMap A K (c * y) ∈ Q.piece (0, 1)) {x : A} (hx : x ∈ I ^ m)
    (hne : degreeEval Q φ 1 (c * x) ∉ P) : ∃ y ∈ I, degreeEval Q φ 1 (c * y ^ m) ∉ P := by
  classical
  have step1 : ∃ p ∈ (I : Set A) ^ m, degreeEval Q φ 1 (c * p) ∉ P := by
    have hx' : x ∈ Submodule.span A ((I : Set A) ^ m) := by
      rw [← Submodule.pow_eq_span_pow_set]; exact hx
    revert hne
    refine Submodule.span_induction (p := fun z hz => degreeEval Q φ 1 (c * z) ∉ P →
      ∃ p ∈ (I : Set A) ^ m, degreeEval Q φ 1 (c * p) ∉ P) ?_ ?_ ?_ ?_ hx'
    · intro z hz h; exact ⟨z, hz, h⟩
    · intro h; exact absurd (by rw [mul_zero, degreeEval_zero]; exact P.zero_mem) h
    · intro y z hy hz ihy ihz h
      have hy' : y ∈ I ^ m := by rw [Submodule.pow_eq_span_pow_set]; exact hy
      have hz' : z ∈ I ^ m := by rw [Submodule.pow_eq_span_pow_set]; exact hz
      rw [mul_add, degreeEval_add (hc y hy') (hc z hz')] at h
      by_cases h1 : degreeEval Q φ 1 (c * y) ∈ P
      · exact ihz (fun h2 => h (P.add_mem h1 h2))
      · exact ihy h1
    · intro t z hz ih h
      have hz' : z ∈ I ^ m := by rw [Submodule.pow_eq_span_pow_set]; exact hz
      rw [smul_eq_mul, mul_left_comm, degreeEval_smul t (hc z hz')] at h
      exact ih (fun h2 => h (P.mul_mem_left _ h2))
  obtain ⟨p, hp, hpP⟩ := step1
  obtain ⟨l, hl, rfl⟩ := exists_prod_of_mem_set_pow I m p hp
  have hmem : ∀ i, algebraMap A K (c * l i ^ m) ∈ Q.piece (0, 1) :=
    fun i => hc _ (Ideal.pow_mem_pow (hl i) m)
  have hmem0 : algebraMap A K (c * ∏ i, l i) ∈ Q.piece (0, 1) := by
    apply hc; rw [Submodule.pow_eq_span_pow_set]; exact Submodule.subset_span hp
  have hprod : degreeEval Q φ 1 (c * ∏ i, l i) ^ m = ∏ i, degreeEval Q φ 1 (c * l i ^ m) := by
    rw [degreeEval_eq hmem0]
    simp_rw [degreeEval_eq (hmem _)]
    rw [← map_pow, ← map_prod]
    congr 1
    apply Subtype.ext
    simp only [BigradedData.generator, bigradedMonomial, SubmonoidClass.coe_pow, SubmonoidClass.coe_finsetProd,
      AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← map_pow, ← map_prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
  by_contra hall
  push Not at hall
  have : ∏ i, degreeEval Q φ 1 (c * l i ^ m) ∈ P :=
    Ideal.IsPrime.prod_mem_iff.2 ⟨⟨0, hm⟩, Finset.mem_univ _, hall _ (hl _)⟩
  rw [← hprod] at this
  exact hpP (hP.mem_of_pow_mem _ this)

end

section
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma sum_single_eq_single_sum {ι M R : Type*} [AddMonoid M] [Semiring R] (s : Finset ι) (d : M) (g : ι → R) :
    ∑ i ∈ s, AddMonoidAlgebra.single d (g i) = AddMonoidAlgebra.single d (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.single_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, AddMonoidAlgebra.single_add]

lemma coe_bigradedGenerator {Q : BigradedData A K} {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    Q.bigradedAlgebra.val (Q.generator hx) = AddMonoidAlgebra.single ν x := rfl

variable {Q : BigradedData A K} {R' : Type*} [CommRing R'] {φ : Q.bigradedAlgebra →+* R'} (P : Ideal R') [hP : P.IsPrime]

lemma exists_generator_not_mem_of_pow {𝔞 IS : Ideal A} {a b : ℕ} (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (j : ℕ) {x : A}
    (hx : x ∈ (𝔞 ^ a * IS ^ (b + 1)) ^ (j + 1)) (hne : degreeEval Q φ (j + 1) x ∉ P) :
    ∃ d ∈ 𝔞 ^ a * IS ^ (b + 1), degreeEval Q φ 1 d ∉ P := by
  rw [pow_succ] at hx
  revert hne
  refine Submodule.mul_induction_on' (C := fun z _ => degreeEval Q φ (j + 1) z ∉ P →
    ∃ d ∈ 𝔞 ^ a * IS ^ (b + 1), degreeEval Q φ 1 d ∉ P) ?_ ?_ hx
  · intro y hy d hd h
    have hy' := algebraMap_mem_gradedPiece_of_mem_pow hQ hy
    have hd' := algebraMap_mem_gradedPiece_of_mem_pow (j := 1) hQ (by rwa [pow_one])
    rw [degreeEval_mul hy' hd'] at h
    exact ⟨d, hd, fun h2 => h (P.mul_mem_left _ h2)⟩
  · intro y hy z hz ihy ihz h
    have hy' := algebraMap_mem_gradedPiece_of_mem_pow hQ (by rw [pow_succ]; exact hy)
    have hz' := algebraMap_mem_gradedPiece_of_mem_pow hQ (by rw [pow_succ]; exact hz)
    rw [degreeEval_add hy' hz'] at h
    by_cases h1 : degreeEval Q φ (j + 1) y ∈ P
    · exact ihz (fun h2 => h (P.add_mem h1 h2))
    · exact ihy h1

lemma exists_mul_not_mem_of_mem_product {𝔞 IS : Ideal A} {a b : ℕ} (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) {x : A}
    (hx : x ∈ 𝔞 ^ a * IS ^ (b + 1)) (hne : degreeEval Q φ 1 x ∉ P) :
    ∃ g ∈ 𝔞 ^ a, ∃ t ∈ IS ^ (b + 1), degreeEval Q φ 1 (g * t) ∉ P := by
  revert hne
  refine Submodule.mul_induction_on' (C := fun z _ => degreeEval Q φ 1 z ∉ P →
    ∃ g ∈ 𝔞 ^ a, ∃ t ∈ IS ^ (b + 1), degreeEval Q φ 1 (g * t) ∉ P) ?_ ?_ hx
  · intro g hg t ht h
    exact ⟨g, hg, t, ht, h⟩
  · intro y hy z hz ihy ihz h
    have hy' := algebraMap_mem_gradedPiece_of_mem_pow (j := 1) hQ (by rw [pow_one]; exact hy)
    have hz' := algebraMap_mem_gradedPiece_of_mem_pow (j := 1) hQ (by rw [pow_one]; exact hz)
    rw [degreeEval_add hy' hz'] at h
    by_cases h1 : degreeEval Q φ 1 y ∈ P
    · exact ihz (fun h2 => h (P.add_mem h1 h2))
    · exact ihy h1

end

section
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

set_option synthInstance.maxHeartbeats 200000 in
theorem span_chartGenerators_eq_top (𝔞 IS : Ideal A) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (Q : BigradedData A K)
    (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    Ideal.span {r : ChartRing Q h₁ h₂ | ∃ f ∈ 𝔞, ∃ s ∈ IS,
      ∃ h : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1), r = toChartRing Q h₁ h₂ (Q.generator h)} = ⊤ := by
  classical
  by_contra hne
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have hP : P.IsPrime := hPmax.isPrime
  set φ := toChartRing Q h₁ h₂ with hφ
  have hS : ∀ f ∈ 𝔞, ∀ s ∈ IS, ∀ h : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1),
      φ (Q.generator h) ∈ P :=
    fun f hf s hs h => hle (Ideal.subset_span ⟨f, hf, s, hs, h, rfl⟩)
  have hu : IsUnit (φ (Q.generator h₂)) := by
    have h1 : IsUnit (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) :=
      IsLocalization.Away.algebraMap_isUnit _
    rw [map_mul] at h1
    exact (isUnit_of_mul_isUnit_right h1).map (algebraMap (Q.Chart h₁ h₂) (ChartRing Q h₁ h₂))
  have hnP : φ (Q.generator h₂) ∉ P := fun h => hPmax.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
  have hI : IsIntegralOverIdeal ((𝔞 ^ a * IS ^ b) ^ (0 + (n' + 1)) * IS ^ (n' + 1)) m₂ := by
    have : m₂ ∈ (Q.piece (0, n' + 1) : Set K) := h₂
    rw [hQ.2] at this; exact this
  obtain ⟨N, c, hc, heq⟩ := hI
  have hJ : (𝔞 ^ a * IS ^ b) ^ (0 + (n' + 1)) * IS ^ (n' + 1) = (𝔞 ^ a * IS ^ (b + 1)) ^ (n' + 1) := by
    rw [zero_add, ← mul_pow, mul_assoc, ← pow_succ]
  have hci : ∀ i, c (i + 1) ∈ (𝔞 ^ a * IS ^ (b + 1)) ^ ((n' + 1) * (i + 1)) := fun i => by
    rw [pow_mul, ← hJ]; exact hc (i + 1)
  have hmc : ∀ i, algebraMap A K (c (i + 1)) ∈ Q.piece (0, (n' + 1) * (i + 1)) := fun i => algebraMap_mem_gradedPiece_of_mem_pow hQ (hci i)
  have hid : Q.generator h₂ ^ (N + 1) + ∑ i ∈ Finset.range (N + 1), Q.generator (hmc i) * Q.generator h₂ ^ (N - i) = 0 := by
    have hinj : Function.Injective (Q.bigradedAlgebra.val) := Subtype.val_injective
    apply hinj
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, coe_bigradedGenerator, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single]
    have hterm : ∀ i ∈ Finset.range (N + 1),
        AddMonoidAlgebra.single ((0, (n' + 1) * (i + 1)) + (N - i) • ((0 : ℕ), n' + 1))
          (algebraMap A K (c (i + 1)) * m₂ ^ (N - i))
          = AddMonoidAlgebra.single ((N + 1) • ((0 : ℕ), n' + 1)) (algebraMap A K (c (i + 1)) * m₂ ^ (N - i)) := by
      intro i hi
      obtain ⟨k, rfl⟩ : ∃ k, N = i + k := ⟨N - i, by have := Finset.mem_range.1 hi; omega⟩
      congr 1
      ext
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [show i + k - i = k by omega]; ring
    rw [Finset.sum_congr rfl hterm, sum_single_eq_single_sum, ← AddMonoidAlgebra.single_add, heq,
      AddMonoidAlgebra.single_zero]
  have hφid : φ (Q.generator h₂) ^ (N + 1) + ∑ i ∈ Finset.range (N + 1), φ (Q.generator (hmc i)) * φ (Q.generator h₂) ^ (N - i) = 0 := by
    have h0 := congrArg φ hid
    rw [φ.map_add, φ.map_finsetSum, φ.map_zero, φ.map_pow] at h0
    rw [← h0]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [φ.map_mul, φ.map_pow]
  have hex : ∃ i ∈ Finset.range (N + 1), φ (Q.generator (hmc i)) ∉ P := by
    by_contra hall
    push Not at hall
    have hsum : ∑ i ∈ Finset.range (N + 1), φ (Q.generator (hmc i)) * φ (Q.generator h₂) ^ (N - i) ∈ P :=
      Ideal.sum_mem _ (fun i hi => P.mul_mem_right _ (hall i hi))
    have : φ (Q.generator h₂) ^ (N + 1) ∈ P := by
      rw [eq_neg_of_add_eq_zero_left (G := ChartRing Q h₁ h₂) hφid]; exact P.neg_mem hsum
    exact hnP (hP.mem_of_pow_mem _ this)
  obtain ⟨i, -, hi⟩ := hex
  have hj : (n' + 1) * (i + 1) = ((n' + 1) * i + n') + 1 := by ring
  have hx : c (i + 1) ∈ (𝔞 ^ a * IS ^ (b + 1)) ^ (((n' + 1) * i + n') + 1) := hj ▸ hci i
  have hne' : degreeEval Q φ (((n' + 1) * i + n') + 1) (c (i + 1)) ∉ P := by
    rw [← hj, degreeEval_eq (hmc i)]; exact hi
  obtain ⟨d, hd, hdP⟩ := exists_generator_not_mem_of_pow P hQ _ hx hne'
  obtain ⟨g, hg, t, ht, hgt⟩ := exists_mul_not_mem_of_mem_product P hQ hd hdP
  obtain ⟨f, hf, hfP⟩ := exists_pow_not_mem_of_mem_pow P 𝔞 a ha t (fun y hy => algebraMap_mem_gradedPiece_of_mem_pow (j := 1) hQ (by
      rw [pow_one, mul_comm t y]; exact Ideal.mul_mem_mul hy ht)) hg (by rwa [mul_comm t g])
  obtain ⟨s, hs, hsP⟩ := exists_pow_not_mem_of_mem_pow P IS (b + 1) (by omega) (f ^ a) (fun y hy => algebraMap_mem_gradedPiece_of_mem_pow (j := 1) hQ (by
      rw [pow_one]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hf a) hy)) ht (by rwa [mul_comm (f ^ a) t])
  have hmem : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1) := algebraMap_mem_gradedPiece_of_mem_pow (j := 1) hQ (by
    rw [pow_one]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hf a) (Ideal.pow_mem_pow hs _))
  rw [degreeEval_eq hmem] at hsP
  exact hsP (hS f hf s hs hmem)

end

lemma smooth_toLaurent (R : Type u) [CommRing R] :
    (Polynomial.toLaurent : Polynomial R →+* LaurentPolynomial R).Smooth := by
  have h : (algebraMap (Polynomial R) (LaurentPolynomial R)).Smooth :=
    RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial R))
  have e : algebraMap (Polynomial R) (LaurentPolynomial R) = Polynomial.toLaurent :=
    RingHom.ext fun p => LaurentPolynomial.algebraMap_eq_toLaurent p
  rwa [e] at h

lemma smooth_algebraMap_laurent (R : Type u) [CommRing R] :
    (algebraMap R (AddMonoidAlgebra R ℤ)).Smooth := by
  have h1 : (algebraMap R (Polynomial R)).Smooth := RingHom.smooth_algebraMap.mpr (Algebra.Smooth.mk inferInstance inferInstance)
  have e : algebraMap R (AddMonoidAlgebra R ℤ) =
      (Polynomial.toLaurent : Polynomial R →+* LaurentPolynomial R).comp (algebraMap R (Polynomial R)) := by
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, Polynomial.algebraMap_eq, Polynomial.toLaurent_C]
    exact (LaurentPolynomial.C_eq_algebraMap c).symm
  rw [e]
  exact h1.comp (smooth_toLaurent R)

lemma smooth_mapRingHom_laurent {k E' : Type u} [CommRing k] [CommRing E'] (φ : k →+* E') (hφ : φ.Smooth) :
    (AddMonoidAlgebra.mapRingHom ℤ φ).Smooth := by
  let _ : Algebra k E' := φ.toAlgebra
  open scoped AlgebraMonoidAlgebra in
  exact RingHom.Smooth.isStableUnderBaseChange k E' (AddMonoidAlgebra k ℤ) (AddMonoidAlgebra E' ℤ) hφ

theorem smooth_laurentPolynomial_evalRingHom {k E : Type u} [CommRing k] [CommRing E] (φ : k →+* E) (hφ : φ.Smooth) :
    (Polynomial.eval₂RingHom ((algebraMap E (AddMonoidAlgebra E (ℤ × ℤ))).comp φ)
      (AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) (1 : E))).Smooth := by
  have hφ' : ((algebraMap E (AddMonoidAlgebra E ℤ)).comp φ).Smooth := hφ.comp (smooth_algebraMap_laurent E)
  have hG : ((AddMonoidAlgebra.mapRingHom ℤ ((algebraMap E (AddMonoidAlgebra E ℤ)).comp φ)).comp
      (Polynomial.toLaurent : Polynomial k →+* LaurentPolynomial k)).Smooth :=
    (smooth_toLaurent k).comp (smooth_mapRingHom_laurent _ hφ')
  have e : Polynomial.eval₂RingHom ((algebraMap E (AddMonoidAlgebra E (ℤ × ℤ))).comp φ)
      (AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) (1 : E)) =
      (AddMonoidAlgebra.curryRingEquiv (R := E) (M := ℤ) (N := ℤ)).symm.toRingHom.comp
      ((AddMonoidAlgebra.mapRingHom ℤ ((algebraMap E (AddMonoidAlgebra E ℤ)).comp φ)).comp
        (Polynomial.toLaurent : Polynomial k →+* LaurentPolynomial k)) := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        Polynomial.toLaurent_C]
      rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single]
      change AddMonoidAlgebra.single 0 (φ c) =
        AddMonoidAlgebra.curryRingEquiv.symm (AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 (φ c)))
      rw [AddMonoidAlgebra.curryRingEquiv_symm_single]; rfl
    · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        Polynomial.toLaurent_X]
      rw [LaurentPolynomial.T, AddMonoidAlgebra.mapRingHom_single, map_one]
      change _ = AddMonoidAlgebra.curryRingEquiv.symm (AddMonoidAlgebra.single 1 (AddMonoidAlgebra.single 0 1))
      rw [AddMonoidAlgebra.curryRingEquiv_symm_single]
  rw [e]
  exact hG.comp (RingHom.Smooth.of_bijective AddMonoidAlgebra.curryRingEquiv.symm.bijective)

section
variable {K : Type u} [CommRing K] {KP : Type u} [CommRing KP] [Algebra K KP]

def laurentDegree (ν : ℕ × ℕ) : ℤ × ℤ := (-(ν.2 : ℤ), (ν.1 : ℤ) + ν.2)

lemma laurentDegree_add (ν ν' : ℕ × ℕ) : laurentDegree (ν + ν') = laurentDegree ν + laurentDegree ν' := by
  simp only [laurentDegree, Prod.fst_add, Prod.snd_add, Nat.cast_add, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

lemma laurentDegree_injective : Function.Injective laurentDegree := by
  intro ν ν' h
  simp only [laurentDegree, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e2 : ν.2 = ν'.2 := by omega
  have e1 : ν.1 = ν'.1 := by omega
  exact Prod.ext e1 e2

noncomputable def laurentTwistCharacter (ζ : KP) : Multiplicative (ℕ × ℕ) →* AddMonoidAlgebra KP (ℤ × ℤ) where
  toFun ν := AddMonoidAlgebra.single (laurentDegree ν.toAdd) (ζ ^ (ν.toAdd.1 + ν.toAdd.2))
  map_one' := by
    simp [laurentDegree, AddMonoidAlgebra.one_def]
    rfl
  map_mul' ν ν' := by
    rw [AddMonoidAlgebra.single_mul_single, toAdd_mul, laurentDegree_add, ← pow_add]
    congr 2
    simp only [Prod.fst_add, Prod.snd_add]; ring

noncomputable def laurentTwist (ζ : KP) : AddMonoidAlgebra K (ℕ × ℕ) →ₐ[K] AddMonoidAlgebra KP (ℤ × ℤ) :=
  AddMonoidAlgebra.lift K (AddMonoidAlgebra KP (ℤ × ℤ)) (ℕ × ℕ) (laurentTwistCharacter ζ)

lemma laurentTwist_single (ζ : KP) (ν : ℕ × ℕ) (w : K) :
    laurentTwist ζ (AddMonoidAlgebra.single ν w) =
      AddMonoidAlgebra.single (laurentDegree ν) (algebraMap K KP w * ζ ^ (ν.1 + ν.2)) := by
  rw [laurentTwist, AddMonoidAlgebra.lift_single]
  simp only [laurentTwistCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [AddMonoidAlgebra.smul_single, Algebra.smul_def]

lemma laurentTwist_coeff (ζ : KP) (σ : AddMonoidAlgebra K (ℕ × ℕ)) (ν : ℕ × ℕ) :
    (laurentTwist ζ σ).coeff (laurentDegree ν) = algebraMap K KP (σ.coeff ν) * ζ ^ (ν.1 + ν.2) := by
  classical
  induction σ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [map_add, AddMonoidAlgebra.coeff_add, hp, hq, add_mul]
  | single μ w =>
    rw [laurentTwist_single]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hμ : μ = ν
    · subst hμ; simp
    · have : laurentDegree μ ≠ laurentDegree ν := fun e => hμ (laurentDegree_injective e)
      simp [hμ, this]

lemma algebraMap_coeff_eq_zero_of_laurentTwist_eq_zero {ζ : KP} (hζ : IsUnit ζ) {σ : AddMonoidAlgebra K (ℕ × ℕ)} (h : laurentTwist ζ σ = 0)
    (ν : ℕ × ℕ) : algebraMap K KP (σ.coeff ν) = 0 := by
  have := laurentTwist_coeff ζ σ ν
  rw [h] at this
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  exact ((hζ.pow _).mul_left_eq_zero).1 this.symm

lemma isUnit_single_of_isUnit {R : Type u} [CommRing R] (g : ℤ × ℤ) {c : R} (hc : IsUnit c) :
    IsUnit (AddMonoidAlgebra.single g c) := by
  refine ⟨⟨AddMonoidAlgebra.single g c, AddMonoidAlgebra.single (-g) ↑hc.unit⁻¹, ?_, ?_⟩, rfl⟩
  · rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, IsUnit.mul_val_inv]; rfl
  · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, IsUnit.val_inv_mul]; rfl

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
  (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {y : K} (hy : y ∈ Q.piece (0, 1))

noncomputable def chartProductElement : Q.bigradedAlgebra := (Q.generator h₁ * Q.generator h₂) * (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) * Q.generator hy

noncomputable abbrev LocalizedChartRing : Type u := Localization.Away (toChartRing Q h₁ h₂ (Q.generator hy))

lemma toChartRing_eq_algebraMap : toChartRing Q h₁ h₂ = algebraMap Q.bigradedAlgebra (ChartRing Q h₁ h₂) :=
  (IsScalarTower.algebraMap_eq _ _ _).symm

instance localizedChartRing_isLocalization : IsLocalization.Away (chartProductElement Q h₁ h₂ hy) (LocalizedChartRing Q h₁ h₂ hy) := by
  have h1 : IsLocalization.Away (R := Q.bigradedAlgebra)
      ((Q.generator h₁ * Q.generator h₂ : Q.bigradedAlgebra) * (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁ : Q.bigradedAlgebra)) (ChartRing Q h₁ h₂) := by
    refine IsLocalization.Away.mul_of_associated (R := Q.bigradedAlgebra) (S := Q.Chart h₁ h₂)
      (T := ChartRing Q h₁ h₂) _ _ (Q.chartParameter h₁ h₂) ?_
    unfold BigradedData.chartParameter
    refine associated_mul_unit_right _ _ ?_
    exact isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf _)⟩
  have h2 : IsLocalization.Away (R := ChartRing Q h₁ h₂) (algebraMap Q.bigradedAlgebra (ChartRing Q h₁ h₂) (Q.generator hy))
      (LocalizedChartRing Q h₁ h₂ hy) := by
    rw [← toChartRing_eq_algebraMap]; infer_instance
  exact IsLocalization.Away.mul' (R := Q.bigradedAlgebra) (ChartRing Q h₁ h₂) (LocalizedChartRing Q h₁ h₂ hy) _ _

def chartProduct (m₁ m₂ y : K) : K := m₁ * m₂ * (m₂ * m₁) * y

def chartProductDegree (n n' : ℕ) : ℕ × ℕ := (n + 1, 0) + (0, n' + 1) + ((0 + 1, n') + (n + 1, 0)) + (0, 1)

lemma coe_chartProductElement : (chartProductElement Q h₁ h₂ hy : AddMonoidAlgebra K (ℕ × ℕ)) =
    AddMonoidAlgebra.single (chartProductDegree n n') (chartProduct m₁ m₂ y) := by
  simp only [chartProductElement, Subalgebra.coe_mul, BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_mul_single, chartProductDegree,
    chartProduct]

abbrev LaurentTarget (m₁ m₂ y : K) : Type u := AddMonoidAlgebra (Localization.Away (chartProduct m₁ m₂ y)) (ℤ × ℤ)

noncomputable def laurentEmbedding (ζ : Localization.Away (chartProduct m₁ m₂ y)) : Q.bigradedAlgebra →+* LaurentTarget m₁ m₂ y :=
  (laurentTwist ζ).toRingHom.comp Q.bigradedAlgebra.val.toRingHom

lemma laurentEmbedding_apply (ζ : Localization.Away (chartProduct m₁ m₂ y)) (σ : Q.bigradedAlgebra) :
    laurentEmbedding Q ζ σ = laurentTwist ζ (σ : AddMonoidAlgebra K (ℕ × ℕ)) := rfl

lemma laurentEmbedding_bigradedGenerator (ζ : Localization.Away (chartProduct m₁ m₂ y)) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    laurentEmbedding Q ζ (Q.generator hx) = AddMonoidAlgebra.single (laurentDegree ν)
      (algebraMap K (Localization.Away (chartProduct m₁ m₂ y)) x * ζ ^ (ν.1 + ν.2)) := by
  rw [laurentEmbedding_apply]; exact laurentTwist_single ζ ν x

lemma isUnit_laurentEmbedding_chartProductElement {ζ : Localization.Away (chartProduct m₁ m₂ y)} (hζ : IsUnit ζ) :
    IsUnit (laurentEmbedding Q ζ (chartProductElement Q h₁ h₂ hy)) := by
  rw [laurentEmbedding_apply, coe_chartProductElement, laurentTwist_single]
  exact isUnit_single_of_isUnit _ ((IsLocalization.Away.algebraMap_isUnit _).mul (hζ.pow _))

noncomputable def localizedChartToLaurent {ζ : Localization.Away (chartProduct m₁ m₂ y)} (hζ : IsUnit ζ) :
    LocalizedChartRing Q h₁ h₂ hy →+* LaurentTarget m₁ m₂ y :=
  IsLocalization.Away.lift (chartProductElement Q h₁ h₂ hy) (isUnit_laurentEmbedding_chartProductElement Q h₁ h₂ hy hζ)

lemma localizedChartToLaurent_algebraMap {ζ : Localization.Away (chartProduct m₁ m₂ y)} (hζ : IsUnit ζ) (σ : Q.bigradedAlgebra) :
    localizedChartToLaurent Q h₁ h₂ hy hζ (algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy) σ) = laurentEmbedding Q ζ σ :=
  IsLocalization.Away.lift_eq _ _ _

lemma single_mul_eq_zero_of_coeff {g : ℕ × ℕ} {c : K} {σ : AddMonoidAlgebra K (ℕ × ℕ)}
    (h : ∀ ν, c * σ.coeff ν = 0) : AddMonoidAlgebra.single g c * σ = 0 := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single σ]
  rw [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_eq_zero (fun ν _ => ?_)
  rw [AddMonoidAlgebra.single_mul_single, h ν, AddMonoidAlgebra.single_zero]

lemma localizedChartToLaurent_injective {ζ : Localization.Away (chartProduct m₁ m₂ y)} (hζ : IsUnit ζ) :
    Function.Injective (localizedChartToLaurent Q h₁ h₂ hy hζ) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨σ, t⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (chartProductElement Q h₁ h₂ hy)) z
  have hσ : laurentEmbedding Q ζ σ = 0 := by
    rw [← localizedChartToLaurent_algebraMap Q h₁ h₂ hy hζ, ← IsLocalization.mk'_spec (LocalizedChartRing Q h₁ h₂ hy) σ t, map_mul]
    simp only at hz
    rw [hz, zero_mul]
  rw [laurentEmbedding_apply] at hσ
  have hc := algebraMap_coeff_eq_zero_of_laurentTwist_eq_zero hζ hσ
  have hex : ∀ ν, ∃ m : ℕ, chartProduct m₁ m₂ y ^ m * (σ : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν = 0 := by
    intro ν
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (chartProduct m₁ m₂ y))
      (Localization.Away (chartProduct m₁ m₂ y)) _).1 (hc ν)
    exact ⟨m, hm⟩
  choose mf hmf using hex
  set M := (σ : AddMonoidAlgebra K (ℕ × ℕ)).coeff.support.sup mf
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨chartProductElement Q h₁ h₂ hy ^ M, M, rfl⟩, ?_⟩
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, coe_chartProductElement, AddMonoidAlgebra.single_pow,
    Subalgebra.coe_zero]
  apply single_mul_eq_zero_of_coeff
  intro ν
  by_cases hν : ν ∈ (σ : AddMonoidAlgebra K (ℕ × ℕ)).coeff.support
  · have hle : mf ν ≤ M := Finset.le_sup (f := mf) hν
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hmf ν, mul_zero]
  · rw [Finsupp.notMem_support_iff.1 hν, mul_zero]

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma integralOverIdeal_of_le {I J : Ideal A} (hIJ : I ≤ J) {x : K} (hx : IsIntegralOverIdeal I x) : IsIntegralOverIdeal J x := by
  obtain ⟨n, a, ha, he⟩ := hx
  exact ⟨n, a, fun i => Ideal.pow_right_mono hIJ i (ha i), he⟩

lemma ideal_pow_mul_le_pow (𝔞 IS : Ideal A) (a b p q : ℕ) :
    (𝔞 ^ a * IS ^ b) ^ (p + q) * IS ^ q ≤ 𝔞 ^ (a * (p + q)) :=
  calc (𝔞 ^ a * IS ^ b) ^ (p + q) * IS ^ q ≤ (𝔞 ^ a * IS ^ b) ^ (p + q) := Ideal.mul_le_left
    _ ≤ (𝔞 ^ a) ^ (p + q) := Ideal.pow_right_mono (show 𝔞 ^ a * IS ^ b ≤ 𝔞 ^ a from Ideal.mul_le_left) _
    _ = 𝔞 ^ (a * (p + q)) := (pow_mul _ _ _).symm

lemma integralOverIdeal_of_mem_gradedPiece {𝔞 IS : Ideal A} {a b : ℕ} {Q : BigradedData A K}
    (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    IsIntegralOverIdeal (𝔞 ^ (a * (ν.1 + ν.2))) x := by
  have h : x ∈ (Q.piece ν : Set K) := hx
  rw [hQ.2 ν] at h
  exact integralOverIdeal_of_le (ideal_pow_mul_le_pow 𝔞 IS a b ν.1 ν.2) h

lemma chartProduct_mem (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {y : K} (hy : y ∈ Q.piece (0, 1)) :
    chartProduct m₁ m₂ y ∈ Q.piece (chartProductDegree n n') :=
  Q.mul_mem_piece _ _ _ _ (Q.mul_mem_piece _ _ _ _ (Q.mul_mem_piece _ _ _ _ h₁ h₂) (Q.mul_mem_piece _ _ _ _ (Q.piece_step 0 n' h₂) h₁)) hy

noncomputable def chartDenominator (𝔞 IS : Ideal A) (a b : ℕ) (Q : BigradedData A K) (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {y : K}
    (hy : y ∈ Q.piece (0, 1)) (f : A) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f :=
  ⟨_, mk'_mem_normalizedBlowupChart 𝔞 f (integralOverIdeal_of_mem_gradedPiece hQ (chartProduct_mem Q h₁ h₂ hy))⟩

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (𝔞 : Ideal A) (f s : A) {P : K}

noncomputable def awayToAwayOfDvd (hfP : algebraMap A K f ∣ P) :
    Localization.Away (algebraMap A K f) →+* Localization.Away P :=
  IsLocalization.Away.lift (algebraMap A K f) (g := algebraMap K (Localization.Away P))
    (IsLocalization.Away.isUnit_of_dvd _ hfP)

lemma awayToAwayOfDvd_algebraMap (hfP : algebraMap A K f ∣ P) (w : K) :
    awayToAwayOfDvd f hfP (algebraMap K _ w) = algebraMap K (Localization.Away P) w :=
  IsLocalization.Away.lift_eq _ _ _

lemma awayToAwayOfDvd_mk'_mul (hfP : algebraMap A K f ∣ P) (w : K) (L : ℕ) :
    awayToAwayOfDvd f hfP (IsLocalization.mk' _ w (⟨algebraMap A K f ^ L, L, rfl⟩ : Submonoid.powers _)) *
      algebraMap K (Localization.Away P) (algebraMap A K f) ^ L = algebraMap K _ w := by
  have := congrArg (awayToAwayOfDvd f hfP) (IsLocalization.mk'_spec (Localization.Away (algebraMap A K f)) w
    (⟨algebraMap A K f ^ L, L, rfl⟩ : Submonoid.powers _))
  rw [map_mul, awayToAwayOfDvd_algebraMap, awayToAwayOfDvd_algebraMap, map_pow] at this
  exact this

noncomputable def normalizedChartToAway (hfP : algebraMap A K f ∣ P) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f →+* Localization.Away P :=
  (awayToAwayOfDvd f hfP).comp (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f).val.toRingHom

lemma normalizedChartToAway_apply (hfP : algebraMap A K f ∣ P) (z : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) :
    normalizedChartToAway 𝔞 f hfP z = awayToAwayOfDvd f hfP (z : Localization.Away (algebraMap A K f)) := rfl

lemma normalizedChartToAway_algebraMap (hfP : algebraMap A K f ∣ P) (x : A) :
    normalizedChartToAway 𝔞 f hfP (algebraMap A _ x) = algebraMap K (Localization.Away P) (algebraMap A K x) := by
  rw [normalizedChartToAway_apply, Subalgebra.coe_algebraMap,
    IsScalarTower.algebraMap_apply A K (Localization.Away (algebraMap A K f)) x, awayToAwayOfDvd_algebraMap]

abbrev NormalizedBlowupLocalization (K : Type u) [CommRing K] [Algebra A K] : Type u :=
  Localization.Away (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s)

noncomputable def blowupLocalizationToAway (hfP : algebraMap A K f ∣ P) (hsP : algebraMap A K s ∣ P) :
    NormalizedBlowupLocalization 𝔞 f s K →+* Localization.Away P :=
  IsLocalization.Away.lift (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s) (g := normalizedChartToAway 𝔞 f hfP)
    (by rw [normalizedChartToAway_algebraMap]; exact IsLocalization.Away.isUnit_of_dvd _ hsP)

lemma blowupLocalizationToAway_algebraMap (hfP : algebraMap A K f ∣ P) (hsP : algebraMap A K s ∣ P) (z : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) :
    blowupLocalizationToAway 𝔞 f s hfP hsP (algebraMap _ _ z) = normalizedChartToAway 𝔞 f hfP z :=
  IsLocalization.Away.lift_eq _ _ _

lemma blowupLocalizationToAway_mk' (hfP : algebraMap A K f ∣ P) (hsP : algebraMap A K s ∣ P) (z : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)
    (j : ℕ) :
    blowupLocalizationToAway 𝔞 f s hfP hsP (IsLocalization.mk' _ z
      (⟨algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s ^ j, j, rfl⟩ : Submonoid.powers _)) *
      algebraMap K (Localization.Away P) (algebraMap A K s) ^ j = normalizedChartToAway 𝔞 f hfP z := by
  have := congrArg (blowupLocalizationToAway 𝔞 f s hfP hsP) (IsLocalization.mk'_spec (NormalizedBlowupLocalization 𝔞 f s K) z
    (⟨algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s ^ j, j, rfl⟩ : Submonoid.powers _))
  rw [map_mul, blowupLocalizationToAway_algebraMap, blowupLocalizationToAway_algebraMap, map_pow, normalizedChartToAway_algebraMap] at this
  exact this

variable (dN : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)

abbrev ChartBaseRing : Type u := Localization.Away (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) dN)

variable {L : ℕ} (hdN : (dN : Localization.Away (algebraMap A K f)) =
  IsLocalization.mk' _ P (⟨algebraMap A K f ^ L, L, rfl⟩ : Submonoid.powers _))
include hdN

lemma normalizedChartToAway_chartDenominator_mul (hfP : algebraMap A K f ∣ P) :
    normalizedChartToAway 𝔞 f hfP dN * algebraMap K (Localization.Away P) (algebraMap A K f) ^ L =
      algebraMap K (Localization.Away P) P := by
  rw [normalizedChartToAway_apply, hdN, awayToAwayOfDvd_mk'_mul]

lemma isUnit_normalizedChartToAway_chartDenominator (hfP : algebraMap A K f ∣ P) : IsUnit (normalizedChartToAway 𝔞 f hfP dN) := by
  have h := normalizedChartToAway_chartDenominator_mul 𝔞 f dN hdN hfP
  have hu : IsUnit (normalizedChartToAway 𝔞 f hfP dN * algebraMap K (Localization.Away P) (algebraMap A K f) ^ L) := by
    rw [h]; exact IsLocalization.Away.algebraMap_isUnit P
  exact isUnit_of_mul_isUnit_left hu

omit hdN in
noncomputable def chartBaseRingToAway (hfP : algebraMap A K f ∣ P) (hsP : algebraMap A K s ∣ P)
    (hdu : IsUnit (normalizedChartToAway 𝔞 f hfP dN)) : ChartBaseRing 𝔞 f s dN →+* Localization.Away P :=
  IsLocalization.Away.lift (algebraMap _ (NormalizedBlowupLocalization 𝔞 f s K) dN) (g := blowupLocalizationToAway 𝔞 f s hfP hsP)
    (by rw [blowupLocalizationToAway_algebraMap]; exact hdu)

end

section
lemma away_away_lift_injective {R S₁ S₂ T : Type u} [CommRing R] [CommRing S₁] [CommRing S₂] [CommRing T]
    [Algebra R S₁] [Algebra S₁ S₂] (s d : R) [IsLocalization.Away s S₁]
    [IsLocalization.Away (algebraMap R S₁ d) S₂] (g : R →+* T) (hs : IsUnit (g s))
    (hd : IsUnit (IsLocalization.Away.lift s (S := S₁) hs (algebraMap R S₁ d)))
    (hker : ∀ z, g z = 0 → ∃ M : ℕ, d ^ M * z = 0) :
    Function.Injective (IsLocalization.Away.lift (algebraMap R S₁ d) (S := S₂) hd) := by
  refine (injective_iff_map_eq_zero _).2 (fun e he => ?_)
  obtain ⟨e₁, t, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap R S₁ d)) e
  have h1 : IsLocalization.Away.lift s (S := S₁) hs e₁ = 0 := by
    have := congrArg (IsLocalization.Away.lift (algebraMap R S₁ d) (S := S₂) hd)
      (IsLocalization.mk'_spec S₂ e₁ t)
    rw [map_mul, he, zero_mul, IsLocalization.Away.lift_eq] at this
    exact this.symm
  obtain ⟨z, t', rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) e₁
  have h2 : g z = 0 := by
    have := congrArg (IsLocalization.Away.lift s (S := S₁) hs) (IsLocalization.mk'_spec S₁ z t')
    rw [map_mul, h1, zero_mul, IsLocalization.Away.lift_eq] at this
    exact this.symm
  obtain ⟨M, hM⟩ := hker z h2
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨(algebraMap R S₁ d) ^ M, M, rfl⟩, ?_⟩
  change (algebraMap R S₁ d) ^ M * IsLocalization.mk' S₁ z t' = 0
  rw [← map_pow, IsLocalization.mul_mk'_eq_mk'_of_mul, hM, IsLocalization.mk'_zero]
end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (𝔞 : Ideal A) (f s : A) {P : K}
  (hfP : algebraMap A K f ∣ P) (hsP : algebraMap A K s ∣ P) (dN : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)
  (hdu : IsUnit (normalizedChartToAway 𝔞 f hfP dN))

lemma chartBaseRingToAway_algebraMap (e : NormalizedBlowupLocalization 𝔞 f s K) :
    chartBaseRingToAway 𝔞 f s dN hfP hsP hdu (algebraMap _ _ e) = blowupLocalizationToAway 𝔞 f s hfP hsP e :=
  IsLocalization.Away.lift_eq _ _ _

lemma eq_zero_of_normalizedChartToAway_eq_zero {L : ℕ} (hdN : (dN : Localization.Away (algebraMap A K f)) =
    IsLocalization.mk' _ P (⟨algebraMap A K f ^ L, L, rfl⟩ : Submonoid.powers _))
    {z : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f} (hz : normalizedChartToAway 𝔞 f hfP z = 0) : ∃ M : ℕ, dN ^ M * z = 0 := by
  obtain ⟨⟨w, t⟩, hzw⟩ := IsLocalization.mk'_surjective (Submonoid.powers (algebraMap A K f))
    (z : Localization.Away (algebraMap A K f))
  simp only at hzw
  have h1 := congrArg (awayToAwayOfDvd f hfP)
    (IsLocalization.mk'_spec (Localization.Away (algebraMap A K f)) w t)
  rw [hzw, map_mul, awayToAwayOfDvd_algebraMap, awayToAwayOfDvd_algebraMap, ← normalizedChartToAway_apply, hz, zero_mul] at h1
  obtain ⟨⟨_, M, rfl⟩, hM⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers P)
    (Localization.Away P) w).1 h1.symm
  refine ⟨M, Subtype.ext ?_⟩
  have hspec := IsLocalization.mk'_spec (Localization.Away (algebraMap A K f)) w t
  rw [hzw] at hspec
  have hP := IsLocalization.mk'_spec (Localization.Away (algebraMap A K f)) P
    (⟨algebraMap A K f ^ L, L, rfl⟩ : Submonoid.powers _)
  rw [← hdN] at hP
  have ht : IsUnit (algebraMap K (Localization.Away (algebraMap A K f)) (t : K)) :=
    IsLocalization.map_units _ t
  have hf : IsUnit (algebraMap K (Localization.Away (algebraMap A K f)) (algebraMap A K f ^ L)) :=
    IsLocalization.map_units _ (⟨algebraMap A K f ^ L, L, rfl⟩ : Submonoid.powers _)
  have key : ((dN : Localization.Away (algebraMap A K f)) ^ M * z) *
      (algebraMap K _ (algebraMap A K f ^ L) ^ M * algebraMap K _ (t : K)) = 0 := by
    have e0 : algebraMap K (Localization.Away (algebraMap A K f)) (P ^ M * w) = 0 := by
      simp only at hM; rw [hM, map_zero]
    rw [map_mul, map_pow, ← hP, ← hspec] at e0
    rw [← e0]; ring
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, Subalgebra.coe_zero]
  exact ((hf.pow M).mul ht).mul_left_eq_zero.1 key

lemma chartBaseRingToAway_injective {L : ℕ} (hdN : (dN : Localization.Away (algebraMap A K f)) =
    IsLocalization.mk' _ P (⟨algebraMap A K f ^ L, L, rfl⟩ : Submonoid.powers _)) :
    Function.Injective (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) := by
  exact away_away_lift_injective (S₁ := NormalizedBlowupLocalization 𝔞 f s K) (S₂ := ChartBaseRing 𝔞 f s dN) _ dN (normalizedChartToAway 𝔞 f hfP) _ _
    (fun z hz => eq_zero_of_normalizedChartToAway_eq_zero 𝔞 f hfP dN hdN hz)

noncomputable def chartBaseElementOfFraction (w : K) (L' j : ℕ)
    (hw : IsLocalization.mk' (Localization.Away (algebraMap A K f)) w
      (⟨algebraMap A K f ^ L', L', rfl⟩ : Submonoid.powers _) ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) :
    ChartBaseRing 𝔞 f s dN :=
  algebraMap (NormalizedBlowupLocalization 𝔞 f s K) _ (IsLocalization.mk' _ (⟨_, hw⟩ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)
    (⟨algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s ^ j, j, rfl⟩ : Submonoid.powers _))

lemma chartBaseRingToAway_chartBaseElementOfFraction (w : K) (L' j : ℕ)
    (hw : IsLocalization.mk' (Localization.Away (algebraMap A K f)) w
      (⟨algebraMap A K f ^ L', L', rfl⟩ : Submonoid.powers _) ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) :
    chartBaseRingToAway 𝔞 f s dN hfP hsP hdu (chartBaseElementOfFraction 𝔞 f s dN w L' j hw) *
      algebraMap K (Localization.Away P) (algebraMap A K s) ^ j *
      algebraMap K (Localization.Away P) (algebraMap A K f) ^ L' = algebraMap K _ w := by
  rw [chartBaseElementOfFraction, chartBaseRingToAway_algebraMap, blowupLocalizationToAway_mk', normalizedChartToAway_apply]
  exact awayToAwayOfDvd_mk'_mul f hfP w L'

end

section
lemma eq_mul_inv_pow_of_mul_pow {R : Type u} [CommRing R] (U V : Rˣ) (X Y : R) (a b m : ℕ)
    (h : X * (V : R) ^ (b * m) * (U : R) ^ (a * m) = Y) :
    X = Y * ((U⁻¹ ^ a * V⁻¹ ^ b : Rˣ) : R) ^ m := by
  have e1 : (U : R) ^ (a * m) * ((U⁻¹ : Rˣ) : R) ^ (a * m) = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have e2 : (V : R) ^ (b * m) * ((V⁻¹ : Rˣ) : R) ^ (b * m) = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [← h, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  calc X = X * ((V : R) ^ (b * m) * ((V⁻¹ : Rˣ) : R) ^ (b * m)) *
        ((U : R) ^ (a * m) * ((U⁻¹ : Rˣ) : R) ^ (a * m)) := by rw [e1, e2]; ring
    _ = _ := by ring

lemma isUnit_algebraMap_mk'_of_isUnit {R S₁ S₂ : Type u} [CommRing R] [CommRing S₁] [CommRing S₂] [Algebra R S₁]
    [Algebra S₁ S₂] (M : Submonoid R) [IsLocalization M S₁] (x : R) (t : M)
    (hx : IsUnit (algebraMap S₁ S₂ (algebraMap R S₁ x))) :
    IsUnit (algebraMap S₁ S₂ (IsLocalization.mk' S₁ x t)) := by
  have := congrArg (algebraMap S₁ S₂) (IsLocalization.mk'_spec S₁ x t)
  rw [map_mul] at this
  rw [← this] at hx
  exact isUnit_of_mul_isUnit_left hx
end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma algebraMap_dvd_chartProduct_left {a b : ℕ} (ha : 1 ≤ a) (m₁ m₂ : K) (f s : A) :
    algebraMap A K f ∣ chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))) := by
  unfold chartProduct
  apply Dvd.dvd.mul_left
  rw [map_mul, map_pow]
  exact Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _

lemma algebraMap_dvd_chartProduct_right {a b : ℕ} (m₁ m₂ : K) (f s : A) :
    algebraMap A K s ∣ chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))) := by
  unfold chartProduct
  apply Dvd.dvd.mul_left
  rw [map_mul, map_pow, map_pow]
  exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _

noncomputable def awayUnitOfDvd {P x : K} (h : x ∣ P) : (Localization.Away P)ˣ :=
  (IsLocalization.Away.isUnit_of_dvd _ h).unit

lemma coe_awayUnitOfDvd {P x : K} (h : x ∣ P) : (awayUnitOfDvd h : Localization.Away P) = algebraMap K _ x := rfl

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {𝔞 IS : Ideal A} {a b : ℕ}
  {Q : BigradedData A K} {n n' : ℕ} {m₁ m₂ : K} {f s : A}

noncomputable def chartUnit (a b : ℕ) (ha : 1 ≤ a) (m₁ m₂ : K) (f s : A) :
    (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))ˣ :=
  (awayUnitOfDvd (algebraMap_dvd_chartProduct_left (b := b) ha m₁ m₂ f s))⁻¹ ^ a * (awayUnitOfDvd (algebraMap_dvd_chartProduct_right (a := a) (b := b) m₁ m₂ f s))⁻¹ ^ b

noncomputable def localizedChartEmbedding (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    LocalizedChartRing Q h₁ h₂ hy →+* LaurentTarget m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))) :=
  localizedChartToLaurent Q h₁ h₂ hy (chartUnit a b ha m₁ m₂ f s).isUnit

noncomputable def chartBaseToAway (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a) (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    ChartBaseRing 𝔞 f s (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ hy f) →+*
      Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))) :=
  chartBaseRingToAway 𝔞 f s (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ hy f) (algebraMap_dvd_chartProduct_left ha m₁ m₂ f s) (algebraMap_dvd_chartProduct_right m₁ m₂ f s)
    (isUnit_normalizedChartToAway_chartDenominator (hdN := rfl) (hfP := algebraMap_dvd_chartProduct_left ha m₁ m₂ f s))

lemma chartBaseToAway_injective (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a) (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    Function.Injective (chartBaseToAway hQ h₁ h₂ ha hy) :=
  chartBaseRingToAway_injective (hdN := rfl) ..

noncomputable def chartBaseElement (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1))
    {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) : ChartBaseRing 𝔞 f s (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ hy f) :=
  chartBaseElementOfFraction 𝔞 f s _ x (a * (ν.1 + ν.2)) (b * (ν.1 + ν.2)) (mk'_mem_normalizedBlowupChart 𝔞 f (integralOverIdeal_of_mem_gradedPiece hQ hx))

lemma chartBaseToAway_chartBaseElement (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a) (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1))
    {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    chartBaseToAway hQ h₁ h₂ ha hy (chartBaseElement hQ h₁ h₂ hy hx) =
      algebraMap K _ x * ((↑(chartUnit a b ha m₁ m₂ f s) : Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))) ^ (ν.1 + ν.2) :=
  eq_mul_inv_pow_of_mul_pow _ _ _ _ a b _ (chartBaseRingToAway_chartBaseElementOfFraction ..)

noncomputable def laurentBaseEmbedding (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a) (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    AddMonoidAlgebra (ChartBaseRing 𝔞 f s (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ hy f)) (ℤ × ℤ) →+*
      LaurentTarget m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))) :=
  AddMonoidAlgebra.mapRingHom (ℤ × ℤ) (chartBaseToAway hQ h₁ h₂ ha hy)

private noncomputable abbrev localizedChartImage (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    Subring (LaurentTarget m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))) :=
  RingHom.range (R := LocalizedChartRing Q h₁ h₂ hy)
    (S := LaurentTarget m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))))
    (localizedChartEmbedding h₁ h₂ ha hy)

private noncomputable abbrev laurentBaseImage (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS)
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    Subring (LaurentTarget m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))) :=
  RingHom.range
    (R := AddMonoidAlgebra (ChartBaseRing 𝔞 f s (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ hy f)) (ℤ × ℤ))
    (S := LaurentTarget m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))))
    (laurentBaseEmbedding hQ h₁ h₂ ha hy)

lemma laurentBaseEmbedding_single (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a) (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1))
    (g : ℤ × ℤ) (e : ChartBaseRing 𝔞 f s (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ hy f)) :
    laurentBaseEmbedding hQ h₁ h₂ ha hy (AddMonoidAlgebra.single g e) =
      AddMonoidAlgebra.single g (chartBaseToAway hQ h₁ h₂ ha hy e) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

lemma laurentBaseEmbedding_injective (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a) (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    Function.Injective (laurentBaseEmbedding hQ h₁ h₂ ha hy) := by
  intro p q hpq
  apply AddMonoidAlgebra.coeff_injective
  ext g
  have := congrArg (fun r => AddMonoidAlgebra.coeff r g) hpq
  simp only [laurentBaseEmbedding, AddMonoidAlgebra.coeff_mapRingHom] at this
  exact chartBaseToAway_injective hQ h₁ h₂ ha hy this

lemma laurentTwist_mem_range_laurentBaseEmbedding (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a) (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1))
    {p : AddMonoidAlgebra K (ℕ × ℕ)} (hp : p ∈ Q.bigradedAlgebra) :
    laurentTwist (↑(chartUnit a b ha m₁ m₂ f s) : Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))))) p ∈ (laurentBaseImage hQ h₁ h₂ ha hy) := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨ν, x, hx, rfl⟩ := hp
    refine ⟨AddMonoidAlgebra.single (laurentDegree ν) (chartBaseElement hQ h₁ h₂ hy hx), ?_⟩
    rw [laurentBaseEmbedding_single, chartBaseToAway_chartBaseElement, bigradedMonomial, laurentTwist_single]
  | algebraMap r =>
    refine ⟨AddMonoidAlgebra.single 0 (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) _
      (algebraMap _ (NormalizedBlowupLocalization 𝔞 f s K) (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) r))), ?_⟩
    rw [laurentBaseEmbedding_single, chartBaseToAway, chartBaseRingToAway_algebraMap, blowupLocalizationToAway_algebraMap, normalizedChartToAway_algebraMap,
      AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, laurentTwist_single]
    simp [laurentDegree]
    rfl
  | add x y _ _ hx' hy' => rw [map_add (laurentTwist _) x y]; exact Subring.add_mem _ hx' hy'
  | mul x y _ _ hx' hy' => rw [map_mul (laurentTwist _) x y]; exact Subring.mul_mem _ hx' hy'
end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {𝔞 IS : Ideal A} {a b : ℕ}
  {Q : BigradedData A K} {n n' : ℕ} {m₁ m₂ : K} {f s : A}

lemma algebraMap_localizedChartRing_eq_comp (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {y : K} (hy : y ∈ Q.piece (0, 1))
    (σ : Q.bigradedAlgebra) : algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy) σ =
      algebraMap (ChartRing Q h₁ h₂) (LocalizedChartRing Q h₁ h₂ hy) (algebraMap (Q.Chart h₁ h₂) (ChartRing Q h₁ h₂)
        (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) σ)) := by
  rw [IsScalarTower.algebraMap_apply Q.bigradedAlgebra (ChartRing Q h₁ h₂) (LocalizedChartRing Q h₁ h₂ hy),
    IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart h₁ h₂) (ChartRing Q h₁ h₂)]

lemma chartCoordinate_mul_eq (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    Q.chartParameter h₁ h₂ * algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) =
      algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) := by
  unfold BigradedData.chartParameter
  rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, mul_one]

noncomputable def chartVariable (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {y : K}
    (hy : y ∈ Q.piece (0, 1)) : LocalizedChartRing Q h₁ h₂ hy :=
  algebraMap (ChartRing Q h₁ h₂) _ (algebraMap (Q.Chart h₁ h₂) (ChartRing Q h₁ h₂) (Q.chartParameter h₁ h₂))

lemma chartVariable_mul (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {y : K}
    (hy : y ∈ Q.piece (0, 1)) :
    chartVariable h₁ h₂ hy * algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy) (Q.generator h₁ * Q.generator h₂) =
      algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) := by
  rw [algebraMap_localizedChartRing_eq_comp, algebraMap_localizedChartRing_eq_comp, chartVariable, ← map_mul, ← map_mul, chartCoordinate_mul_eq]

lemma isUnit_chartVariable (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {y : K}
    (hy : y ∈ Q.piece (0, 1)) : IsUnit (chartVariable h₁ h₂ hy) :=
  (IsLocalization.Away.algebraMap_isUnit (Q.chartParameter h₁ h₂)).map _

lemma localizedChartEmbedding_chartVariable (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    localizedChartEmbedding h₁ h₂ ha hy (chartVariable h₁ h₂ hy) = AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) 1 := by
  have h := congrArg (localizedChartEmbedding h₁ h₂ ha hy) (chartVariable_mul h₁ h₂ hy)
  rw [map_mul (localizedChartEmbedding h₁ h₂ ha hy), localizedChartEmbedding, localizedChartToLaurent_algebraMap, localizedChartToLaurent_algebraMap, map_mul (laurentEmbedding Q _),
    map_mul (laurentEmbedding Q _)] at h
  simp only [laurentEmbedding_bigradedGenerator] at h
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single] at h
  have hu : IsUnit (algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))
      m₁ * ((↑(chartUnit a b ha m₁ m₂ f s) : Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))) ^ (n + 1 + 0) *
      (algebraMap K _ m₂ * ((↑(chartUnit a b ha m₁ m₂ f s) : Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))) ^ (0 + (n' + 1)))) := by
    have hP : ∀ x : K, x ∣ chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))) →
        IsUnit (algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))))) x) :=
      fun x hx => IsLocalization.Away.isUnit_of_dvd _ hx
    have h1 := hP m₁ (by unfold chartProduct; exact ⟨m₂ * (m₂ * m₁) * algebraMap A K (f ^ a * s ^ (b + 1)), by ring⟩)
    have h2 := hP m₂ (by unfold chartProduct; exact ⟨m₁ * (m₂ * m₁) * algebraMap A K (f ^ a * s ^ (b + 1)), by ring⟩)
    exact (h1.mul ((chartUnit a b ha m₁ m₂ f s).isUnit.pow _)).mul (h2.mul ((chartUnit a b ha m₁ m₂ f s).isUnit.pow _))
  refine (isUnit_single_of_isUnit (laurentDegree (n + 1, 0) + laurentDegree (0, n' + 1)) hu).mul_right_cancel ?_
  rw [localizedChartEmbedding, h, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  · simp only [laurentDegree, Prod.mk_add_mk, Prod.mk.injEq]; push_cast; constructor <;> ring
  · ring
end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {𝔞 IS : Ideal A} {a b : ℕ}
  {Q : BigradedData A K} {n n' : ℕ} {m₁ m₂ : K} {f s : A}

lemma integralOverIdeal_of_mem_ideal {I : Ideal A} {x : A} (hx : x ∈ I) : IsIntegralOverIdeal I (algebraMap A K x) := by
  refine ⟨0, fun i => if i = 1 then -x else 0, fun i => ?_, ?_⟩
  · by_cases h : i = 1
    · subst h; simpa using I.neg_mem hx
    · simp only [h, if_false]; exact Submodule.zero_mem _
  · simp

lemma algebraMap_pow_mul_pow_mem_gradedPiece (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (hf : f ∈ 𝔞) (hs : s ∈ IS) :
    algebraMap A K (f ^ a * s ^ b) ∈ Q.piece (1, 0) := by
  have h : (algebraMap A K (f ^ a * s ^ b)) ∈ (Q.piece (1, 0) : Set K) := by
    rw [hQ.2 (1, 0), Set.mem_ofPred_eq]
    apply integralOverIdeal_of_mem_ideal
    simp only [pow_zero, mul_one, add_zero, pow_one]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hf a) (Ideal.pow_mem_pow hs b)
  exact h

lemma algebraMap_mul_chartUnit_eq_one (ha : 1 ≤ a) :
    algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))
      (algebraMap A K (f ^ a * s ^ b)) *
      ((↑(chartUnit a b ha m₁ m₂ f s) : Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))) = 1 := by
  have e : algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))
      (algebraMap A K (f ^ a * s ^ b)) =
      (((awayUnitOfDvd (algebraMap_dvd_chartProduct_left (b := b) ha m₁ m₂ f s)) ^ a *
        (awayUnitOfDvd (algebraMap_dvd_chartProduct_right (a := a) (b := b) m₁ m₂ f s)) ^ b : (Localization.Away _)ˣ) :
          Localization.Away _) := by
    have k : algebraMap A K (f ^ a * s ^ b) = algebraMap A K f ^ a * algebraMap A K s ^ b := by
      rw [map_mul, map_pow, map_pow]
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, coe_awayUnitOfDvd, coe_awayUnitOfDvd, k,
      map_mul (algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))),
      map_pow (algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))),
      map_pow (algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))))))]
  rw [e, chartUnit, ← Units.val_mul, mul_mul_mul_comm, ← mul_pow, ← mul_pow, mul_inv_cancel, mul_inv_cancel,
    one_pow, one_pow, one_mul, Units.val_one]

lemma localizedChartEmbedding_algebraMap (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) (x : A) :
    localizedChartEmbedding h₁ h₂ ha hy (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra x)) =
      AddMonoidAlgebra.single 0 (algebraMap K _ (algebraMap A K x)) := by
  rw [localizedChartEmbedding, localizedChartToLaurent_algebraMap, laurentEmbedding_apply, Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply, laurentTwist_single]
  simp [laurentDegree]
  rfl

lemma localizedChartEmbedding_firstGenerator (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (hf : f ∈ 𝔞) (hs : s ∈ IS)
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    localizedChartEmbedding h₁ h₂ ha hy (algebraMap Q.bigradedAlgebra _ (Q.generator (algebraMap_pow_mul_pow_mem_gradedPiece hQ hf hs))) =
      AddMonoidAlgebra.single ((0, 1) : ℤ × ℤ) 1 := by
  rw [localizedChartEmbedding, localizedChartToLaurent_algebraMap, laurentEmbedding_bigradedGenerator]
  have e : laurentDegree (1, 0) = ((0, 1) : ℤ × ℤ) := by simp [laurentDegree]
  rw [e, show ((1, 0) : ℕ × ℕ).1 + ((1, 0) : ℕ × ℕ).2 = 1 from rfl, pow_one]
  exact congrArg _ (algebraMap_mul_chartUnit_eq_one ha)

lemma localizedChartEmbedding_degreeOneElem (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    localizedChartEmbedding h₁ h₂ ha hy (algebraMap Q.bigradedAlgebra _ (Q.generator hy)) =
      AddMonoidAlgebra.single ((-1, 1) : ℤ × ℤ) (algebraMap K _ (algebraMap A K s)) := by
  rw [localizedChartEmbedding, localizedChartToLaurent_algebraMap, laurentEmbedding_bigradedGenerator]
  have e : laurentDegree (0, 1) = ((-1, 1) : ℤ × ℤ) := by simp [laurentDegree]
  rw [e, show ((0, 1) : ℕ × ℕ).1 + ((0, 1) : ℕ × ℕ).2 = 1 from rfl, pow_one]
  congr 1
  have k : algebraMap A K (f ^ a * s ^ (b + 1)) = algebraMap A K (f ^ a * s ^ b) * algebraMap A K s := by
    rw [← map_mul, pow_succ, mul_assoc]
  calc _ = algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))
        (algebraMap A K (f ^ a * s ^ b) * algebraMap A K s) * (↑(chartUnit a b ha m₁ m₂ f s) : Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))))) :=
        congrArg (fun t => algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))
          t * (↑(chartUnit a b ha m₁ m₂ f s) : Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))) k
    _ = _ := by
      rw [map_mul (algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))),
        mul_comm _ (algebraMap K _ (algebraMap A K s)), mul_assoc, algebraMap_mul_chartUnit_eq_one ha, mul_one]

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {𝔞 IS : Ideal A} {a b : ℕ}
  {Q : BigradedData A K} {n n' : ℕ} {m₁ m₂ : K} {f s : A}

lemma units_zpow_single {R : Type u} [CommRing R] (W : (AddMonoidAlgebra R (ℤ × ℤ))ˣ) (e : ℤ × ℤ)
    (hW : (W : AddMonoidAlgebra R (ℤ × ℤ)) = AddMonoidAlgebra.single e 1) (p : ℤ) :
    ((W ^ p : (AddMonoidAlgebra R (ℤ × ℤ))ˣ) : AddMonoidAlgebra R (ℤ × ℤ)) =
      AddMonoidAlgebra.single (p • e) 1 := by
  have hinv : ((W⁻¹ : (AddMonoidAlgebra R (ℤ × ℤ))ˣ) : AddMonoidAlgebra R (ℤ × ℤ)) =
      AddMonoidAlgebra.single (-e) 1 := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hW, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl
  induction p using Int.induction_on with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih, hW, AddMonoidAlgebra.single_mul_single, add_smul, one_smul,
      one_mul]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hinv, AddMonoidAlgebra.single_mul_single, sub_smul, one_smul,
      one_mul, sub_eq_add_neg]

lemma chartVariable_mul_bigradedGenerator (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (hf : f ∈ 𝔞) (hs : s ∈ IS)
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    chartVariable h₁ h₂ hy * algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy) (Q.generator hy) =
      algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy) (algebraMap A Q.bigradedAlgebra s) *
        algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy) (Q.generator (algebraMap_pow_mul_pow_mem_gradedPiece hQ hf hs)) := by
  apply localizedChartToLaurent_injective Q h₁ h₂ hy (chartUnit a b ha m₁ m₂ f s).isUnit
  change localizedChartEmbedding h₁ h₂ ha hy _ = localizedChartEmbedding h₁ h₂ ha hy _
  rw [map_mul (localizedChartEmbedding h₁ h₂ ha hy), map_mul (localizedChartEmbedding h₁ h₂ ha hy), localizedChartEmbedding_chartVariable, localizedChartEmbedding_degreeOneElem, localizedChartEmbedding_algebraMap,
    localizedChartEmbedding_firstGenerator hQ hf hs, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul,
    mul_one]
  congr 1

lemma isUnit_algebraMap_bigradedGenerator_degree_one (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {y : K} (hy : y ∈ Q.piece (0, 1)) :
    IsUnit (algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy) (Q.generator hy)) := by
  rw [algebraMap_localizedChartRing_eq_comp]
  show IsUnit (algebraMap (ChartRing Q h₁ h₂) (LocalizedChartRing Q h₁ h₂ hy) (toChartRing Q h₁ h₂ (Q.generator hy)))
  exact IsLocalization.Away.algebraMap_isUnit _

lemma isUnit_algebraMap_base_and_homogeneous (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (hf : f ∈ 𝔞) (hs : s ∈ IS)
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    IsUnit (algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy) (algebraMap A Q.bigradedAlgebra s)) ∧
      IsUnit (algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy) (Q.generator (algebraMap_pow_mul_pow_mem_gradedPiece hQ hf hs))) := by
  have h := (isUnit_chartVariable h₁ h₂ hy).mul (isUnit_algebraMap_bigradedGenerator_degree_one h₁ h₂ hy)
  rw [chartVariable_mul_bigradedGenerator hQ hf hs h₁ h₂ ha hy] at h
  exact IsUnit.mul_iff.1 h

lemma single_one_mem_range_localizedChartEmbedding (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (hf : f ∈ 𝔞) (hs : s ∈ IS)
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) (g : ℤ × ℤ) :
    (AddMonoidAlgebra.single g (1 : Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))))) : LaurentTarget m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))) ∈ (localizedChartImage h₁ h₂ ha hy) := by
  set Tu := (isUnit_chartVariable h₁ h₂ hy).unit
  set Xu := (isUnit_algebraMap_base_and_homogeneous hQ hf hs h₁ h₂ ha hy).2.unit
  have hT : ((Units.map (localizedChartEmbedding h₁ h₂ ha hy).toMonoidHom Tu : (LaurentTarget m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))))ˣ) :
      LaurentTarget m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))) =
      AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) 1 := by
    rw [Units.coe_map, IsUnit.unit_spec]; exact localizedChartEmbedding_chartVariable h₁ h₂ ha hy
  have hX : ((Units.map (localizedChartEmbedding h₁ h₂ ha hy).toMonoidHom Xu : (LaurentTarget m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))))ˣ) :
      LaurentTarget m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))) =
      AddMonoidAlgebra.single ((0, 1) : ℤ × ℤ) 1 := by
    rw [Units.coe_map, IsUnit.unit_spec]; exact localizedChartEmbedding_firstGenerator hQ hf hs h₁ h₂ ha hy
  refine ⟨((Tu ^ g.1 * Xu ^ g.2 : (LocalizedChartRing Q h₁ h₂ hy)ˣ) : LocalizedChartRing Q h₁ h₂ hy), ?_⟩
  have key : ∀ (U : (LocalizedChartRing Q h₁ h₂ hy)ˣ) (p : ℤ), localizedChartEmbedding h₁ h₂ ha hy ((U ^ p : (LocalizedChartRing Q h₁ h₂ hy)ˣ) : LocalizedChartRing Q h₁ h₂ hy) =
      (((Units.map (localizedChartEmbedding h₁ h₂ ha hy).toMonoidHom U) ^ p : (LaurentTarget m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))))ˣ) :
        LaurentTarget m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))) := by
    intro U p; rw [← map_zpow, Units.coe_map]; rfl
  rw [Units.val_mul, map_mul (localizedChartEmbedding h₁ h₂ ha hy), key, key,
    units_zpow_single _ _ hT, units_zpow_single _ _ hX, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  ext <;> simp

end

section
lemma mem_subring_of_away_away {R S₁ S₂ : Type u} [CommRing R] [CommRing S₁] [CommRing S₂] [Algebra R S₁]
    [Algebra S₁ S₂] (s d : R) [IsLocalization.Away s S₁] [IsLocalization.Away (algebraMap R S₁ d) S₂]
    (S' : Subring S₂) (h0 : ∀ r, algebraMap S₁ S₂ (algebraMap R S₁ r) ∈ S')
    (hs : ∃ u ∈ S', u * algebraMap S₁ S₂ (algebraMap R S₁ s) = 1)
    (hd : ∃ j : ℕ, algebraMap S₁ S₂ (algebraMap R S₁ s) ^ j *
      IsLocalization.Away.invSelf (algebraMap R S₁ d) ∈ S')
    (e : S₂) : e ∈ S' := by
  obtain ⟨us, hus, hus1⟩ := hs
  obtain ⟨j, hu⟩ := hd
  set u := algebraMap S₁ S₂ (algebraMap R S₁ s) ^ j * IsLocalization.Away.invSelf (algebraMap R S₁ d) with hudef
  have huj : u * algebraMap S₁ S₂ (algebraMap R S₁ d) = algebraMap S₁ S₂ (algebraMap R S₁ s) ^ j := by
    rw [hudef, mul_assoc, mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, mul_one]
  have hdinv : u * us ^ j * algebraMap S₁ S₂ (algebraMap R S₁ d) = 1 := by
    rw [mul_right_comm, huj, ← mul_pow, mul_comm, hus1, one_pow]
  obtain ⟨e₁, t, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap R S₁ d)) e
  obtain ⟨k, hk⟩ := t.2
  have he : IsLocalization.mk' S₂ e₁ t = algebraMap S₁ S₂ e₁ * (u * us ^ j) ^ k := by
    have hsp := IsLocalization.mk'_spec S₂ e₁ t
    rw [← hk, map_pow] at hsp
    calc _ = IsLocalization.mk' S₂ e₁ t * (u * us ^ j * algebraMap S₁ S₂ (algebraMap R S₁ d)) ^ k := by
          rw [hdinv, one_pow, mul_one]
      _ = _ := by rw [← hsp]; ring
  obtain ⟨z, t', rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) e₁
  obtain ⟨k', hk'⟩ := t'.2
  have he₁ : algebraMap S₁ S₂ (IsLocalization.mk' S₁ z t') =
      algebraMap S₁ S₂ (algebraMap R S₁ z) * us ^ k' := by
    have hsp := congrArg (algebraMap S₁ S₂) (IsLocalization.mk'_spec S₁ z t')
    rw [← hk', map_mul, map_pow, map_pow] at hsp
    calc _ = algebraMap S₁ S₂ (IsLocalization.mk' S₁ z t') *
          (us * algebraMap S₁ S₂ (algebraMap R S₁ s)) ^ k' := by rw [hus1, one_pow, mul_one]
      _ = _ := by rw [← hsp]; ring
  rw [he, he₁]
  exact S'.mul_mem (S'.mul_mem (h0 z) (S'.pow_mem hus _)) (S'.pow_mem (S'.mul_mem hu (S'.pow_mem hus _)) _)
end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {𝔞 IS : Ideal A} {a b : ℕ}
  {Q : BigradedData A K} {n n' : ℕ} {m₁ m₂ : K} {f s : A}

lemma integralOverIdeal_mul_algebraMap {I J : Ideal A} {x : K} (hx : IsIntegralOverIdeal I x) {t : A} (ht : t ∈ J) :
    IsIntegralOverIdeal (I * J) (algebraMap A K t * x) := by
  obtain ⟨n, a, ha, he⟩ := hx
  refine ⟨n, fun i => a i * t ^ i, fun i => ?_, ?_⟩
  · rw [mul_pow]; exact Ideal.mul_mem_mul (ha i) (Ideal.pow_mem_pow ht i)
  · have key : ∀ i ∈ Finset.range (n + 1),
        algebraMap A K (a (i + 1) * t ^ (i + 1)) * (algebraMap A K t * x) ^ (n - i)
          = algebraMap A K t ^ (n + 1) * (algebraMap A K (a (i + 1)) * x ^ (n - i)) := by
      intro i hi
      have hi' : i + 1 + (n - i) = n + 1 := by have := Finset.mem_range.1 hi; omega
      rw [map_mul, map_pow, mul_pow, ← hi', pow_add]; ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← mul_add, he, mul_zero]

lemma scaled_mem_gradedPiece_of_integralOverIdeal (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (ha : 1 ≤ a) (hf : f ∈ 𝔞) (hs : s ∈ IS) {L : ℕ}
    {w : K} (hw : IsIntegralOverIdeal (𝔞 ^ L) w) :
    algebraMap A K (f ^ ((a - 1) * L) * s ^ (b * L)) * w ∈ Q.piece (L, 0) := by
  have h : algebraMap A K (f ^ ((a - 1) * L) * s ^ (b * L)) * w ∈ (Q.piece (L, 0) : Set K) := by
    rw [hQ.2 (L, 0), Set.mem_ofPred_eq]
    have ht : f ^ ((a - 1) * L) * s ^ (b * L) ∈ 𝔞 ^ ((a - 1) * L) * IS ^ (b * L) :=
      Ideal.mul_mem_mul (Ideal.pow_mem_pow hf _) (Ideal.pow_mem_pow hs _)
    refine integralOverIdeal_of_le ?_ (integralOverIdeal_mul_algebraMap hw ht)
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel, add_zero, pow_zero, mul_one]
    rw [← mul_assoc, ← pow_add, mul_pow, ← pow_mul, ← pow_mul]
    apply le_of_eq; congr 2; ring
  exact h

lemma normalizedChart_image_mem_range (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (hf : f ∈ 𝔞) (hs : s ∈ IS)
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) (r : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) :
    AddMonoidAlgebra.single (0 : ℤ × ℤ) (normalizedChartToAway 𝔞 f (algebraMap_dvd_chartProduct_left ha m₁ m₂ f s) r) ∈ (localizedChartImage h₁ h₂ ha hy) := by
  obtain ⟨L, w, hw, hr⟩ := exists_of_mem_normalizedBlowupChart 𝔞 hf r.2
  have hm := scaled_mem_gradedPiece_of_integralOverIdeal hQ ha hf hs hw
  have hval : algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))
      (algebraMap A K (f ^ ((a - 1) * L) * s ^ (b * L)) * w) *
      ((↑(chartUnit a b ha m₁ m₂ f s) : Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))) ^ (((L, 0) : ℕ × ℕ).1 + ((L, 0) : ℕ × ℕ).2) =
      normalizedChartToAway 𝔞 f (algebraMap_dvd_chartProduct_left ha m₁ m₂ f s) r := by
    have hφ : IsUnit (algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))
        (algebraMap A K f) ^ L) := (IsLocalization.Away.isUnit_of_dvd _ (algebraMap_dvd_chartProduct_left (b := b) ha m₁ m₂ f s)).pow L
    refine hφ.mul_right_cancel ?_
    rw [normalizedChartToAway_apply, hr, awayToAwayOfDvd_mk'_mul]
    have k : algebraMap A K (f ^ ((a - 1) * L) * s ^ (b * L)) * algebraMap A K f ^ L =
        algebraMap A K (f ^ a * s ^ b) ^ L := by
      rw [← map_pow, ← map_mul, ← map_pow]; congr 1
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    dsimp only
    calc _ = (algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))
            (algebraMap A K (f ^ ((a - 1) * L) * s ^ (b * L))) *
          algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))
            (algebraMap A K f) ^ L) * ((↑(chartUnit a b ha m₁ m₂ f s) : Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))) ^ L *
          algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))))) w := by
          rw [map_mul (algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))))))]
          ring
      _ = (algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))
            (algebraMap A K (f ^ a * s ^ b)) * ((↑(chartUnit a b ha m₁ m₂ f s) : Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))))))) ^ L *
          algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1))))) w := by
          rw [← map_pow (algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))),
            ← map_mul (algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))), k,
            map_pow (algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))), mul_pow]
      _ = _ := by rw [algebraMap_mul_chartUnit_eq_one ha, one_pow, one_mul]
  have hX : localizedChartEmbedding h₁ h₂ ha hy (algebraMap Q.bigradedAlgebra _ (Q.generator hm)) = AddMonoidAlgebra.single (laurentDegree (L, 0))
      (algebraMap K (Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))
      (algebraMap A K (f ^ ((a - 1) * L) * s ^ (b * L)) * w) *
      ((↑(chartUnit a b ha m₁ m₂ f s) : Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))) ^ (((L, 0) : ℕ × ℕ).1 + ((L, 0) : ℕ × ℕ).2)) := by
    rw [localizedChartEmbedding, localizedChartToLaurent_algebraMap, laurentEmbedding_bigradedGenerator]
  rw [hval] at hX
  have e : AddMonoidAlgebra.single (0 : ℤ × ℤ) (normalizedChartToAway 𝔞 f (algebraMap_dvd_chartProduct_left ha m₁ m₂ f s) r) =
      localizedChartEmbedding h₁ h₂ ha hy (algebraMap Q.bigradedAlgebra _ (Q.generator hm)) * AddMonoidAlgebra.single (-(laurentDegree (L, 0))) 1 := by
    rw [hX, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
  rw [e]
  exact Subring.mul_mem _ ⟨_, rfl⟩ (single_one_mem_range_localizedChartEmbedding hQ hf hs h₁ h₂ ha hy _)
end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (𝔞 : Ideal A) (f s : A)
  (dN : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)

lemma chartBaseElementOfFraction_spec (w : K) (L' j : ℕ)
    (hw : IsLocalization.mk' (Localization.Away (algebraMap A K f)) w
      (⟨algebraMap A K f ^ L', L', rfl⟩ : Submonoid.powers _) ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) :
    chartBaseElementOfFraction 𝔞 f s dN w L' j hw *
      (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
        (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) (algebraMap A _ s))) ^ j =
      algebraMap (NormalizedBlowupLocalization 𝔞 f s K) _ (algebraMap _ (NormalizedBlowupLocalization 𝔞 f s K) (⟨_, hw⟩ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)) := by
  have h := IsLocalization.mk'_spec (NormalizedBlowupLocalization 𝔞 f s K) (⟨_, hw⟩ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)
      (⟨algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s ^ j, j, rfl⟩ : Submonoid.powers _)
  have e : (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
        (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) (algebraMap A _ s))) ^ j =
      algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
        (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) (algebraMap A _ s ^ j)) := by
    exact (map_pow (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)) _ j).symm.trans
      (congrArg (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN))
        (map_pow (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K)) _ j).symm)
  unfold chartBaseElementOfFraction
  rw [e]
  exact (map_mul (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)) _ _).symm.trans
    (congrArg (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)) h)

lemma isUnit_chartBaseElementOfFraction (w : K) (L' j : ℕ)
    (hw : IsLocalization.mk' (Localization.Away (algebraMap A K f)) w
      (⟨algebraMap A K f ^ L', L', rfl⟩ : Submonoid.powers _) ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)
    (hdw : (⟨_, hw⟩ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) = dN) :
    IsUnit (chartBaseElementOfFraction 𝔞 f s dN w L' j hw) := by
  unfold chartBaseElementOfFraction
  refine isUnit_algebraMap_mk'_of_isUnit (Submonoid.powers _) _ _ ?_
  rw [hdw]
  exact IsLocalization.Away.algebraMap_isUnit (algebraMap _ (NormalizedBlowupLocalization 𝔞 f s K) dN)

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {𝔞 IS : Ideal A} {a b : ℕ}
  {Q : BigradedData A K} {n n' : ℕ} {m₁ m₂ : K} {f s : A}

lemma localizedChartEmbedding_chartProductElement (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a) (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    localizedChartEmbedding h₁ h₂ ha hy (algebraMap Q.bigradedAlgebra _ (chartProductElement Q h₁ h₂ hy)) =
      laurentBaseEmbedding hQ h₁ h₂ ha hy (AddMonoidAlgebra.single (laurentDegree (chartProductDegree n n'))
        (chartBaseElement hQ h₁ h₂ hy (chartProduct_mem Q h₁ h₂ hy))) := by
  rw [laurentBaseEmbedding_single, chartBaseToAway_chartBaseElement, localizedChartEmbedding, localizedChartToLaurent_algebraMap, laurentEmbedding_apply, coe_chartProductElement, laurentTwist_single]

lemma isUnit_chartBaseElement_chartProduct (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    IsUnit (chartBaseElement hQ h₁ h₂ hy (chartProduct_mem Q h₁ h₂ hy)) :=
  isUnit_chartBaseElementOfFraction 𝔞 f s _ _ _ _ _ rfl

lemma chartBaseElement_chartProduct_mul (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    chartBaseElement hQ h₁ h₂ hy (chartProduct_mem Q h₁ h₂ hy) *
      (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ hy f))
        (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) (algebraMap A _ s))) ^
        (b * ((chartProductDegree n n').1 + (chartProductDegree n n').2)) =
      algebraMap (NormalizedBlowupLocalization 𝔞 f s K) _ (algebraMap _ (NormalizedBlowupLocalization 𝔞 f s K) (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ hy f)) :=
  chartBaseElementOfFraction_spec 𝔞 f s _ _ _ _ _

end

section
lemma inv_unique_of_mul_eq_one {R : Type u} [CommRing R] {x y z : R} (h1 : x * y = 1) (h2 : z * y = 1) : x = z := by
  calc x = x * (y * z) := by rw [mul_comm y z, h2, mul_one]
    _ = z := by rw [← mul_assoc, h1, one_mul]
lemma mul_cancel_of_mul_eq_one {R : Type u} [CommRing R] {x y z c : R} (h : c * y = z) (hl : x * y = 1) : z * x = c := by
  rw [← h, mul_assoc, mul_comm y, hl, mul_one]
end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (𝔞 : Ideal A) (f s : A) {P : K}
  (hfP : algebraMap A K f ∣ P) (hsP : algebraMap A K s ∣ P) (dN : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)
  (hdu : IsUnit (normalizedChartToAway 𝔞 f hfP dN))

lemma laurent_subring_contains_of_generators (T : Subring (AddMonoidAlgebra (Localization.Away P) (ℤ × ℤ)))
    (hN : ∀ r : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f, AddMonoidAlgebra.single (0 : ℤ × ℤ) (normalizedChartToAway 𝔞 f hfP r) ∈ T)
    (hs' : ∃ c, AddMonoidAlgebra.single (0 : ℤ × ℤ) c ∈ T ∧
      c * algebraMap K (Localization.Away P) (algebraMap A K s) = 1)
    (hd' : ∃ c, AddMonoidAlgebra.single (0 : ℤ × ℤ) c ∈ T ∧ ∃ j : ℕ,
      c * normalizedChartToAway 𝔞 f hfP dN = algebraMap K (Localization.Away P) (algebraMap A K s) ^ j)
    (e : ChartBaseRing 𝔞 f s dN) :
    AddMonoidAlgebra.single (0 : ℤ × ℤ) (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu e) ∈ T := by
  obtain ⟨cs, hcs, hcs1⟩ := hs'
  obtain ⟨cd, hcd, j, hcdj⟩ := hd'
  have hσ : chartBaseRingToAway 𝔞 f s dN hfP hsP hdu (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
      (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) (algebraMap A _ s))) =
      algebraMap K (Localization.Away P) (algebraMap A K s) := by
    rw [chartBaseRingToAway_algebraMap, blowupLocalizationToAway_algebraMap, normalizedChartToAway_algebraMap]
  have hδ : chartBaseRingToAway 𝔞 f s dN hfP hsP hdu (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
      (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) dN)) = normalizedChartToAway 𝔞 f hfP dN := by
    rw [chartBaseRingToAway_algebraMap, blowupLocalizationToAway_algebraMap]
  refine mem_subring_of_away_away (R := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (S₁ := NormalizedBlowupLocalization 𝔞 f s K) (S₂ := ChartBaseRing 𝔞 f s dN)
    (algebraMap A _ s) dN
    (T.comap (AddMonoidAlgebra.singleZeroRingHom.comp (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu))) ?_ ?_ ?_ e
  · intro r
    show AddMonoidAlgebra.single (0 : ℤ × ℤ) (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu _) ∈ T
    rw [chartBaseRingToAway_algebraMap, blowupLocalizationToAway_algebraMap]
    exact hN r
  · have h1 : algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
        (IsLocalization.mk' (NormalizedBlowupLocalization 𝔞 f s K) (1 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)
          (⟨algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s, Submonoid.mem_powers _⟩ : Submonoid.powers _)) *
        algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
          (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) (algebraMap A _ s)) = 1 := by
      exact (map_mul (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)) _ _).symm.trans
        ((congrArg (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)) (IsLocalization.mk'_spec (NormalizedBlowupLocalization 𝔞 f s K)
          (1 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)
          (⟨algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s, Submonoid.mem_powers _⟩ : Submonoid.powers _))).trans
          ((congrArg (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN))
            (map_one (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K)))).trans (map_one _)))
    refine ⟨_, ?_, h1⟩
    show AddMonoidAlgebra.single (0 : ℤ × ℤ) ((chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) _) ∈ T
    have hu : (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
        (IsLocalization.mk' (NormalizedBlowupLocalization 𝔞 f s K) (1 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)
          (⟨algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s, Submonoid.mem_powers _⟩ : Submonoid.powers _))) * (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
          (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) (algebraMap A _ s))) = 1 :=
      (map_mul (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) _ _).symm.trans ((congrArg (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) h1).trans (map_one _))
    have hu' : (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
        (IsLocalization.mk' (NormalizedBlowupLocalization 𝔞 f s K) (1 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)
          (⟨algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s, Submonoid.mem_powers _⟩ : Submonoid.powers _))) * algebraMap K (Localization.Away P) (algebraMap A K s) = 1 :=
      (congrArg (fun x => (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
        (IsLocalization.mk' (NormalizedBlowupLocalization 𝔞 f s K) (1 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)
          (⟨algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s, Submonoid.mem_powers _⟩ : Submonoid.powers _))) * x) hσ).symm.trans hu
    exact (congrArg (fun x => AddMonoidAlgebra.single (0 : ℤ × ℤ) x ∈ T) (inv_unique_of_mul_eq_one hu' hcs1)).mpr hcs
  · refine ⟨j, ?_⟩
    show AddMonoidAlgebra.single (0 : ℤ × ℤ) ((chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) _) ∈ T
    have h2 : (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) (IsLocalization.Away.invSelf (S := ChartBaseRing 𝔞 f s dN) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) dN)) * (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
        (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) dN)) = 1 :=
      (mul_comm _ _).trans ((map_mul (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) _ _).symm.trans
        ((congrArg (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) (IsLocalization.Away.mul_invSelf _)).trans (map_one _)))
    have hlam : (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) (IsLocalization.Away.invSelf (S := ChartBaseRing 𝔞 f s dN) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) dN)) * normalizedChartToAway 𝔞 f hfP dN = 1 :=
      (congrArg (fun x => (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) (IsLocalization.Away.invSelf (S := ChartBaseRing 𝔞 f s dN) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) dN)) * x) hδ).symm.trans h2
    have : (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) ((algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
          (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) (algebraMap A _ s))) ^ j * (IsLocalization.Away.invSelf (S := ChartBaseRing 𝔞 f s dN) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) dN))) = cd :=
      (map_mul (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) _ _).trans ((congrArg (· * (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) (IsLocalization.Away.invSelf (S := ChartBaseRing 𝔞 f s dN) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) dN))) ((map_pow (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) _ j).trans
        (congrArg (· ^ j) hσ))).trans (mul_cancel_of_mul_eq_one hcdj hlam))
    exact (congrArg (fun x => AddMonoidAlgebra.single (0 : ℤ × ℤ) x ∈ T) this).mpr hcd
end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (𝔞 : Ideal A) (f s : A) {P : K}
  (hfP : algebraMap A K f ∣ P) (hsP : algebraMap A K s ∣ P) (dN : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f)
  (hdu : IsUnit (normalizedChartToAway 𝔞 f hfP dN))

lemma chartBase_generator_eq {e₀ e₁ : ChartBaseRing 𝔞 f s dN} (h01 : e₁ * e₀ = 1) (j : ℕ) (hspec : e₀ * (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
          (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) (algebraMap A _ s))) ^ j = (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) dN))) :
    (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) e₁ * normalizedChartToAway 𝔞 f hfP dN = algebraMap K (Localization.Away P) (algebraMap A K s) ^ j := by
  have hD : (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) dN)) = normalizedChartToAway 𝔞 f hfP dN := by rw [chartBaseRingToAway_algebraMap, blowupLocalizationToAway_algebraMap]
  have hS' : (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu) (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
          (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) (algebraMap A _ s))) = algebraMap K (Localization.Away P) (algebraMap A K s) := by
    rw [chartBaseRingToAway_algebraMap, blowupLocalizationToAway_algebraMap, normalizedChartToAway_algebraMap]
  have hE : e₁ * (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) dN)) = (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s dN)
          (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) (algebraMap A _ s))) ^ j := by
    rw [← hspec, ← mul_assoc, h01, one_mul]
  rw [← hD, ← map_mul (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu), hE, map_pow (chartBaseRingToAway 𝔞 f s dN hfP hsP hdu), hS']
end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {𝔞 IS : Ideal A} {a b : ℕ}
  {Q : BigradedData A K} {n n' : ℕ} {m₁ m₂ : K} {f s : A}

set_option backward.isDefEq.respectTransparency false in
lemma single_zero_mem_range_localizedChartEmbedding (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (hf : f ∈ 𝔞) (hs : s ∈ IS)
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1))
    (e : ChartBaseRing 𝔞 f s (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ hy f)) :
    AddMonoidAlgebra.single (0 : ℤ × ℤ) (chartBaseToAway hQ h₁ h₂ ha hy e) ∈ (localizedChartImage h₁ h₂ ha hy) := by
  refine laurent_subring_contains_of_generators 𝔞 f s (algebraMap_dvd_chartProduct_left ha m₁ m₂ f s) (algebraMap_dvd_chartProduct_right m₁ m₂ f s) (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ hy f) _
    (localizedChartImage h₁ h₂ ha hy) (fun r => normalizedChart_image_mem_range hQ hf hs h₁ h₂ ha hy r) ?_ ?_ e
  · obtain ⟨Su, hSu⟩ := (isUnit_algebraMap_base_and_homogeneous hQ hf hs h₁ h₂ ha hy).1
    have hS := localizedChartEmbedding_algebraMap h₁ h₂ ha hy s
    rw [← hSu] at hS
    refine ⟨((awayUnitOfDvd (algebraMap_dvd_chartProduct_right (a := a) (b := b) m₁ m₂ f s))⁻¹ : (Localization.Away _)ˣ), ?_, Units.inv_mul _⟩
    have h1 : AddMonoidAlgebra.single (0 : ℤ × ℤ)
        (((awayUnitOfDvd (algebraMap_dvd_chartProduct_right (a := a) (b := b) m₁ m₂ f s))⁻¹ : (Localization.Away _)ˣ) : Localization.Away _) *
        localizedChartEmbedding h₁ h₂ ha hy ↑Su = 1 := by
      rw [hS, AddMonoidAlgebra.single_mul_single, add_zero, ← coe_awayUnitOfDvd (algebraMap_dvd_chartProduct_right (a := a) (b := b) m₁ m₂ f s),
        Units.inv_mul, ← AddMonoidAlgebra.one_def]
    have h2 : localizedChartEmbedding h₁ h₂ ha hy ↑Su⁻¹ * localizedChartEmbedding h₁ h₂ ha hy ↑Su = 1 := by
      rw [← map_mul (localizedChartEmbedding h₁ h₂ ha hy), Units.inv_mul, map_one]
    exact ⟨_, (inv_unique_of_mul_eq_one h1 h2).symm⟩
  · obtain ⟨einv, hinv⟩ := (isUnit_chartBaseElement_chartProduct hQ h₁ h₂ hy).exists_left_inv
    refine ⟨(chartBaseToAway hQ h₁ h₂ ha hy) einv, ?_, (b * ((chartProductDegree n n').1 + (chartProductDegree n n').2)), ?_⟩
    · obtain ⟨Fu, hFu⟩ := IsLocalization.Away.algebraMap_isUnit (S := LocalizedChartRing Q h₁ h₂ hy) (chartProductElement Q h₁ h₂ hy)
      have hF : (localizedChartEmbedding h₁ h₂ ha hy) ↑Fu = AddMonoidAlgebra.single (laurentDegree (chartProductDegree n n')) ((chartBaseToAway hQ h₁ h₂ ha hy) (chartBaseElement hQ h₁ h₂ hy (chartProduct_mem Q h₁ h₂ hy))) := by
        rw [hFu, localizedChartEmbedding_chartProductElement, laurentBaseEmbedding_single]
      have h1 : AddMonoidAlgebra.single (0 : ℤ × ℤ) ((chartBaseToAway hQ h₁ h₂ ha hy) einv) *
          AddMonoidAlgebra.single (0 : ℤ × ℤ) ((chartBaseToAway hQ h₁ h₂ ha hy) (chartBaseElement hQ h₁ h₂ hy (chartProduct_mem Q h₁ h₂ hy))) = 1 := by
        rw [AddMonoidAlgebra.single_mul_single, add_zero, ← map_mul (chartBaseToAway hQ h₁ h₂ ha hy), hinv, map_one,
          ← AddMonoidAlgebra.one_def]
      have h2 : ((localizedChartEmbedding h₁ h₂ ha hy) ↑Fu⁻¹ * AddMonoidAlgebra.single (laurentDegree (chartProductDegree n n')) 1) *
          AddMonoidAlgebra.single (0 : ℤ × ℤ) ((chartBaseToAway hQ h₁ h₂ ha hy) (chartBaseElement hQ h₁ h₂ hy (chartProduct_mem Q h₁ h₂ hy))) = 1 := by
        rw [mul_assoc, AddMonoidAlgebra.single_mul_single, add_zero, one_mul, ← hF, ← map_mul (localizedChartEmbedding h₁ h₂ ha hy), Units.inv_mul,
          map_one]
      exact (congrArg (· ∈ (localizedChartImage h₁ h₂ ha hy)) (inv_unique_of_mul_eq_one h1 h2)).mpr
        (Subring.mul_mem _ ⟨_, rfl⟩ (single_one_mem_range_localizedChartEmbedding hQ hf hs h₁ h₂ ha hy _))
    · exact chartBase_generator_eq 𝔞 f s _ _ _ _ hinv _ (chartBaseElement_chartProduct_mul hQ h₁ h₂ hy)

end

section
lemma single_neg_mul_single_eq_one {R : Type u} [CommRing R] (g : ℤ × ℤ) {x y : R} (h : x * y = 1) :
    AddMonoidAlgebra.single (-g) x * AddMonoidAlgebra.single g y = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, h]; rfl
lemma eq_mul_pow_of_mul_eq {R : Type u} [CommRing R] {a b c d v : R} {k : ℕ} (hdc : d * c = 1) (hb : b = c ^ k)
    (hab : a * b = v) : a = v * d ^ k := by
  rw [← hab, hb, mul_assoc, ← mul_pow, mul_comm c d, hdc, one_pow, mul_one]
end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {𝔞 IS : Ideal A} {a b : ℕ}
  {Q : BigradedData A K} {n n' : ℕ} {m₁ m₂ : K} {f s : A}

set_option backward.isDefEq.respectTransparency false in
lemma range_localizedChartEmbedding_le (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a) (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    (localizedChartImage h₁ h₂ ha hy) ≤ (laurentBaseImage hQ h₁ h₂ ha hy) := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨σ, t, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (chartProductElement Q h₁ h₂ hy)) z
  obtain ⟨k, hk⟩ := t.2
  obtain ⟨einv, hinv⟩ := (isUnit_chartBaseElement_chartProduct hQ h₁ h₂ hy).exists_left_inv
  have hδ : (laurentBaseEmbedding hQ h₁ h₂ ha hy) (AddMonoidAlgebra.single (-(laurentDegree (chartProductDegree n n'))) einv) * (laurentBaseEmbedding hQ h₁ h₂ ha hy) (AddMonoidAlgebra.single (laurentDegree (chartProductDegree n n')) (chartBaseElement hQ h₁ h₂ hy (chartProduct_mem Q h₁ h₂ hy))) = 1 :=
    (map_mul (laurentBaseEmbedding hQ h₁ h₂ ha hy) _ _).symm.trans ((congrArg (laurentBaseEmbedding hQ h₁ h₂ ha hy) (single_neg_mul_single_eq_one _ hinv)).trans (map_one _))
  have hF := localizedChartEmbedding_chartProductElement hQ h₁ h₂ ha hy
  have hsp := IsLocalization.mk'_spec (LocalizedChartRing Q h₁ h₂ hy) σ t
  have e1 : (localizedChartEmbedding h₁ h₂ ha hy) (algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy) ↑t) =
      ((laurentBaseEmbedding hQ h₁ h₂ ha hy) (AddMonoidAlgebra.single (laurentDegree (chartProductDegree n n')) (chartBaseElement hQ h₁ h₂ hy (chartProduct_mem Q h₁ h₂ hy)))) ^ k :=
    (congrArg (fun x => (localizedChartEmbedding h₁ h₂ ha hy) (algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy) x)) hk.symm).trans
      ((congrArg (localizedChartEmbedding h₁ h₂ ha hy) (map_pow (algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy)) _ k)).trans
        ((map_pow (localizedChartEmbedding h₁ h₂ ha hy) _ k).trans (congrArg (· ^ k) hF)))
  have hv : (localizedChartEmbedding h₁ h₂ ha hy) (algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy) σ) =
      laurentTwist ((↑(chartUnit a b ha m₁ m₂ f s) : Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))) (σ : AddMonoidAlgebra K (ℕ × ℕ)) := by
    rw [localizedChartEmbedding, localizedChartToLaurent_algebraMap, laurentEmbedding_apply]
  have hab : (localizedChartEmbedding h₁ h₂ ha hy) (IsLocalization.mk' (LocalizedChartRing Q h₁ h₂ hy) σ t) * (localizedChartEmbedding h₁ h₂ ha hy) (algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ hy) ↑t) =
      laurentTwist ((↑(chartUnit a b ha m₁ m₂ f s) : Localization.Away (chartProduct m₁ m₂ (algebraMap A K (f ^ a * s ^ (b + 1)))))) (σ : AddMonoidAlgebra K (ℕ × ℕ)) :=
    (map_mul (localizedChartEmbedding h₁ h₂ ha hy) _ _).symm.trans ((congrArg (localizedChartEmbedding h₁ h₂ ha hy) hsp).trans hv)
  have key := eq_mul_pow_of_mul_eq hδ e1 hab
  rw [← map_pow (laurentBaseEmbedding hQ h₁ h₂ ha hy)] at key
  rw [key]
  exact Subring.mul_mem _ (laurentTwist_mem_range_laurentBaseEmbedding hQ h₁ h₂ ha hy σ.2) ⟨_, rfl⟩

set_option backward.isDefEq.respectTransparency false in
lemma range_laurentBaseEmbedding_le (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (hf : f ∈ 𝔞) (hs : s ∈ IS)
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    (laurentBaseImage hQ h₁ h₂ ha hy) ≤ (localizedChartImage h₁ h₂ ha hy) := by
  rintro _ ⟨p, rfl⟩
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | add p q hp hq => rw [map_add (laurentBaseEmbedding hQ h₁ h₂ ha hy)]; exact Subring.add_mem _ hp hq
  | single g e =>
    rw [laurentBaseEmbedding_single]
    have : AddMonoidAlgebra.single g (chartBaseToAway hQ h₁ h₂ ha hy e) =
        AddMonoidAlgebra.single (0 : ℤ × ℤ) (chartBaseToAway hQ h₁ h₂ ha hy e) * AddMonoidAlgebra.single g 1 := by
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [this]
    exact Subring.mul_mem _ (single_zero_mem_range_localizedChartEmbedding hQ hf hs h₁ h₂ ha hy e) (single_one_mem_range_localizedChartEmbedding hQ hf hs h₁ h₂ ha hy g)

set_option maxHeartbeats 1500000 in
noncomputable def localizedChartEquivLaurent (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (hf : f ∈ 𝔞) (hs : s ∈ IS)
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    LocalizedChartRing Q h₁ h₂ hy ≃+* AddMonoidAlgebra (ChartBaseRing 𝔞 f s (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ hy f)) (ℤ × ℤ) :=
  (RingEquiv.ofBijective (localizedChartEmbedding h₁ h₂ ha hy).rangeRestrict
    ⟨fun _x _y h => localizedChartToLaurent_injective Q h₁ h₂ hy _ (congrArg Subtype.val h), (localizedChartEmbedding h₁ h₂ ha hy).rangeRestrict_surjective⟩).trans
  ((RingEquiv.subringCongr (le_antisymm (range_localizedChartEmbedding_le hQ h₁ h₂ ha hy) (range_laurentBaseEmbedding_le hQ hf hs h₁ h₂ ha hy))).trans
  (RingEquiv.ofBijective (laurentBaseEmbedding hQ h₁ h₂ ha hy).rangeRestrict
    ⟨fun _x _y h => laurentBaseEmbedding_injective hQ h₁ h₂ ha hy (congrArg Subtype.val h), (laurentBaseEmbedding hQ h₁ h₂ ha hy).rangeRestrict_surjective⟩).symm)

lemma laurentBaseEmbedding_localizedChartEquivLaurent (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (hf : f ∈ 𝔞) (hs : s ∈ IS)
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (hy : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) (x : LocalizedChartRing Q h₁ h₂ hy) :
    (laurentBaseEmbedding hQ h₁ h₂ ha hy) (localizedChartEquivLaurent hQ hf hs h₁ h₂ ha hy x) = (localizedChartEmbedding h₁ h₂ ha hy) x := by
  unfold localizedChartEquivLaurent
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply]
  exact congrArg Subtype.val ((RingEquiv.ofBijective (laurentBaseEmbedding hQ h₁ h₂ ha hy).rangeRestrict
    ⟨fun _x _y h => laurentBaseEmbedding_injective hQ h₁ h₂ ha hy (congrArg Subtype.val h), (laurentBaseEmbedding hQ h₁ h₂ ha hy).rangeRestrict_surjective⟩).apply_symm_apply _)

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {𝔞 IS : Ideal A} {a b : ℕ}
  {Q : BigradedData A K} {n n' : ℕ} {m₁ m₂ : K} {f s : A}

lemma localizedChartEquivLaurent_algebraMap (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (hf : f ∈ 𝔞) (hs : s ∈ IS)
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (h : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) (x : A) :
    laurentBaseEmbedding hQ h₁ h₂ ha h (localizedChartEquivLaurent hQ hf hs h₁ h₂ ha h
      (algebraMap (ChartRing Q h₁ h₂) (LocalizedChartRing Q h₁ h₂ h) (toChartRing Q h₁ h₂ (algebraMap A Q.bigradedAlgebra x)))) =
      laurentBaseEmbedding hQ h₁ h₂ ha h (AddMonoidAlgebra.single (0 : ℤ × ℤ)
        (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ h f))
        (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) x)))) := by
  have e1 : (algebraMap (ChartRing Q h₁ h₂) (LocalizedChartRing Q h₁ h₂ h)) (toChartRing Q h₁ h₂ (algebraMap A Q.bigradedAlgebra x)) =
      algebraMap Q.bigradedAlgebra (LocalizedChartRing Q h₁ h₂ h) (algebraMap A Q.bigradedAlgebra x) := (algebraMap_localizedChartRing_eq_comp h₁ h₂ h (algebraMap A Q.bigradedAlgebra x)).symm
  have r1 : laurentBaseEmbedding hQ h₁ h₂ ha h (AddMonoidAlgebra.single (0 : ℤ × ℤ)
        (algebraMap (NormalizedBlowupLocalization 𝔞 f s K) (ChartBaseRing 𝔞 f s (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ h f))
        (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) x)))) =
      AddMonoidAlgebra.single 0 (algebraMap K _ (algebraMap A K x)) := by
    rw [laurentBaseEmbedding_single, chartBaseToAway, chartBaseRingToAway_algebraMap, blowupLocalizationToAway_algebraMap, normalizedChartToAway_algebraMap]
  refine (laurentBaseEmbedding_localizedChartEquivLaurent hQ hf hs h₁ h₂ ha h _).trans (Eq.trans ?_ r1.symm)
  exact (congrArg (localizedChartEmbedding h₁ h₂ ha h) e1).trans (localizedChartEmbedding_algebraMap h₁ h₂ ha h x)

lemma localizedChartEquivLaurent_chartVariable (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) (hf : f ∈ 𝔞) (hs : s ∈ IS)
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (ha : 1 ≤ a)
    (h : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    localizedChartEquivLaurent hQ hf hs h₁ h₂ ha h (chartVariable h₁ h₂ h) = AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) 1 := by
  apply laurentBaseEmbedding_injective hQ h₁ h₂ ha h
  rw [laurentBaseEmbedding_localizedChartEquivLaurent, laurentBaseEmbedding_single, map_one]
  exact localizedChartEmbedding_chartVariable h₁ h₂ ha h

end

section
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem exists_localizedChart_equiv_laurent (𝔞 IS : Ideal A) (a b : ℕ) (ha : 1 ≤ a) (Q : BigradedData A K)
    (hQ : IsReesData Q (𝔞 ^ a * IS ^ b) IS) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {f s : A} (hf : f ∈ 𝔞) (hs : s ∈ IS)
    (h : algebraMap A K (f ^ a * s ^ (b + 1)) ∈ Q.piece (0, 1)) :
    ∃ (E : Type u) (_ : CommRing E)
      (ψ : Localization.Away (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s) →+* E)
      (e : Localization.Away (toChartRing Q h₁ h₂ (Q.generator h)) ≃+* AddMonoidAlgebra E (ℤ × ℤ)),
      ψ.Smooth ∧
      (∀ x : A, e (algebraMap _ _ (toChartRing Q h₁ h₂ (algebraMap A Q.bigradedAlgebra x))) =
        AddMonoidAlgebra.single 0 (ψ (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) _ (algebraMap A _ x)))) ∧
      e (algebraMap _ _ (algebraMap (Q.Chart h₁ h₂) (ChartRing Q h₁ h₂) (Q.chartParameter h₁ h₂))) =
        AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) 1 :=
  ⟨ChartBaseRing 𝔞 f s (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ h f), _, algebraMap _ _, localizedChartEquivLaurent hQ hf hs h₁ h₂ ha h,
    RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away
      (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) (NormalizedBlowupLocalization 𝔞 f s K) (chartDenominator 𝔞 IS a b Q hQ h₁ h₂ h f))),
    fun x => laurentBaseEmbedding_injective hQ h₁ h₂ ha h (localizedChartEquivLaurent_algebraMap hQ hf hs h₁ h₂ ha h x), localizedChartEquivLaurent_chartVariable hQ hf hs h₁ h₂ ha h⟩

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalBirees_smooth_away_from_chartVariable : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesSmoothAwayFromParameter := by
  intro k _ _ A K _ _ _ _ _ _ _ 𝔞 IS a b ha hb hsm Q hQ n n' m₁ m₂ h₁ h₂
  let _ : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  show RingHom.Smooth _
  refine RingHom.Smooth.ofLocalizationSpanTarget _ _ (span_chartGenerators_eq_top 𝔞 IS a b ha hb Q hQ h₁ h₂) ?_
  rintro ⟨r, f, hf, s, hs, h, rfl⟩
  obtain ⟨E, _, ψ, e, hψ, hA, hT⟩ := exists_localizedChart_equiv_laurent 𝔞 IS a b ha Q hQ h₁ h₂ hf hs h
  have hφ : (ψ.comp ((algebraMap A (Localization.Away (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s))).comp
      (algebraMap k A))).Smooth :=
    RingHom.Smooth.comp (show RingHom.Smooth ((algebraMap A (Localization.Away (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s))).comp
      (algebraMap k A)) from hsm f hf s hs) hψ
  have hL := smooth_laurentPolynomial_evalRingHom _ hφ
  have key : (e : Localization.Away (toChartRing Q h₁ h₂ (Q.generator h)) →+* AddMonoidAlgebra E (ℤ × ℤ)).comp
      ((algebraMap (Localization.Away (Q.chartParameter h₁ h₂)) (Localization.Away (toChartRing Q h₁ h₂ (Q.generator h)))).comp
      (Polynomial.aeval ((algebraMap (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂))) (Q.chartParameter h₁ h₂))).toRingHom) =
      Polynomial.eval₂RingHom ((algebraMap E (AddMonoidAlgebra E (ℤ × ℤ))).comp
        (ψ.comp ((algebraMap A (Localization.Away (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s))).comp (algebraMap k A))))
      (AddMonoidAlgebra.single (1, 0) 1) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_C,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingEquiv.coe_toRingHom]
      exact hA (algebraMap k A c)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingEquiv.coe_toRingHom]
      exact hT
  have e2 : (algebraMap (Localization.Away (Q.chartParameter h₁ h₂)) (Localization.Away (toChartRing Q h₁ h₂ (Q.generator h)))).comp
      (Polynomial.aeval ((algebraMap (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂))) (Q.chartParameter h₁ h₂))).toRingHom =
      (e.symm : AddMonoidAlgebra E (ℤ × ℤ) →+* Localization.Away (toChartRing Q h₁ h₂ (Q.generator h))).comp
      (Polynomial.eval₂RingHom ((algebraMap E (AddMonoidAlgebra E (ℤ × ℤ))).comp
        (ψ.comp ((algebraMap A (Localization.Away (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔞 f) s))).comp (algebraMap k A))))
      (AddMonoidAlgebra.single (1, 0) 1)) := by
    rw [← key, ← RingHom.comp_assoc]
    refine RingHom.ext fun x => ?_
    exact (e.symm_apply_apply _).symm
  show RingHom.Smooth (R := Polynomial k) (S := Localization.Away (toChartRing Q h₁ h₂ (Q.generator h))) ((algebraMap (Localization.Away (Q.chartParameter h₁ h₂)) (Localization.Away (toChartRing Q h₁ h₂ (Q.generator h)))).comp
      (Polynomial.aeval (R := k) ((algebraMap (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂))) (Q.chartParameter h₁ h₂))).toRingHom)
  rw [e2]
  exact hL.comp (RingHom.Smooth.of_bijective e.symm.bijective)

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
