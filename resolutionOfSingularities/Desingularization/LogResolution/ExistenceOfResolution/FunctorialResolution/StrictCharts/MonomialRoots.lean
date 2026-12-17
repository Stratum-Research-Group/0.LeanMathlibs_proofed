import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.MonomialRoots
section

variable {A : Type*} [CommRing A] [IsDomain A] {n : ℕ} (x : Fin n → A) (xs : Finset (Fin n)) (α : Fin n → ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.pow_dvd_prod_pow_iff (hα0 : ∀ i ∉ xs, α i = 0) (hpr : ∀ l ∈ xs, Prime (x l))
    (hd : ∀ l ∈ xs, ∀ m ∈ xs, l ≠ m → ¬ x l ∣ x m) {l : Fin n} (hl : l ∈ xs) (k : ℕ) :
    x l ^ k ∣ ∏ i, x i ^ α i ↔ k ≤ α l := by
  classical
  have hsplit : ∏ i, x i ^ α i = x l ^ α l * ∏ i ∈ Finset.univ.erase l, x i ^ α i :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ l)).symm
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have h1 : x l ^ (α l + 1) ∣ ∏ i, x i ^ α i := (pow_dvd_pow _ hk).trans h
    rw [hsplit, pow_succ] at h1
    have hne : x l ^ α l ≠ 0 := pow_ne_zero _ (hpr l hl).ne_zero
    have h2 : x l ∣ ∏ i ∈ Finset.univ.erase l, x i ^ α i := (mul_dvd_mul_iff_left hne).1 h1
    obtain ⟨i, hi, hdi⟩ := ((hpr l hl).dvd_finsetProd_iff _).1 h2
    have hil : i ≠ l := Finset.ne_of_mem_erase hi
    by_cases hix : i ∈ xs
    · exact hd l hl i hix hil.symm ((hpr l hl).dvd_of_dvd_pow hdi)
    · rw [hα0 i hix, pow_zero] at hdi
      exact (hpr l hl).not_isUnit (isUnit_of_dvd_one hdi)
  · intro h
    rw [hsplit]
    exact Dvd.dvd.mul_right (pow_dvd_pow _ h) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.dvd_exponent_of_pow_eq (hα0 : ∀ i ∉ xs, α i = 0) (hpr : ∀ l ∈ xs, Prime (x l))
    (hd : ∀ l ∈ xs, ∀ m ∈ xs, l ≠ m → ¬ x l ∣ x m) (r : ℕ) (hr : 0 < r) (T : Ideal A)
    (hT : T ^ r = Ideal.span {∏ i, x i ^ α i}) (i : Fin n) : r ∣ α i := by
  classical
  by_cases hi : i ∈ xs
  swap
  · rw [hα0 i hi]; exact dvd_zero r
  have hxα : (∏ i, x i ^ α i) ∈ T ^ r := hT ▸ Ideal.mem_span_singleton_self _
  have ha : ∀ k, T ≤ Ideal.span {x i ^ k} → r * k ≤ α i := by
    intro k hk
    have h1 : T ^ r ≤ Ideal.span {x i ^ (k * r)} := by
      rw [pow_mul, ← Ideal.span_singleton_pow]; exact Ideal.pow_right_mono hk r
    have h2 := Ideal.mem_span_singleton.1 (h1 hxα)
    rw [mul_comm]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.pow_dvd_prod_pow_iff x xs α hα0 hpr hd hi _).1 h2
  have hex : ∃ k, ¬ T ≤ Ideal.span {x i ^ k} := by
    refine ⟨α i + 1, fun h => ?_⟩
    have := ha _ h
    nlinarith
  let m := Nat.find hex
  have hm : ¬ T ≤ Ideal.span {x i ^ m} := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    apply hm
    rw [h0, pow_zero, Ideal.span_singleton_one]; exact le_top
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  have hP : T ≤ Ideal.span {x i ^ k} := by
    by_contra h
    have := Nat.find_min hex (show k < m by omega)
    exact this h
  refine ⟨k, le_antisymm ?_ (by have := ha k hP; linarith)⟩
  rw [hk] at hm
  obtain ⟨t, htT, htk⟩ := Set.not_subset.1 hm
  obtain ⟨t', rfl⟩ := Ideal.mem_span_singleton.1 (hP htT)
  have ht' : ¬ x i ∣ t' := by
    rintro ⟨c, rfl⟩
    apply htk
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    exact ⟨c, by ring⟩
  have htr : (x i ^ k * t') ^ r ∈ T ^ r := Ideal.pow_mem_pow htT r
  rw [hT, Ideal.mem_span_singleton] at htr
  have h3 : x i ^ α i ∣ x i ^ (r * k) * t' ^ r := by
    rw [mul_pow, ← pow_mul, mul_comm k r] at htr
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.pow_dvd_prod_pow_iff x xs α hα0 hpr hd hi _).2 le_rfl).trans htr
  by_contra hlt
  push Not at hlt
  have h4 : x i ^ (r * k + 1) ∣ x i ^ (r * k) * t' ^ r := (pow_dvd_pow _ hlt).trans h3
  rw [pow_succ] at h4
  have h5 : x i ∣ t' ^ r := (mul_dvd_mul_iff_left (pow_ne_zero _ (hpr i hi).ne_zero)).1 h4
  exact ht' ((hpr i hi).dvd_of_dvd_pow h5)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_monomial_root_of_pow_eq [IsIntegrallyClosed A] (hα0 : ∀ i ∉ xs, α i = 0) (hpr : ∀ l ∈ xs, Prime (x l))
    (hd : ∀ l ∈ xs, ∀ m ∈ xs, l ≠ m → ¬ x l ∣ x m) (r : ℕ) (hr : 0 < r) (T : Ideal A)
    (hT : T ^ r = Ideal.span {∏ i, x i ^ α i}) :
    ∃ γ : Fin n → ℕ, (∀ i, α i = r * γ i) ∧ T = Ideal.span {∏ i, x i ^ γ i} := by
  classical
  have hdv := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.dvd_exponent_of_pow_eq x xs α hα0 hpr hd r hr T hT
  refine ⟨fun i => α i / r, fun i => (Nat.mul_div_cancel' (hdv i)).symm, ?_⟩
  set d : A := ∏ i, x i ^ (α i / r) with hd_def
  have hdr : d ^ r = ∏ i, x i ^ α i := by
    rw [hd_def, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, Nat.div_mul_cancel (hdv i)]
  have hd0 : d ≠ 0 := by
    rw [hd_def, Finset.prod_ne_zero_iff]
    intro i _
    by_cases hi : i ∈ xs
    · exact pow_ne_zero _ (hpr i hi).ne_zero
    · rw [hα0 i hi, Nat.zero_div, pow_zero]; exact one_ne_zero
  have hr0 : r ≠ 0 := hr.ne'
  have hle : T ≤ Ideal.span {d} := by
    intro t ht
    have h1 : t ^ r ∈ T ^ r := Ideal.pow_mem_pow ht r
    rw [hT, ← hdr, Ideal.mem_span_singleton] at h1
    exact Ideal.mem_span_singleton.2 ((IsIntegrallyClosed.pow_dvd_pow_iff hr0).1 h1)
  let T' : Ideal A := Submodule.comap (LinearMap.mulLeft A d) T
  have hT'mem : ∀ a, a ∈ T' ↔ d * a ∈ T := fun a => Iff.rfl
  have hTle : T ≤ Ideal.span {d} * T' := by
    intro t ht
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 (hle ht)
    exact Ideal.mem_span_singleton_mul.2 ⟨a, (hT'mem a).2 ht, rfl⟩
  have hpow : T ^ r ≤ Ideal.span {d ^ r} * T' ^ r := by
    rw [← Ideal.span_singleton_pow, ← mul_pow]; exact Ideal.pow_right_mono hTle r
  have hdrT : d ^ r ∈ T ^ r := by rw [hT, hdr]; exact Ideal.mem_span_singleton_self _
  obtain ⟨b, hb, hbd⟩ := Ideal.mem_span_singleton_mul.1 (hpow hdrT)
  have hb1 : b = 1 := by
    have : d ^ r * b = d ^ r * 1 := by rw [mul_one]; exact hbd
    exact mul_left_cancel₀ (pow_ne_zero _ hd0) this
  have h1T' : (1 : A) ∈ T' := Ideal.pow_le_self hr0 (hb1 ▸ hb)
  have hdT : d ∈ T := by simpa using (hT'mem 1).1 h1T'
  exact le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).2 hdT)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.MonomialRoots
