import Mathlib
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
variable {B : Type*} [CommRing B] [IsDomain B]

def monomial {t : ℕ} (x : Fin t → B) (b : Fin t → ℕ) : B := ∏ i, x i ^ b i

theorem monomial_add {t : ℕ} (x : Fin t → B) (a b : Fin t → ℕ) : monomial x (a + b) = monomial x a * monomial x b := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomial_zero {t : ℕ} (x : Fin t → B) : monomial x 0 = 1 := by simp [monomial]

theorem monomial_single {t : ℕ} (x : Fin t → B) (i : Fin t) : monomial x (Pi.single i 1) = x i := by
  classical
  unfold monomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem monomial_ne_zero {t : ℕ} (x : Fin t → B) (hx : ∀ i, x i ≠ 0) (b : Fin t → ℕ) : monomial x b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)

theorem eq_of_monomial_eq_unit_mul {t : ℕ} (x : Fin t → B) (hxp : ∀ i, Prime (x i)) (hxn : ∀ i j, i ≠ j → ¬ x i ∣ x j)
    (a b : Fin t → ℕ) (u : B) (hu : IsUnit u) (h : monomial x a = u * monomial x b) : a = b := by
  have hx0 : ∀ i, x i ≠ 0 := fun i => (hxp i).ne_zero
  set d := a ⊓ b
  have ha : a = d + (a - d) := (add_tsub_cancel_of_le inf_le_left).symm
  have hb : b = d + (b - d) := (add_tsub_cancel_of_le inf_le_right).symm
  have h' : monomial x (a - d) = u * monomial x (b - d) := by
    have h2 := h
    rw [ha, hb, monomial_add, monomial_add] at h2
    have hd := monomial_ne_zero x hx0 d
    apply mul_left_cancel₀ hd
    rw [h2]; ring
  have hdis : ∀ i, (a - d) i = 0 ∨ (b - d) i = 0 := by
    intro i
    simp only [d, Pi.sub_apply, Pi.inf_apply]
    rcases le_total (a i) (b i) with hle | hle
    · left; rw [inf_eq_left.2 hle]; simp
    · right; rw [inf_eq_right.2 hle]; simp
  have key : ∀ (e f : Fin t → ℕ) (v : B), IsUnit v → monomial x f = v * monomial x e → ∀ i, e i = 0 → f i = 0 := by
    intro e f v hv hfe i hei
    by_contra hfi
    have hdv : x i ∣ monomial x f := by
      unfold monomial
      exact Dvd.dvd.mul_right (dvd_pow_self _ hfi) _ |>.trans (by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)])
    rw [hfe] at hdv
    rcases (hxp i).dvd_or_dvd hdv with h1 | h1
    · exact (hxp i).not_isUnit (isUnit_of_dvd_unit h1 hv)
    · unfold monomial at h1
      obtain ⟨j, -, hj⟩ := (hxp i).exists_mem_finset_dvd h1
      by_cases hji : j = i
      · subst hji; rw [hei, pow_zero] at hj; exact (hxp j).not_isUnit (isUnit_of_dvd_one hj)
      · exact hxn i j (Ne.symm hji) ((hxp i).dvd_of_dvd_pow hj)
  have hA : a - d = 0 := by
    funext i
    rcases hdis i with h1 | h1
    · exact h1
    · exact key (b - d) (a - d) u hu h' i h1
  have hB : b - d = 0 := by
    funext i
    rcases hdis i with h1 | h1
    · obtain ⟨w, rfl⟩ := hu
      refine key (a - d) (b - d) ((w⁻¹ : Bˣ) : B) (Units.isUnit _) ?_ i h1
      rw [h']; simp [← mul_assoc]
    · exact h1
  rw [ha, hb, hA, hB]

theorem monomial_add_single {t : ℕ} (x : Fin t → B) (b : Fin t → ℕ) (i : Fin t) :
    monomial x (b + Pi.single i 1) = x i * monomial x b := by
  rw [monomial_add, monomial_single, mul_comm]

variable [IsNoetherianRing B]

theorem exists_isUnit_mul_monomial_of_prod_mem_radical {t : ℕ} (x : Fin t → B) (hxp : ∀ i, (Ideal.span {x i}).IsPrime) (hx0 : ∀ i, x i ≠ 0) :
    ∀ m : B, m ≠ 0 → (∏ i, x i) ∈ (Ideal.span {m}).radical → ∃ b : Fin t → ℕ, ∃ u : B, IsUnit u ∧ m = u * monomial x b := by
  suffices H : ∀ I : Ideal B, ∀ m : B, I = Ideal.span {m} → m ≠ 0 → (∏ i, x i) ∈ (Ideal.span {m}).radical →
      ∃ b : Fin t → ℕ, ∃ u : B, IsUnit u ∧ m = u * monomial x b from fun m hm hr => H _ m rfl hm hr
  intro I
  induction I using IsNoetherian.induction with
  | hgt I IH =>
    intro m hI hm hr
    by_cases hu : IsUnit m
    · exact ⟨0, m, hu, by rw [monomial_zero, mul_one]⟩
    have hne : Ideal.span {m} ≠ ⊤ := fun h => hu (Ideal.span_singleton_eq_top.1 h)
    obtain ⟨M, hM, hmM⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {m}) (J := M) hmM
    have hPp : P.IsPrime := hP.1.1
    have hht : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
    have hrP : (Ideal.span {m}).radical ≤ P := (Ideal.radical_mono hP.1.2).trans_eq hPp.radical
    obtain ⟨i, -, hiP⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hPp)).1 (hrP hr)
    have hle : Ideal.span {x i} ≤ P := (Ideal.span_singleton_le_iff_mem _).2 hiP
    have heq : Ideal.span {x i} = P := by
      by_contra hne'
      have hlt : Ideal.span {x i} < P := lt_of_le_of_ne hle hne'
      have := hxp i
      have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      have h3 : (Ideal.span {x i}).height = 0 := by
        have h4 := h2.trans hht
        by_contra hne0
        have h5 : (1 : ℕ∞) ≤ (Ideal.span {x i}).height := Order.one_le_iff_ne_zero.2 hne0
        have h6 : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add h5 le_rfl).trans h4
        exact absurd h6 (by norm_num)
      rw [Ideal.height_eq_zero_iff_eq_bot, Ideal.span_singleton_eq_bot] at h3
      exact hx0 i h3
    have hmP : m ∈ P := hP.1.2 (Ideal.mem_span_singleton_self m)
    rw [← heq, Ideal.mem_span_singleton'] at hmP
    obtain ⟨m₁, hm₁⟩ := hmP
    have hm₁0 : m₁ ≠ 0 := by rintro rfl; rw [zero_mul] at hm₁; exact hm hm₁.symm
    have hlt : Ideal.span {m} < Ideal.span {m₁} := by
      refine lt_of_le_of_ne ((Ideal.span_singleton_le_span_singleton).2 ⟨x i, by rw [← hm₁, mul_comm]⟩) ?_
      intro he
      have : m₁ ∈ Ideal.span {m} := he ▸ Ideal.mem_span_singleton_self m₁
      rw [Ideal.mem_span_singleton'] at this
      obtain ⟨c, hc⟩ := this
      have h6 : (c * x i - 1) * m₁ = 0 := by rw [sub_mul, mul_assoc, mul_comm (x i), hm₁, hc, one_mul, sub_self]
      rcases mul_eq_zero.1 h6 with h7 | h7
      · have h8 : IsUnit (x i) := isUnit_iff_exists_inv.2 ⟨c, by rw [mul_comm]; exact sub_eq_zero.1 h7⟩
        exact (hxp i).ne_top (Ideal.span_singleton_eq_top.2 h8)
      · exact hm₁0 h7
    have hr₁ : (∏ i, x i) ∈ (Ideal.span {m₁}).radical := Ideal.radical_mono hlt.le hr
    obtain ⟨b, u, hu', hb⟩ := IH (Ideal.span {m₁}) (hI ▸ hlt) m₁ rfl hm₁0 hr₁
    refine ⟨b + Pi.single i 1, u, hu', ?_⟩
    rw [monomial_add_single, ← hm₁, hb]; ring

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
