import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.Flatness
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.SpanMembershipOfMonomialEquation
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.ExponentsOfMonomialDifference
section

open MvPolynomial

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.dvd_prod_pow {S : Type*} [CommRing S] {n : ℕ} (T : Fin n → S) (e : Fin n → ℕ) (l : Fin n)
    (hl : e l ≠ 0) : T l ∣ ∏ j, T j ^ e j :=
  (dvd_pow_self _ hl).trans (Finset.dvd_prod_of_mem (fun j => T j ^ e j) (Finset.mem_univ l))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.map_C_natCast {n : ℕ} {S1 : Type*} [CommRing S1] (p : ℕ) (τ : MvPolynomial (Fin n) ℤ →+* S1) :
    τ (C (p : ℤ)) = (p : S1) := by
  rw [eq_intCast C, map_intCast, Int.cast_natCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.coord_ne_zero {n : ℕ} {S1 A1 : Type*} [CommRing S1] [CommRing A1] [Nontrivial A1] (p : ℕ)
    (hp : p ≠ 0) (τ : MvPolynomial (Fin n) ℤ →+* S1) (hfl : τ.Flat) (σ1 : S1 →+* A1) (FF1 g1 : S1)
    (α : Fin n → ℕ) (hFF : FF1 = (p : S1) - (∏ j, τ (X j) ^ α j) * g1)
    (hker : RingHom.ker σ1 = Ideal.span {FF1}) (l : Fin n) (hl : α l ≠ 0) : σ1 (τ (X l)) ≠ 0 := by
  intro h0
  have hm : τ (X l) ∈ Ideal.span {FF1} := by rw [← hker]; exact h0
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 hm
  obtain ⟨P, hP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.dvd_prod_pow (fun j => τ (X j)) α l hl
  have e1 : ((p : ℤ) : S1) * h = τ (X l) * (1 + h * P * g1) := by
    rw [Int.cast_natCast]
    rw [hFF, hP] at hh
    linear_combination hh
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_span_X_of_intCast_mul_eq τ hfl l (p : ℤ) (by exact_mod_cast hp) e1
  obtain ⟨h1', hh1⟩ := Ideal.mem_span_singleton'.1 h1
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S1 := τ.toAlgebra
  have : Module.Flat (MvPolynomial (Fin n) ℤ) S1 := hfl
  have hreg : IsSMulRegular (MvPolynomial (Fin n) ℤ) (X l : MvPolynomial (Fin n) ℤ) :=
    fun a b hab => mul_left_cancel₀ (X_ne_zero l) hab
  have hreg2 := hreg.of_flat (S := S1)
  have e2 : τ (X l) * (1 - h1' * FF1) = τ (X l) * 0 := by
    linear_combination (-1 : S1) * hh - FF1 * hh1
  have e3 : (1 - h1' * FF1) = 0 :=
    hreg2 (by simpa only [smul_eq_mul, RingHom.algebraMap_toAlgebra] using e2)
  have hFF0 : σ1 FF1 = 0 := by
    rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl
  have : σ1 1 = σ1 (h1' * FF1) := by rw [sub_eq_zero.1 e3]
  rw [map_one, map_mul, hFF0, mul_zero] at this
  exact one_ne_zero this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.exponents_of_prod_pow_sub {n : ℕ} {S1 : Type*} [CommRing S1] (p : ℕ) [Fact p.Prime]
    (τ : MvPolynomial (Fin n) ℤ →+* S1) (hfl : τ.Flat) (Q : Ideal S1) [hQ : Q.IsPrime] (hpQ : (p : S1) ∈ Q)
    (FF1 g1 : S1) (α : Fin n → ℕ) (hFF : FF1 = (p : S1) - (∏ j, τ (X j) ^ α j) * g1)
    (γ δ : Fin n → ℕ) (r hh : S1) (hr : r ∉ Q)
    (h : (∏ j, τ (X j) ^ γ j) - r * ∏ j, τ (X j) ^ δ j = hh * FF1) (l : Fin n) (hlQ : τ (X l) ∈ Q)
    (hα : γ l ≠ 0 ∨ δ l ≠ 0 → α l ≠ 0) (hdis : γ l = 0 ∨ δ l = 0) : γ l = 0 ∧ δ l = 0 := by
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S1 := τ.toAlgebra
  have : Module.Flat (MvPolynomial (Fin n) ℤ) S1 := hfl
  have ham : ∀ x, algebraMap (MvPolynomial (Fin n) ℤ) S1 x = τ x := fun x => rfl
  have hspan : Ideal.span {algebraMap (MvPolynomial (Fin n) ℤ) S1 (C (p : ℤ)),
      algebraMap (MvPolynomial (Fin n) ℤ) S1 (X l)} ≤ Q := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | hx
    · rw [ham, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.map_C_natCast]; exact hpQ
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hlQ
  have hmon : ∀ e : Fin n → ℕ, algebraMap (MvPolynomial (Fin n) ℤ) S1 (∏ j, X j ^ e j) =
      ∏ j, τ (X j) ^ e j := fun e => by rw [ham, map_prod]; simp only [map_pow]
  rcases hdis with hg | hd
  · refine ⟨hg, ?_⟩
    by_contra hd
    have hαl := hα (Or.inr hd)
    obtain ⟨P1, hP1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.dvd_prod_pow (fun j => τ (X j)) δ l hd
    obtain ⟨P2, hP2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.dvd_prod_pow (fun j => τ (X j)) α l hαl
    have e : algebraMap (MvPolynomial (Fin n) ℤ) S1 (∏ j, X j ^ γ j) * 1 =
        algebraMap (MvPolynomial (Fin n) ℤ) S1 (C (p : ℤ)) * hh +
          algebraMap (MvPolynomial (Fin n) ℤ) S1 (X l) * (r * P1 - hh * P2 * g1) := by
      rw [hmon, ham, ham, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.map_C_natCast]
      rw [hFF, hP1, hP2] at h
      linear_combination h
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.mem_span_pair_of_algebraMap_mul_eq (∏ j, X j ^ γ j) (C (p : ℤ)) (X l)
      (fun a b1 b2 hab => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.mem_span_C_X_of_prod_X_pow_mul_eq p l γ hg a b1 b2 hab) e
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 (hspan h1))
  · refine ⟨?_, hd⟩
    by_contra hg
    have hαl := hα (Or.inl hg)
    obtain ⟨P1, hP1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.dvd_prod_pow (fun j => τ (X j)) γ l hg
    obtain ⟨P2, hP2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.dvd_prod_pow (fun j => τ (X j)) α l hαl
    have e : algebraMap (MvPolynomial (Fin n) ℤ) S1 (∏ j, X j ^ δ j) * r =
        algebraMap (MvPolynomial (Fin n) ℤ) S1 (C (p : ℤ)) * (-hh) +
          algebraMap (MvPolynomial (Fin n) ℤ) S1 (X l) * (P1 + hh * P2 * g1) := by
      rw [hmon, ham, ham, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.map_C_natCast]
      rw [hFF, hP1, hP2] at h
      linear_combination -h
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.mem_span_pair_of_algebraMap_mul_eq (∏ j, X j ^ δ j) (C (p : ℤ)) (X l)
      (fun a b1 b2 hab => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.mem_span_C_X_of_prod_X_pow_mul_eq p l δ hd a b1 b2 hab) e
    exact hr (hspan h1)

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.ExponentsOfMonomialDifference
