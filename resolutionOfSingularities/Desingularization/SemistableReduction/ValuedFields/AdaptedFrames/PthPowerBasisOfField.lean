import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PthPowerSubring
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.InseparableMap

open Polynomial

section
variable {R : Type u} [CommRing R] [IsDomain R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

lemma of_field (M : Subring R) (g : R) (hgp : g ^ p ∈ M) (b : Fin p → R) (hb : ∀ j, b j ∈ M)
    (hne : ∃ j, b j ≠ 0) (hrel : ∑ j, b j * g ^ (j : ℕ) = 0) :
    ∃ e ∈ M, e ≠ 0 ∧ e * g ∈ M := by
  classical
  let K := FractionRing R
  let φ := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  have : CharP K p := charP_of_injective_algebraMap hφ p
  let S : Subring K := M.map φ
  let L : Subfield K := Subfield.closure (S : Set K)
  have hal : ∀ y : L, algebraMap L K y = y := fun _ => rfl
  have memL : ∀ y ∈ M, φ y ∈ L := fun y hy => Subfield.subset_closure (Subring.mem_map.2 ⟨y, hy, rfl⟩)
  let x := φ g
  let bb : Fin p → L := fun j => ⟨φ (b j), memL _ (hb j)⟩
  let P : L[X] := ∑ j : Fin p, C (bb j) * X ^ (j : ℕ)
  have hPdeg : P.degree < p := degree_sum_fin_lt bb
  obtain ⟨j0, hj0⟩ := hne
  have hPc : P.coeff j0 = bb j0 := by
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hj; rw [if_neg]; exact fun h => hj (Fin.ext h.symm)
    · simp
  have hP0 : P ≠ 0 := by
    intro h
    have := hPc; rw [h, coeff_zero] at this
    apply hj0; apply hφ
    have := congrArg Subtype.val this
    simpa [bb] using this.symm
  have hPx : aeval x P = 0 := by
    simp only [P, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    have : ∑ j : Fin p, φ (b j) * x ^ (j : ℕ) = φ (∑ j, b j * g ^ (j : ℕ)) := by
      simp [x, map_sum, map_mul, map_pow]
    simpa [bb, hal] using (this.trans (by rw [hrel, map_zero]))
  let xp : L := ⟨φ (g ^ p), memL _ hgp⟩
  have hint : IsIntegral L x := by
    refine ⟨X ^ p - C xp, monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
    simp [xp, x, eval₂_sub, map_pow, hal]
  have hdvd1 : minpoly L x ∣ P := minpoly.dvd L x hPx
  have hdeg1 : (minpoly L x).natDegree < p := by
    have := natDegree_le_of_dvd hdvd1 hP0
    have h2 : P.natDegree < p := by
      rcases Nat.eq_zero_or_pos P.natDegree with h | h
      · rw [h]; exact hp.out.pos
      · exact (natDegree_lt_iff_degree_lt hP0).2 hPdeg
    omega
  have hdvd2 : minpoly L x ∣ X ^ p - C xp :=
    minpoly.dvd L x (by simp [xp, x, map_pow, hal])
  have hdvd3 : (minpoly L x).map (algebraMap L K) ∣ (X - C x) ^ p := by
    have := Polynomial.map_dvd (algebraMap L K) hdvd2
    convert this using 1
    rw [sub_pow_char, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← C_pow]
    simp [xp, x, map_pow, hal]
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow (prime_X_sub_C x) p).1 hdvd3
  have heq : (minpoly L x).map (algebraMap L K) = (X - C x) ^ i :=
    eq_of_monic_of_associated ((minpoly.monic hint).map _) ((monic_X_sub_C x).pow i) hi
  have hni : (minpoly L x).natDegree = i := by
    have := congrArg natDegree heq
    rwa [natDegree_map, (monic_X_sub_C x).natDegree_pow, natDegree_X_sub_C, mul_one] at this
  have hipos : 0 < i := hni ▸ minpoly.natDegree_pos hint
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hc := congrArg (fun q => AddMonoidAlgebra.coeff q k) heq
  simp only [coeff_map] at hc
  rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, Nat.choose_succ_self_right,
    show k + 1 - k = 1 by omega, pow_one] at hc
  have hk : ((k + 1 : ℕ) : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have hxL : x ∈ L := by
    have h1 : -x * ((k + 1 : ℕ) : K) ∈ L := hc ▸ ((minpoly L x).coeff k).2
    have h2 : x = -(-x * ((k + 1 : ℕ) : K)) * ((k + 1 : ℕ) : K)⁻¹ := by
      rw [neg_mul_eq_neg_mul, neg_neg, mul_assoc, mul_inv_cancel₀ hk, mul_one]
    rw [h2]
    exact L.mul_mem (L.neg_mem h1) (L.inv_mem (natCast_mem L _))
  rw [Subfield.mem_closure_iff, Subring.closure_eq] at hxL
  obtain ⟨y1, hy1, y2, hy2, hxy⟩ := hxL
  obtain ⟨m, hm, rfl⟩ := Subring.mem_map.1 hy1
  obtain ⟨e, he, rfl⟩ := Subring.mem_map.1 hy2
  by_cases he0 : e = 0
  · subst he0
    have : g = 0 := by apply hφ; rw [← show x = φ g from rfl, ← hxy]; simp
    exact ⟨1, M.one_mem, one_ne_zero, by simp [this, M.zero_mem]⟩
  · refine ⟨e, he, he0, ?_⟩
    have hφe : φ e ≠ 0 := fun h => he0 (hφ (h.trans (map_zero φ).symm))
    have : φ (e * g) = φ m := by
      rw [map_mul]; change φ e * x = φ m; rw [← hxy, mul_div_assoc', mul_div_cancel_left₀ _ hφe]
    rw [hφ this]; exact hm

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.InseparableMap
