import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomials
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.CoordinateExponents
section

open Polynomial

section
variable {K : Type*} [Field K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.exists_unit_prod_pow_eq {ι : Type*} [Fintype ι] {N : ℕ} (f : ι → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N) (e c : ι → ℕ)
    (he : ∀ k, ∃ u : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N)ˣ, f k = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N) ^ e k * (u : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N)) :
    ∃ u : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N)ˣ, ∏ k, f k ^ c k = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N) ^ (∑ k, e k * c k) * (u : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N) := by
  choose u hu using he
  refine ⟨∏ k, u k ^ c k, ?_⟩
  simp_rw [hu, mul_pow, ← pow_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp [Units.coe_prod]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.eq_pow_of_coordinate_eq_zero {n' : ℕ} {S' : Type*} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (ρ : S' →+* K) (w : Fin n' → ℕ)
    (N : ℕ) (ψ : S' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N)
    (hψ : ∀ m, ψ (C'.coord m) = Ideal.Quotient.mk _ (Polynomial.C (ρ (C'.coord m)) + X ^ w m)) (k : Fin n')
    (h0 : ρ (C'.coord k) = 0) : ψ (C'.coord k) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N) ^ w k * ((1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N) := by
  rw [hψ, h0]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.exists_unit_of_coordinate_ne_zero {n' : ℕ} {S' : Type*} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (ρ : S' →+* K) (w : Fin n' → ℕ)
    (hw : ∀ m, 1 ≤ w m) (N : ℕ) (ψ : S' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N)
    (hψ : ∀ m, ψ (C'.coord m) = Ideal.Quotient.mk _ (Polynomial.C (ρ (C'.coord m)) + X ^ w m)) (k : Fin n')
    (h0 : ρ (C'.coord k) ≠ 0) : ∃ u : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N)ˣ, ψ (C'.coord k) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N) ^ 0 * (u : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N) := by
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ N}) (Polynomial.C (ρ (C'.coord k))) +
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX N : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K N) ^ w k * 1) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.isNilpotent_truncatedX_pow_mul N (w k) (hw k) 1).isUnit_add_left_of_commute
      (((isUnit_iff_ne_zero.mpr h0).map Polynomial.C).map (Ideal.Quotient.mk _)) (Commute.all _ _)
  refine ⟨hu.unit, ?_⟩
  rw [pow_zero, one_mul, IsUnit.unit_spec, hψ, mul_one]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.exists_exponent_pos_of_coordinate_eq_zero {p n n' : ℕ} {S S' : Type*} [CommRing S] [CommRing S'] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
    {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (ρ : S' →+* K) (l : Fin n') (hl : l ∈ C'.xs)
    (hρl : ρ (C'.coord l) = 0) : ∃ i ∈ C.xs, 1 ≤ L.a i l := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨M, hM⟩ : ∃ M, M = C'.α l + 1 := ⟨_, rfl⟩
  have hαl : 1 ≤ C'.α l := C'.α_pos l hl
  let w : Fin n' → ℕ := fun k => if k = l then 1 else M
  have hw : ∀ k, 1 ≤ w k := by
    intro k
    simp only [w]
    split_ifs <;> omega
  let e : Fin n' → ℕ := fun k => if ρ (C'.coord k) = 0 then w k else 0
  let E : Fin n → ℕ := fun i => if i ∈ C.xs then ∑ k, e k * L.a i k else 0
  obtain ⟨D1, hD1⟩ : ∃ D, D = ∑ i, E i * C.α i := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D, D = ∑ k, e k * C'.α k := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.exists_hom_to_truncated_of_weights C' ρ w hw (D1 + D2 + 1) (by omega)
  have hfac : ∀ k, ∃ u : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K (D1 + D2 + 1))ˣ,
      ψ (C'.coord k) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX (D1 + D2 + 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K (D1 + D2 + 1)) ^ e k * (u : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K (D1 + D2 + 1)) := by
    intro k
    by_cases h0 : ρ (C'.coord k) = 0
    · exact ⟨1, by simp only [e, if_pos h0]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.eq_pow_of_coordinate_eq_zero C' ρ w _ ψ hψ k h0⟩
    · simp only [e, if_neg h0]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.exists_unit_of_coordinate_ne_zero C' ρ w hw _ ψ hψ k h0
  have hF : ∀ i, ∃ u : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K (D1 + D2 + 1))ˣ,
      (if i ∈ C.xs then ψ (L.Φ (C.coord i)) else 1) =
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX (D1 + D2 + 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K (D1 + D2 + 1)) ^ E i * (u : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K (D1 + D2 + 1)) := by
    intro i
    by_cases hi : i ∈ C.xs
    · obtain ⟨u1, hu1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.exists_unit_prod_pow_eq (fun k => ψ (C'.coord k)) e (L.a i) hfac
      refine ⟨u1 * ((L.u_unit i).map ψ).unit, ?_⟩
      simp only [if_pos hi, E, L.hx i hi, map_mul, map_prod, map_pow, Units.val_mul, IsUnit.unit_spec]
      rw [hu1, mul_assoc]
    · exact ⟨1, by simp [hi, E]⟩
  obtain ⟨U1, hU1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.exists_unit_prod_pow_eq _ E C.α hF
  obtain ⟨U2, hU2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.exists_unit_prod_pow_eq (fun k => ψ (C'.coord k)) e C'.α hfac
  rw [← hD1] at hU1
  rw [← hD2] at hU2
  have h1 : ψ (L.Φ (∏ i, C.coord i ^ C.α i)) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX (D1 + D2 + 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K (D1 + D2 + 1)) ^ D1 * (U1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K (D1 + D2 + 1)) := by
    rw [← hU1, map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_pow, map_pow]
    by_cases hi : i ∈ C.xs
    · simp [hi]
    · simp [hi, C.α_zero i hi]
  have h2 : ψ (L.Φ (∏ i, C.coord i ^ C.α i)) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.truncatedX (D1 + D2 + 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K (D1 + D2 + 1)) ^ D2 * ((U2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.TruncatedPolynomial K (D1 + D2 + 1)) * ψ L.wπ) := by
    rw [L.hπ, map_mul, map_prod, ← mul_assoc]
    simp_rw [map_pow]
    rw [hU2]
  have hD : D1 = D2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.exponent_eq_of_pow_mul_unit_eq U1.isUnit (U2.isUnit.mul (L.wπ_unit.map ψ)) (by omega) (by omega)
    (h1.symm.trans h2)
  have hdvd1 : M ∣ D1 := by
    rw [hD1]
    refine Finset.dvd_sum fun i _ => ?_
    simp only [E]
    split_ifs with hi
    · refine Dvd.dvd.mul_right (Finset.dvd_sum fun k _ => ?_) _
      by_cases hk : k = l
      · subst hk
        have : L.a i k = 0 := by have := hcon i hi; omega
        rw [this, mul_zero]
        exact dvd_zero _
      · simp only [e, w, hk, if_false]
        split_ifs
        · exact Dvd.intro _ rfl
        · simp
    · simp
  have hrest : M ∣ ∑ k ∈ Finset.univ.erase l, e k * C'.α k := by
    refine Finset.dvd_sum fun k hk => ?_
    have hk' : k ≠ l := Finset.ne_of_mem_erase hk
    simp only [e, w, hk', if_false]
    split_ifs
    · exact Dvd.intro _ rfl
    · simp
  have hel : e l = 1 := by simp [e, w, hρl]
  rw [hD2, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), hel, one_mul] at hD
  rw [hD] at hdvd1
  have : M ∣ C'.α l := (Nat.dvd_add_left hrest).mp hdvd1
  have := Nat.le_of_dvd (by omega) this
  omega

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.CoordinateExponents
