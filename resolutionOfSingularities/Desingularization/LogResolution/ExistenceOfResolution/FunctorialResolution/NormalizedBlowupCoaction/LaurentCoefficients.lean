import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.LaurentCoefficients
open Polynomial LaurentPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.toLaurent_map {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S) (f : R[X]) :
    toLaurent (f.map ψ) = AddMonoidAlgebra.mapRingHom ℤ ψ (toLaurent f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [Polynomial.map_add, map_add, hf, hg, map_add, map_add]
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.toLaurent_C_mul_T, Polynomial.toLaurent_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.mapRingHom_single]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_toLaurent_natCast {R : Type u} [CommRing R] (f : R[X]) (n : ℕ) :
    (toLaurent f).coeff (n : ℤ) = f.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_toLaurent_neg {R : Type u} [CommRing R] (f : R[X]) (m : ℤ) (hm : m < 0) :
    (toLaurent f).coeff m = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨n, rfl⟩
  have : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  exact absurd hm (not_lt.mpr this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_polynomial_shift {R : Type u} [CommRing R] (f : LaurentPolynomial R) {a : ℕ} {P : R[X]}
    (hP : toLaurent P = f * T a) (b : ℕ) (hab : a ≤ b) : ∃ Q : R[X], toLaurent Q = f * T b := by
  refine ⟨P * X ^ (b - a), ?_⟩
  rw [map_mul, hP, map_pow, Polynomial.toLaurent_X, T_pow, mul_assoc, ← T_add]
  congr 2
  push_cast [Nat.cast_sub hab]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_common_shift {R : Type u} [CommRing R] (s : Finset ℕ) (f : ℕ → LaurentPolynomial R) :
    ∃ M : ℕ, ∀ i ∈ s, ∀ b, M ≤ b → ∃ Q : R[X], toLaurent Q = f i * T b := by
  classical
  choose n P hP using fun i => exists_T_pow (f i)
  exact ⟨s.sup n, fun i hi b hb => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_polynomial_shift (f i) (hP i) b ((Finset.le_sup hi).trans hb)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_isIntegralElem {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S) (x : LaurentPolynomial S)
    (hx : (AddMonoidAlgebra.mapRingHom ℤ ψ).IsIntegralElem x) (l : ℤ) : ψ.IsIntegralElem (x.coeff l) := by
  classical
  obtain ⟨p, hpm, hp⟩ := hx
  obtain ⟨M1, hM1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_common_shift (Finset.range (p.natDegree + 1)) p.coeff
  obtain ⟨M0, y0, hy0⟩ := exists_T_pow x
  set M := M0 + M1 with hM
  obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_polynomial_shift x hy0 M (by omega)
  set q := p.scaleRoots (T (M : ℤ) : LaurentPolynomial R) with hq
  have hql : q ∈ Polynomial.lifts (toLaurent : R[X] →+* LaurentPolynomial R) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [hq, Polynomial.coeff_scaleRoots]
    by_cases hi : i ≤ p.natDegree
    · by_cases hin : i = p.natDegree
      · subst hin
        rw [hpm.coeff_natDegree, Nat.sub_self, pow_zero, one_mul]
        exact ⟨1, map_one _⟩
      · have hi' : i ∈ Finset.range (p.natDegree + 1) := Finset.mem_range.mpr (by omega)
        obtain ⟨Q, hQ⟩ := hM1 i hi' (M * (p.natDegree - i)) (by
          have : 1 ≤ p.natDegree - i := by omega
          nlinarith)
        refine ⟨Q, ?_⟩
        rw [hQ, T_pow]
        congr 2
        push_cast
        ring
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      exact ⟨0, map_zero _⟩
  have hqm : q.Monic := (Polynomial.monic_scaleRoots_iff _).mpr hpm
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hql hqm
  have hq0 : Polynomial.eval₂ (AddMonoidAlgebra.mapRingHom ℤ ψ) (x * T (M : ℤ)) q = 0 := by
    have := Polynomial.scaleRoots_eval₂_mul (AddMonoidAlgebra.mapRingHom ℤ ψ) x
      (T (M : ℤ) : LaurentPolynomial R) (p := p)
    rw [hp, mul_zero] at this
    have hTM : AddMonoidAlgebra.mapRingHom ℤ ψ (T (M : ℤ) : LaurentPolynomial R) = T (M : ℤ) := by
      rw [T, AddMonoidAlgebra.mapRingHom_single, map_one]; rfl
    rw [hTM, mul_comm] at this
    exact this
  have hc : (toLaurent : S[X] →+* LaurentPolynomial S).comp (Polynomial.mapRingHom ψ) =
      (AddMonoidAlgebra.mapRingHom ℤ ψ).comp toLaurent := by
    exact RingHom.ext fun f => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.toLaurent_map ψ f
  have hQ0 : Polynomial.eval₂ (Polynomial.mapRingHom ψ) y Q = 0 := by
    apply Polynomial.toLaurent_injective
    rw [map_zero, Polynomial.hom_eval₂, hc, hy, ← Polynomial.eval₂_map, hQ, hq0]
  let _ := ψ.toAlgebra
  let _ : Algebra R[X] S[X] := Polynomial.algebra R S
  have hAM : algebraMap R[X] S[X] = Polynomial.mapRingHom ψ := by
    apply Polynomial.ringHom_ext
    · intro a; simp [RingHom.algebraMap_toAlgebra]
    · simp
  have hyi : IsIntegral R[X] y := ⟨Q, hQm, by rw [hAM]; exact hQ0⟩
  have hxl : x.coeff l = (toLaurent y).coeff (l + M) := by
    rw [hy, T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]; congr 1; ring
  rw [hxl]
  by_cases hl : 0 ≤ l + M
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hl
    rw [hk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_toLaurent_natCast]
    exact hyi.coeff k
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_toLaurent_neg y _ (by omega)]
    exact ⟨Polynomial.X, Polynomial.monic_X, by simp⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.LaurentCoefficients
