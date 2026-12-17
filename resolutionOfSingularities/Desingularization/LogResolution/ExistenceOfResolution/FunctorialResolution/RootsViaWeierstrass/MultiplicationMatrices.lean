import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.MultiplicationMatrices
section

open Polynomial

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix {R : Type*} [CommRing R] (P r : R[X]) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => ((r * X ^ (j : ℕ)) %ₘ P).coeff i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P r : R[X])
    (hP : P.Monic) (n : ℕ) : f.mapMatrix (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix P r n) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix (P.map f) (r.map f) n := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix]
  rw [← coeff_map, map_modByMonic f hP, Polynomial.map_mul, Polynomial.map_pow, map_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix_C {R : Type*} [CommRing R] (P : R[X]) (hP : P.Monic) (n : ℕ)
    (hn : P.natDegree = n) (c : R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix P (C c) n = c • (1 : Matrix (Fin n) (Fin n) R) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  ext i j
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hdeg : (C c * X ^ (j : ℕ)).degree < P.degree := by
    rw [degree_eq_natDegree hP.ne_zero, hn]
    calc (C c * X ^ (j : ℕ)).degree ≤ ((j : ℕ) : WithBot ℕ) := degree_C_mul_X_pow_le _ _
      _ < (n : WithBot ℕ) := by exact_mod_cast j.2
  rw [(modByMonic_eq_self_iff hP).2 hdeg, coeff_C_mul_X_pow]
  by_cases h : i = j
  · subst h; simp
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [h, h']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.det_multiplicationMatrix_C {R : Type*} [CommRing R] (P : R[X]) (hP : P.Monic) (n : ℕ)
    (hn : P.natDegree = n) (c : R) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix P (C c) n).det = c ^ n := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix_C P hP n hn c, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_common_root_of_dvd_mul {R : Type*} [CommRing R] [IsDomain R]
    (hR : ∀ f : R[X], f.Monic → 0 < f.natDegree → ∃ x, f.eval x = 0) :
    ∀ (n : ℕ) (P r s : R[X]), P.Monic → P.natDegree = n → s ≠ 0 → s.natDegree < n →
      P ∣ r * s → ∃ x, P.eval x = 0 ∧ r.eval x = 0 := by
  intro n
  induction n with
  | zero => intro P r s _ _ _ hs; omega
  | succ n ih =>
    intro P r s hP hn hs0 hs hdvd
    obtain ⟨x1, hx1⟩ := hR P hP (by omega)
    by_cases hr : r.eval x1 = 0
    · exact ⟨x1, hx1, hr⟩
    have hroot : P.IsRoot x1 := hx1
    set Q := P /ₘ (X - C x1) with hQ
    have hPQ : (X - C x1) * Q = P := mul_divByMonic_eq_iff_isRoot.2 hroot
    have hQm : Q.Monic := (monic_X_sub_C x1).of_mul_monic_left (hPQ ▸ hP)
    have hQn : Q.natDegree = n := by
      have := (monic_X_sub_C x1).natDegree_mul hQm
      rw [hPQ, hn, natDegree_X_sub_C] at this
      omega
    have hpr : Prime (X - C x1) := prime_X_sub_C x1
    have h1 : (X - C x1) ∣ r * s := (Dvd.intro Q hPQ).trans hdvd
    rcases hpr.dvd_or_dvd h1 with h2 | h2
    · exact absurd (dvd_iff_isRoot.1 h2) hr
    obtain ⟨s', rfl⟩ := h2
    have hs'0 : s' ≠ 0 := by rintro rfl; simp at hs0
    have hs' : s'.natDegree < n := by
      rw [natDegree_mul (X_sub_C_ne_zero x1) hs'0, natDegree_X_sub_C] at hs
      omega
    have hd' : Q ∣ r * s' := by
      rw [← hPQ, show r * ((X - C x1) * s') = (X - C x1) * (r * s') by ring] at hdvd
      exact (mul_dvd_mul_iff_left (X_sub_C_ne_zero x1)).1 hdvd
    obtain ⟨x, hxQ, hxr⟩ := ih Q r s' hQm hQn hs'0 hs' hd'
    refine ⟨x, ?_, hxr⟩
    rw [← hPQ, eval_mul, hxQ, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.dvd_mul_of_mulVec_eq_zero {R : Type*} [CommRing R] [Nontrivial R] (P r : R[X]) (hP : P.Monic) (n : ℕ)
    (hn : P.natDegree = n) (v : Fin n → R) (hv : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix P r n).mulVec v = 0) :
    P ∣ r * ∑ j : Fin n, C (v j) * X ^ (j : ℕ) := by
  rw [← modByMonic_eq_zero_iff_dvd hP]
  have h1 : r * ∑ j : Fin n, C (v j) * X ^ (j : ℕ) = ∑ j : Fin n, v j • (r * X ^ (j : ℕ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_C_mul]; ring
  rw [h1, ← modByMonicHom_apply, map_sum]
  simp_rw [map_smul, modByMonicHom_apply]
  ext i
  rw [finsetSum_coeff, coeff_zero]
  simp only [Polynomial.coeff_smul, smul_eq_mul]
  by_cases hi : i < n
  · have := congrFun hv ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [coeff_eq_zero_of_degree_lt, mul_zero]
    calc ((r * X ^ (j : ℕ)) %ₘ P).degree < P.degree := degree_modByMonic_lt _ hP
      _ = (n : WithBot ℕ) := by rw [degree_eq_natDegree hP.ne_zero, hn]
      _ ≤ (i : WithBot ℕ) := by exact_mod_cast (not_lt.1 hi)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_common_root_of_det_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    (hR : ∀ f : R[X], f.Monic → 0 < f.natDegree → ∃ x, f.eval x = 0) (P r : R[X]) (hP : P.Monic)
    (n : ℕ) (hn : P.natDegree = n) (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.multiplicationMatrix P r n).det = 0) :
    ∃ x, P.eval x = 0 ∧ r.eval x = 0 := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  set s := ∑ j : Fin n, C (v j) * X ^ (j : ℕ) with hsdef
  have hcoeff : ∀ j : Fin n, s.coeff j = v j := by
    intro j
    simp [s, Fin.val_inj]
  have hs0 : s ≠ 0 := by
    intro h
    apply hv0
    funext j
    rw [← hcoeff j, h, coeff_zero]
    rfl
  have hsdeg : s.natDegree < n := (natDegree_lt_iff_degree_lt hs0).2 (degree_sum_fin_lt _)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_common_root_of_dvd_mul hR n P r s hP hn hs0 hsdeg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.dvd_mul_of_mulVec_eq_zero P r hP n hn v hv)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.MultiplicationMatrices
