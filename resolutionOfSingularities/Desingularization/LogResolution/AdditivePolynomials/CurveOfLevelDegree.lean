import Desingularization.LogResolution.AdditivePolynomials.StabilizerCurveLevelExistence
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem infinite_of_isSepClosed (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    [IsSepClosed κ] : Infinite κ := by
  by_contra hinf
  rw [not_infinite_iff_finite] at hinf
  letI := Fintype.ofFinite κ
  set q := Fintype.card κ with hq
  have hq2 : 1 < q := Fintype.one_lt_card
  have hqC : (q : κ) = 0 := FiniteField.cast_card_eq_zero κ
  have hqP : (q : Polynomial κ) = 0 := by rw [← Polynomial.C_eq_natCast, hqC, map_zero]
  let f : Polynomial κ := Polynomial.X ^ q - Polynomial.X - 1
  have hsep : f.Separable := by
    refine ⟨0, -1, ?_⟩
    simp only [f, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      Polynomial.derivative_one, hqC, hqP, map_zero, zero_mul, Polynomial.C_eq_natCast]
    ring
  have hdeg : f.degree ≠ 0 := by
    intro h
    have h2 := congrArg (fun g => g.coeff q) (Polynomial.eq_C_of_degree_eq_zero h)
    have hq1 : q ≠ 1 := by omega
    have hq0 : q ≠ 0 := by omega
    simp [f, Polynomial.coeff_X, Polynomial.coeff_one, hq0, Ne.symm hq1, Ne.symm hq0] at h2
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root f hdeg hsep
  have hx' : x ^ q - x - 1 = 0 := by simpa [f] using hx
  rw [hq, FiniteField.pow_card, sub_self, zero_sub, neg_eq_zero] at hx'
  exact one_ne_zero hx'

theorem map_coeff_zero_eq_map_constantCoeff {F : Type u} [CommRing F] (c : Matrix (Fin m) (Fin m) (Polynomial F)) :
    c.map (fun f => f.coeff 0) = c.map Polynomial.constantCoeff := by
  ext; simp

theorem map_coeff_zero_mul {F : Type u} [CommRing F] (c c' : Matrix (Fin m) (Fin m) (Polynomial F)) :
    (c * c').map (fun f => f.coeff 0) = c.map (fun f => f.coeff 0) * c'.map (fun f => f.coeff 0) := by
  rw [map_coeff_zero_eq_map_constantCoeff, map_coeff_zero_eq_map_constantCoeff, map_coeff_zero_eq_map_constantCoeff, Matrix.map_mul]

theorem map_coeff_zero_inv {F : Type u} [CommRing F] {c : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hc : IsLowerUnitriangular c) : (c⁻¹).map (fun f => f.coeff 0) = (c.map (fun f => f.coeff 0))⁻¹ := by
  rw [map_coeff_zero_eq_map_constantCoeff, map_coeff_zero_eq_map_constantCoeff, map_inv_of_isLowerUnitriangular _ hc]

theorem memUnitriangularStabilizer_map_of_comp_C {κ F : Type u} [Field κ] [CommRing F] {J : Set (MvPolynomial (Fin m) κ)}
    (T : κ →+* F) (f : Polynomial F →+* Polynomial F) (hf : f.comp Polynomial.C = Polynomial.C)
    {c : Matrix (Fin m) (Fin m) (Polynomial F)} (hc : MemUnitriangularStabilizer (Polynomial.C.comp T) J c) :
    MemUnitriangularStabilizer (Polynomial.C.comp T) J (c.map f) := by
  have h := memUnitriangularStabilizer_map _ f J c hc
  rwa [← RingHom.comp_assoc, hf] at h

theorem isLevelAtLeast_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {r : ℕ}
    {c : Matrix (Fin m) (Fin m) R} (hc : IsLevelAtLeast r c) : IsLevelAtLeast r (c.map f) := by
  intro a l h1 h2
  simp [hc a l h1 h2]

def IsCurveOfLevelDegree {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    {F : Type u} [Field F] (T : κ →+* F) (c : Matrix (Fin m) (Fin m) (Polynomial F)) : Prop :=
  MemUnitriangularStabilizer (Polynomial.C.comp T) J c ∧ c.map (fun f => f.coeff 0) = 1 ∧ IsLevelAtLeast S.r c ∧ NatDegreeSubdiagonalLE S.r S.d c

theorem isCurveOfLevelDegree_mul {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    {F : Type u} [Field F] (T : κ →+* F) {c c' : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hc : IsCurveOfLevelDegree S T c) (hc' : IsCurveOfLevelDegree S T c') : IsCurveOfLevelDegree S T (c * c') := by
  refine ⟨memUnitriangularStabilizer_mul _ J hc.1 hc'.1, by rw [map_coeff_zero_mul, hc.2.1, hc'.2.1, one_mul],
    isLevelAtLeast_mul hc.1.1 hc'.1.1 hc.2.2.1 hc'.2.2.1, fun a l h => ?_⟩
  rw [mul_apply_eq_add_of_isLevelAtLeast hc.1.1 hc'.1.1 hc.2.2.1 a l (by have := S.hr; omega) h.le]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (hc.2.2.2 a l h) (hc'.2.2.2 a l h))

theorem isCurveOfLevelDegree_inv {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    (EB : ReducedEchelonBasis J) {F : Type u} [Field F] (T : κ →+* F) {c : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hc : IsCurveOfLevelDegree S T c) : IsCurveOfLevelDegree S T c⁻¹ := by
  refine ⟨memUnitriangularStabilizer_inv_of_isDomain EB _ _ hc.1, by rw [map_coeff_zero_inv hc.1.1, hc.2.1, inv_one],
    isLevelAtLeast_inv hc.1.1 hc.2.2.1, fun a l h => ?_⟩
  rw [inv_apply_eq_neg_of_isLevelAtLeast hc.1.1 hc.2.2.1 a l (by have := S.hr; omega) h.le, Polynomial.natDegree_neg]
  exact hc.2.2.2 a l h

theorem natDegree_le_pred_of_coeff_eq_zero {F : Type u} [CommRing F] {f : Polynomial F} {d : ℕ} (hf : f.natDegree ≤ d)
    (hd : f.coeff d = 0) : f.natDegree ≤ d - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at hf ⊢
  intro N hN
  rcases Nat.lt_or_ge d N with h | h
  · exact hf N h
  · have hN' : N = d := by omega
    rw [hN']
    exact hd

theorem taylor_coeff_of_natDegree_le {F : Type u} [CommRing F] (f : Polynomial F) (y : F) {d : ℕ}
    (hf : f.natDegree ≤ d) : (Polynomial.taylor y f).coeff d = f.coeff d := by
  rw [Polynomial.taylor_coeff]
  have hC : Polynomial.hasseDeriv d f = Polynomial.C (f.coeff d) := by
    ext n
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_C]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [if_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [hC, Polynomial.eval_C]

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
