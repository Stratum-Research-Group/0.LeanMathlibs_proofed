import Desingularization.LogResolution.AdditivePolynomials.ResidueMap
universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {C : Subring P}
  {D : ℕ → C → C}

def actionCoeffOnBall (hD : IsLiftedGaAction K' C D) (m : ℕ) (x : unitBall C) : unitBall C := ⟨D m x, (hD.le m x x.2).1⟩

lemma coe_actionCoeffOnBall (hD : IsLiftedGaAction K' C D) (m : ℕ) (x : unitBall C) : ((actionCoeffOnBall hD m x : C) : P) = (D m x : P) := rfl

lemma norm_sub_actionCoeffOnBall_lt_one (hD : IsLiftedGaAction K' C D) (m : ℕ) (x y : unitBall C) (h : ‖((x : C) : P) - ((y : C) : P)‖ < 1) :
    ‖((actionCoeffOnBall hD m x : C) : P) - ((actionCoeffOnBall hD m y : C) : P)‖ < 1 := by
  set w : C := (x : C) - (y : C) with hw
  have hw' : ‖(w : P)‖ < 1 := h
  have h1 := hD.add m w y hw'.le y.2
  have hwy : w + (y : C) = x := sub_add_cancel _ _
  rw [hwy] at h1
  have h2 := (hD.le m w hw'.le).2 hw'
  rw [coe_actionCoeffOnBall, coe_actionCoeffOnBall]
  have : (D m x : P) - (D m y : P) = ((D m x - D m w - D m y : C) : P) + (D m w : P) := by
    push_cast; ring
  rw [this]; exact (norm_add_le_max _ _).trans_lt (max_lt h1 h2)

noncomputable def ballRepresentative (yb : unitBall C ⧸ openUnitBallIdeal C) : unitBall C :=
  Classical.choose (Ideal.Quotient.mk_surjective yb)

lemma mk_ballRepresentative (yb : unitBall C ⧸ openUnitBallIdeal C) : Ideal.Quotient.mk (openUnitBallIdeal C) (ballRepresentative yb) = yb :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective yb)

noncomputable def residueActionCoeff (hD : IsLiftedGaAction K' C D) (m : ℕ) (yb : unitBall C ⧸ openUnitBallIdeal C) : unitBall C ⧸ openUnitBallIdeal C :=
  Ideal.Quotient.mk (openUnitBallIdeal C) (actionCoeffOnBall hD m (ballRepresentative yb))

lemma residueActionCoeff_mk (hD : IsLiftedGaAction K' C D) (m : ℕ) (x : unitBall C) :
    residueActionCoeff hD m (Ideal.Quotient.mk (openUnitBallIdeal C) x) = Ideal.Quotient.mk (openUnitBallIdeal C) (actionCoeffOnBall hD m x) :=
  (mk_eq_mk_iff_norm_sub_lt_one _ _).mpr (norm_sub_actionCoeffOnBall_lt_one hD m _ _ ((mk_eq_mk_iff_norm_sub_lt_one _ _).mp (mk_ballRepresentative _)))

lemma finite_support_residueActionCoeff (hD : IsLiftedGaAction K' C D) (yb : unitBall C ⧸ openUnitBallIdeal C) :
    (Function.support (fun m => residueActionCoeff hD m yb)).Finite := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective yb
  obtain ⟨M, hM⟩ := hD.fin x x.2
  refine (Set.finite_Iic M).subset fun m hm => ?_
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  exact hm (by show residueActionCoeff hD m _ = 0; rw [residueActionCoeff_mk, mk_eq_zero_iff_norm_lt_one]; exact hM m h)

noncomputable def residueActionPolynomial (hD : IsLiftedGaAction K' C D) (yb : unitBall C ⧸ openUnitBallIdeal C) : Polynomial (unitBall C ⧸ openUnitBallIdeal C) :=
  ∑ m ∈ (finite_support_residueActionCoeff hD yb).toFinset, Polynomial.monomial m (residueActionCoeff hD m yb)

lemma coeff_residueActionPolynomial (hD : IsLiftedGaAction K' C D) (yb : unitBall C ⧸ openUnitBallIdeal C) (m : ℕ) :
    (residueActionPolynomial hD yb).coeff m = residueActionCoeff hD m yb := by
  classical
  rw [residueActionPolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
    exact h.symm

lemma residueActionCoeff_zero (hD : IsLiftedGaAction K' C D) (yb : unitBall C ⧸ openUnitBallIdeal C) : residueActionCoeff hD 0 yb = yb := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective yb
  rw [residueActionCoeff_mk]; congr 1; exact Subtype.ext (hD.zero x)

lemma residueActionCoeff_ballInclusion (hD : IsLiftedGaAction K' C D) (h : K'.toSubring ≤ C) (c : unitBall K'.toSubring) (m : ℕ) :
    residueActionCoeff hD m (Ideal.Quotient.mk (openUnitBallIdeal C) (ballInclusion K' C h c)) =
      if m = 0 then Ideal.Quotient.mk (openUnitBallIdeal C) (ballInclusion K' C h c) else 0 := by
  split_ifs with hm
  · rw [hm, residueActionCoeff_zero]
  · rw [residueActionCoeff_mk, mk_eq_zero_iff_norm_lt_one, coe_actionCoeffOnBall]
    exact hD.base m _ (Nat.pos_of_ne_zero hm) (c : K'.toSubring).2 c.2

lemma residueActionPolynomial_ballInclusion (hD : IsLiftedGaAction K' C D) (h : K'.toSubring ≤ C) (c : unitBall K'.toSubring) :
    residueActionPolynomial hD (Ideal.Quotient.mk (openUnitBallIdeal C) (ballInclusion K' C h c)) =
      Polynomial.C (Ideal.Quotient.mk (openUnitBallIdeal C) (ballInclusion K' C h c)) := by
  ext m; rw [coeff_residueActionPolynomial, residueActionCoeff_ballInclusion hD h, Polynomial.coeff_C]

lemma residueActionPolynomial_one (hD : IsLiftedGaAction K' C D) (h : K'.toSubring ≤ C) : residueActionPolynomial hD 1 = 1 := by
  have := residueActionPolynomial_ballInclusion hD h 1
  rwa [map_one, map_one, Polynomial.C_1] at this

lemma residueActionPolynomial_zero (hD : IsLiftedGaAction K' C D) : residueActionPolynomial hD 0 = 0 := by
  ext m
  rw [coeff_residueActionPolynomial, Polynomial.coeff_zero]
  conv_lhs => rw [← map_zero (Ideal.Quotient.mk (openUnitBallIdeal C))]
  rw [residueActionCoeff_mk, mk_eq_zero_iff_norm_lt_one, coe_actionCoeffOnBall]
  exact (hD.le m 0 (by simp)).2 (by simp)

lemma residueActionPolynomial_add (hD : IsLiftedGaAction K' C D) (xb yb : unitBall C ⧸ openUnitBallIdeal C) :
    residueActionPolynomial hD (xb + yb) = residueActionPolynomial hD xb + residueActionPolynomial hD yb := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xb
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective yb
  ext m
  rw [Polynomial.coeff_add, coeff_residueActionPolynomial, coeff_residueActionPolynomial, coeff_residueActionPolynomial, ← map_add, residueActionCoeff_mk, residueActionCoeff_mk, residueActionCoeff_mk,
    ← map_add, mk_eq_mk_iff_norm_sub_lt_one]
  have h1 := hD.add m x y x.2 y.2
  have e : ((x + y : unitBall C) : C) = (x : C) + (y : C) := rfl
  rw [coe_actionCoeffOnBall, e]
  have : ((actionCoeffOnBall hD m x + actionCoeffOnBall hD m y : unitBall C) : C) = D m x + D m y := rfl
  rw [this]
  push_cast at h1 ⊢
  rwa [sub_add_eq_sub_sub]

lemma residueActionPolynomial_mul (hD : IsLiftedGaAction K' C D) (xb yb : unitBall C ⧸ openUnitBallIdeal C) :
    residueActionPolynomial hD (xb * yb) = residueActionPolynomial hD xb * residueActionPolynomial hD yb := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xb
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective yb
  ext m
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_residueActionPolynomial,
    ← map_mul, residueActionCoeff_mk]
  simp only [coeff_residueActionPolynomial, residueActionCoeff_mk]
  simp only [← map_mul, ← map_sum]
  rw [mk_eq_mk_iff_norm_sub_lt_one]
  have h1 := hD.mul m x y x.2 y.2
  have e : ((x * y : unitBall C) : C) = (x : C) * (y : C) := rfl
  rw [coe_actionCoeffOnBall, e]
  push_cast at h1 ⊢
  exact h1

lemma residueActionCoeff_residueActionCoeff (hD : IsLiftedGaAction K' C D) (yb : unitBall C ⧸ openUnitBallIdeal C) (l m : ℕ) :
    residueActionCoeff hD l (residueActionCoeff hD m yb) = ((l + m).choose l : unitBall C ⧸ openUnitBallIdeal C) * residueActionCoeff hD (l + m) yb := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective yb
  rw [residueActionCoeff_mk, residueActionCoeff_mk, residueActionCoeff_mk, ← map_natCast (Ideal.Quotient.mk (openUnitBallIdeal C)), ← map_mul, mk_eq_mk_iff_norm_sub_lt_one]
  have h1 := hD.iter l m x x.2
  rw [coe_actionCoeffOnBall]
  have : (((((l + m).choose l : unitBall C) * actionCoeffOnBall hD (l + m) x : unitBall C) : C) : P) =
      (((l + m).choose l : C) : P) * (D (l + m) x : P) := by
    push_cast; rfl
  rw [this]
  push_cast at h1 ⊢
  exact h1
end

end Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial
