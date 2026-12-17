import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ResidueFieldMap
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {C : Subring P}
  {D : ℕ → C → C}

def logDerivative (hD : IsGaussValuation K' C D) (m : ℕ) (x : ball C) : ball C := ⟨D m x, (hD.le m x x.2).1⟩

lemma coe_delta (hD : IsGaussValuation K' C D) (m : ℕ) (x : ball C) : ((logDerivative hD m x : C) : P) = (D m x : P) := rfl

lemma delta_congr (hD : IsGaussValuation K' C D) (m : ℕ) (x y : ball C) (h : ‖((x : C) : P) - ((y : C) : P)‖ < 1) :
    ‖((logDerivative hD m x : C) : P) - ((logDerivative hD m y : C) : P)‖ < 1 := by
  set w : C := (x : C) - (y : C) with hw
  have hw' : ‖(w : P)‖ < 1 := h
  have h1 := hD.add m w y hw'.le y.2
  have hwy : w + (y : C) = x := sub_add_cancel _ _
  rw [hwy] at h1
  have h2 := (hD.le m w hw'.le).2 hw'
  rw [coe_delta, coe_delta]
  have : (D m x : P) - (D m y : P) = ((D m x - D m w - D m y : C) : P) + (D m w : P) := by
    push_cast; ring
  rw [this]; exact (norm_add _ _).trans_lt (max_lt h1 h2)

noncomputable def representative (yb : ball C ⧸ smallIdeal C) : ball C :=
  Classical.choose (Ideal.Quotient.mk_surjective yb)

lemma mk_out (yb : ball C ⧸ smallIdeal C) : Ideal.Quotient.mk (smallIdeal C) (representative yb) = yb :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective yb)

noncomputable def derivation (hD : IsGaussValuation K' C D) (m : ℕ) (yb : ball C ⧸ smallIdeal C) : ball C ⧸ smallIdeal C :=
  Ideal.Quotient.mk (smallIdeal C) (logDerivative hD m (representative yb))

lemma delta_mk (hD : IsGaussValuation K' C D) (m : ℕ) (x : ball C) :
    derivation hD m (Ideal.Quotient.mk (smallIdeal C) x) = Ideal.Quotient.mk (smallIdeal C) (logDerivative hD m x) :=
  (mk_eq_iff _ _).mpr (delta_congr hD m _ _ ((mk_eq_iff _ _).mp (mk_out _)))

lemma delta_finite (hD : IsGaussValuation K' C D) (yb : ball C ⧸ smallIdeal C) :
    (Function.support (fun m => derivation hD m yb)).Finite := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective yb
  obtain ⟨M, hM⟩ := hD.fin x x.2
  refine (Set.finite_Iic M).subset fun m hm => ?_
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  exact hm (by show derivation hD m _ = 0; rw [delta_mk, mk_eq_zero_iff]; exact hM m h)

noncomputable def baseCoefficient (hD : IsGaussValuation K' C D) (yb : ball C ⧸ smallIdeal C) : Polynomial (ball C ⧸ smallIdeal C) :=
  ∑ m ∈ (delta_finite hD yb).toFinset, Polynomial.monomial m (derivation hD m yb)

lemma coeff_gammaZero (hD : IsGaussValuation K' C D) (yb : ball C ⧸ smallIdeal C) (m : ℕ) :
    (baseCoefficient hD yb).coeff m = derivation hD m yb := by
  classical
  rw [baseCoefficient, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
    exact h.symm

lemma delta_zero_eq (hD : IsGaussValuation K' C D) (yb : ball C ⧸ smallIdeal C) : derivation hD 0 yb = yb := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective yb
  rw [delta_mk]; congr 1; exact Subtype.ext (hD.zero x)

lemma delta_const (hD : IsGaussValuation K' C D) (h : K'.toSubring ≤ C) (c : ball K'.toSubring) (m : ℕ) :
    derivation hD m (Ideal.Quotient.mk (smallIdeal C) (inclusion K' C h c)) =
      if m = 0 then Ideal.Quotient.mk (smallIdeal C) (inclusion K' C h c) else 0 := by
  split_ifs with hm
  · rw [hm, delta_zero_eq]
  · rw [delta_mk, mk_eq_zero_iff, coe_delta]
    exact hD.base m _ (Nat.pos_of_ne_zero hm) (c : K'.toSubring).2 c.2

lemma gammaZero_const (hD : IsGaussValuation K' C D) (h : K'.toSubring ≤ C) (c : ball K'.toSubring) :
    baseCoefficient hD (Ideal.Quotient.mk (smallIdeal C) (inclusion K' C h c)) =
      Polynomial.C (Ideal.Quotient.mk (smallIdeal C) (inclusion K' C h c)) := by
  ext m; rw [coeff_gammaZero, delta_const hD h, Polynomial.coeff_C]

lemma gammaZero_one (hD : IsGaussValuation K' C D) (h : K'.toSubring ≤ C) : baseCoefficient hD 1 = 1 := by
  have := gammaZero_const hD h 1
  rwa [map_one, map_one, Polynomial.C_1] at this

lemma gammaZero_zero (hD : IsGaussValuation K' C D) : baseCoefficient hD 0 = 0 := by
  ext m
  rw [coeff_gammaZero, Polynomial.coeff_zero]
  conv_lhs => rw [← map_zero (Ideal.Quotient.mk (smallIdeal C))]
  rw [delta_mk, mk_eq_zero_iff, coe_delta]
  exact (hD.le m 0 (by simp)).2 (by simp)

lemma gammaZero_add (hD : IsGaussValuation K' C D) (xb yb : ball C ⧸ smallIdeal C) :
    baseCoefficient hD (xb + yb) = baseCoefficient hD xb + baseCoefficient hD yb := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xb
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective yb
  ext m
  rw [Polynomial.coeff_add, coeff_gammaZero, coeff_gammaZero, coeff_gammaZero, ← map_add, delta_mk, delta_mk, delta_mk,
    ← map_add, mk_eq_iff]
  have h1 := hD.add m x y x.2 y.2
  have e : ((x + y : ball C) : C) = (x : C) + (y : C) := rfl
  rw [coe_delta, e]
  have : ((logDerivative hD m x + logDerivative hD m y : ball C) : C) = D m x + D m y := rfl
  rw [this]
  push_cast at h1 ⊢
  rwa [sub_add_eq_sub_sub]

lemma gammaZero_mul (hD : IsGaussValuation K' C D) (xb yb : ball C ⧸ smallIdeal C) :
    baseCoefficient hD (xb * yb) = baseCoefficient hD xb * baseCoefficient hD yb := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xb
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective yb
  ext m
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_gammaZero,
    ← map_mul, delta_mk]
  simp only [coeff_gammaZero, delta_mk]
  simp only [← map_mul, ← map_sum]
  rw [mk_eq_iff]
  have h1 := hD.mul m x y x.2 y.2
  have e : ((x * y : ball C) : C) = (x : C) * (y : C) := rfl
  rw [coe_delta, e]
  push_cast at h1 ⊢
  exact h1

lemma delta_iterate (hD : IsGaussValuation K' C D) (yb : ball C ⧸ smallIdeal C) (l m : ℕ) :
    derivation hD l (derivation hD m yb) = ((l + m).choose l : ball C ⧸ smallIdeal C) * derivation hD (l + m) yb := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective yb
  rw [delta_mk, delta_mk, delta_mk, ← map_natCast (Ideal.Quotient.mk (smallIdeal C)), ← map_mul, mk_eq_iff]
  have h1 := hD.iter l m x x.2
  rw [coe_delta]
  have : (((((l + m).choose l : ball C) * logDerivative hD (l + m) x : ball C) : C) : P) =
      (((l + m).choose l : C) : P) * (D (l + m) x : P) := by
    push_cast; rfl
  rw [this]
  push_cast at h1 ⊢
  exact h1
end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation
