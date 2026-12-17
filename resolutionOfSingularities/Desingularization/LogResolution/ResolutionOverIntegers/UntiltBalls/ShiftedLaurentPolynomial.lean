import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ResidueClassAvoidance
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPointLaurent

open NNReal Cardinal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem infinite_resClasses (V : PerfectCompleteValuation p O) : ℵ₀ ≤ #(ResClasses V) := by
  classical
  rw [Cardinal.aleph0_le_mk_iff]
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite (ResClasses V)
  obtain ⟨w, hw⟩ := V.res_infinite (Finset.univ.image fun c : ResClasses V => c.2.choose)
  let c : ResClasses V :=
    (⟨{y | V.v (y - w) < 1}, w, rfl⟩ : {s : Set O // ∃ x, s = {y | V.v (y - x) < 1}})
  have h1 := hw c.2.choose (Finset.mem_image_of_mem _ (Finset.mem_univ c))
  have hm : w ∈ c.1 := by
    show V.v (w - w) < 1
    rw [sub_self, map_zero]
    exact zero_lt_one
  rw [c.2.choose_spec] at hm
  have h2 : V.v (w - c.2.choose) < 1 := hm
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem card_sigma_lt_card_resClasses (V : PerfectCompleteValuation p O) {ι : Type u} {C : Type} [Countable C] (s : ι → Finset C)
    (hcard : #ι < #(ResClasses V)) : #(Σ i, ↥(s i)) < #(ResClasses V) := by
  rcases finite_or_infinite ι with hι | hι
  · exact (Cardinal.lt_aleph0_of_finite _).trans_le (infinite_resClasses V)
  · have hinj : #(Σ i, ↥(s i)) ≤ #(ι × C) := by
      refine Cardinal.mk_le_of_injective (f := fun t => (t.1, t.2.1)) ?_
      rintro ⟨i, J, hJ⟩ ⟨i', J', hJ'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    refine hinj.trans_lt (lt_of_le_of_lt ?_ hcard)
    rw [Cardinal.mk_prod, Cardinal.lift_uzero]
    have hC : Cardinal.lift.{u} #C ≤ ℵ₀ := Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0
    refine (Cardinal.mul_le_max_of_aleph0_le_left (Cardinal.aleph0_le_mk ι)).trans ?_
    exact max_le le_rfl (hC.trans (Cardinal.aleph0_le_mk ι))

noncomputable def shiftedLaurentPoly {l : ℕ} (S : Finset (Fin l →₀ ℤ)) (a : (Fin l →₀ ℤ) → O) :
    MvPolynomial (Fin l) O :=
  ∑ J ∈ S, MvPolynomial.monomial (shiftedExponent S J) (a J)

theorem coeff_shiftedLaurentPoly_shiftedExponent {l : ℕ} (S : Finset (Fin l →₀ ℤ)) (a : (Fin l →₀ ℤ) → O) {J0 : Fin l →₀ ℤ}
    (hJ0 : J0 ∈ S) : (shiftedLaurentPoly S a).coeff (shiftedExponent S J0) = a J0 := by
  classical
  simp only [shiftedLaurentPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single J0 (fun J hJ hne => if_neg (fun h => hne (shiftedExponent_injOn S hJ hJ0 h)))
    (fun h => absurd hJ0 h), if_pos rfl]

theorem v_eval_shiftedLaurentPoly (V : PerfectCompleteValuation p O) {l : ℕ} (S : Finset (Fin l →₀ ℤ)) (a : (Fin l →₀ ℤ) → O)
    (γ : Fin l → Oˣ) : V.v (MvPolynomial.eval (fun i => (γ i : O)) (shiftedLaurentPoly S a)) =
      V.v (∑ J ∈ S, a J * ((∏ i, γ i ^ J i : Oˣ) : O)) := by
  have hid : MvPolynomial.eval (fun i => (γ i : O)) (shiftedLaurentPoly S a) =
      (∑ J ∈ S, a J * ((∏ i, γ i ^ J i : Oˣ) : O)) * ((∏ i, γ i ^ (exponentShift S i : ℤ) : Oˣ) : O) := by
    simp only [shiftedLaurentPoly, map_sum, MvPolynomial.eval_monomial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [mul_assoc, ← Units.val_mul, ← Finset.prod_mul_distrib]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show shiftedExponent S J i = (J i + (exponentShift S i : ℤ)).toNat by simp [shiftedExponent], ← zpow_add]
    conv_rhs => rw [← Int.toNat_of_nonneg (add_exponentShift_nonneg S hJ i)]
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hid, map_mul, v_units_eq_one, mul_one]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPointLaurent
