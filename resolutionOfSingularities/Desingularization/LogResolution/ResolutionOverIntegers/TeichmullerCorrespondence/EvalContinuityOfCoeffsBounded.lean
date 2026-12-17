import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoordsUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots
universe u

section
variable {Kf : Type*} [Field Kf] {v : AbsoluteValue Kf ℝ}

theorem eval_lt_one_of_coeff_zero_eq_zero (hna : IsNonarchimedean v) {n : ℕ} (Q : MvPolynomial (Fin n) Kf) (hQ : CoeffsBounded v 1 Q)
    (hQ0 : Q.coeff 0 = 0) (m : Fin n → Kf) (hm : ∀ i, v (m i) < 1) : v (MvPolynomial.eval m Q) < 1 := by
  rw [MvPolynomial.eval_eq]
  apply finset_sum_lt_of_forall_lt hna zero_lt_one
  intro β hβ
  have hβ0 : β ≠ 0 := by
    intro h; rw [h] at hβ; exact (MvPolynomial.mem_support_iff.mp hβ) hQ0
  obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hβ0
    exact ⟨i, by simpa using hi⟩
  have hiS : i ∈ β.support := Finsupp.mem_support_iff.mpr hi
  rw [map_mul, map_prod, ← Finset.mul_prod_erase _ _ hiS]
  have h1 : v (m i ^ β i) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ (v.nonneg _) (hm i) hi
  have h2 : ∏ j ∈ β.support.erase i, v (m j ^ β j) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun j _ => by
      rw [map_pow]; exact pow_le_one₀ (v.nonneg _) (hm j).le
  calc v (Q.coeff β) * (v (m i ^ β i) * ∏ j ∈ β.support.erase i, v (m j ^ β j))
      ≤ 1 * (v (m i ^ β i) * 1) := by
        gcongr
        exact hQ β
    _ < 1 := by rw [one_mul, mul_one]; exact h1

theorem eval_add_sub_eval_lt_one_of_coeffsBounded (hna : IsNonarchimedean v) {n : ℕ} (G : MvPolynomial (Fin n) Kf) (hG : CoeffsBounded v 1 G)
    (t m : Fin n → Kf) (ht : ∀ i, v (t i) ≤ 1) (hm : ∀ i, v (m i) < 1) :
    v (MvPolynomial.eval (fun i => t i + m i) G - MvPolynomial.eval t G) < 1 := by
  set Q := MvPolynomial.aeval (fun i => MvPolynomial.C (t i) + MvPolynomial.X i) G
  have hQ : CoeffsBounded v 1 Q := coeffsBounded_aeval hna zero_le_one hG _ fun i => coeffsBounded_add hna (coeffsBounded_C zero_le_one (ht i)) (coeffsBounded_X i)
  have ev : ∀ y : Fin n → Kf, MvPolynomial.eval y Q = MvPolynomial.eval (fun i => t i + y i) G := by
    intro y
    have h1 : (MvPolynomial.aeval y) Q = (MvPolynomial.aeval (fun i => t i + y i)) G := by
      simp only [Q]; rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; congr 2; funext i; simp
    simpa [MvPolynomial.coe_aeval_eq_eval] using h1
  have e0 : MvPolynomial.eval t G = Q.coeff 0 := by
    have := ev 0
    simp only [Pi.zero_apply, add_zero] at this
    rw [← this, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  set Q1 := Q - MvPolynomial.C (Q.coeff 0) with hQ1def
  have hQ1 : CoeffsBounded v 1 Q1 := by
    rw [hQ1def, sub_eq_add_neg, ← map_neg]
    exact coeffsBounded_add hna hQ (coeffsBounded_C zero_le_one (by rw [AbsoluteValue.map_neg]; exact hQ 0))
  have hQ1CoeffZero : Q1.coeff 0 = 0 := by simp [Q1]
  have := eval_lt_one_of_coeff_zero_eq_zero hna Q1 hQ1 hQ1CoeffZero m hm
  rw [← ev, e0]
  simpa [Q1] using this
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [Algebra Λ (WittVector p O)]
variable {V : PerfectCompleteValuation p O} (P : UntiltPoint V Λ K) (A : Subalgebra Λ K) (hA : A ≤ P.R) {n : ℕ} (z : Fin n → Kh)
  [IsDomain (UntiltRing V P.ξ)]

theorem coord_mem_adjoinCoords (i : Fin n) : z i ∈ adjoinCoords A z := Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
