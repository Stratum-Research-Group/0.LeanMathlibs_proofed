import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MultivariateHensel
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.EtaleZeroLocus
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton

open MvPowerSeries

section
variable {E P : Type*} [Field E] [NormedField P] [IsUltrametricDist P] [Algebra E P] {j : ℕ}

theorem eval_coe (g : MvPolynomial (Fin j) E) (a : Fin j → P) :
    evalAt a (MvPowerSeries.map (algebraMap E P) (g : MvPowerSeries (Fin j) E)) =
      MvPolynomial.aeval a g := by
  rw [eval_eq, tsum_eq_sum (s := g.support)]
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [coeff_map, MvPolynomial.coeff_coe]
    rfl
  · intro I hI
    rw [coeff_map, MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hI, map_zero,
      zero_mul]

theorem pderiv_coe (g : MvPolynomial (Fin j) E) (m : Fin j) :
    pairing m (g : MvPowerSeries (Fin j) E) = ((MvPolynomial.pderiv m g : MvPolynomial (Fin j) E) :
      MvPowerSeries (Fin j) E) := by
  ext I
  rw [coeff_pderiv, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, MvPolynomial.coeff_pderiv]
  push_cast
  ring

end

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E] {j : ℕ}

theorem exists_truncation (f : MvPowerSeries (Fin j) E) (hf : IsRestricted f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : MvPolynomial (Fin j) E, ∀ I, ‖MvPolynomial.coeff I g‖ ≤ ‖coeff I f‖ ∧
      ‖coeff I f - MvPolynomial.coeff I g‖ < ε := by
  classical
  let S := (hf ε hε).toFinset
  refine ⟨∑ I ∈ S, MvPolynomial.monomial I (coeff I f), fun I => ?_⟩
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' S I]
  split_ifs with h
  · refine ⟨le_rfl, ?_⟩
    rw [sub_self, norm_zero]
    exact hε
  · have h' : ‖coeff I f‖ < ε := by
      by_contra hh
      exact h ((Set.Finite.mem_toFinset _).2 (not_lt.1 hh))
    refine ⟨?_, ?_⟩
    · rw [norm_zero]
      exact norm_nonneg _
    · rwa [sub_zero]

end

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P]

theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (x y : ι → P) {M δ : ℝ} (hM : 1 ≤ M)
    (hδ : 0 ≤ δ) (hx : ∀ i, ‖x i‖ ≤ M) (hy : ∀ i, ‖y i‖ ≤ M) (hxy : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ δ * M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hδ]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have e : x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i =
        x a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x a - y a) * ∏ i ∈ s, y i := by ring
    rw [e]
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have hpy : ‖∏ i ∈ s, y i‖ ≤ M ^ s.card := by
      rw [norm_prod]
      calc ∏ i ∈ s, ‖y i‖ ≤ ∏ _i ∈ s, M := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            fun i _ => hy i
        _ = M ^ s.card := Finset.prod_const _
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖x a‖ * ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ M * (δ * M ^ s.card) :=
            mul_le_mul (hx a) ih (norm_nonneg _) hM0
        _ = δ * M ^ (s.card + 1) := by ring
    · rw [norm_mul]
      calc ‖x a - y a‖ * ‖∏ i ∈ s, y i‖ ≤ δ * M ^ s.card :=
            mul_le_mul (hxy a) hpy (norm_nonneg _) hδ
        _ ≤ δ * M ^ (s.card + 1) := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hM (Nat.le_succ _)) hδ

theorem norm_det_sub_le {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n P) {M δ : ℝ}
    (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hA : ∀ i k, ‖A i k‖ ≤ M) (hB : ∀ i k, ‖B i k‖ ≤ M)
    (hAB : ∀ i k, ‖A i k - B i k‖ ≤ δ) : ‖A.det - B.det‖ ≤ δ * M ^ Fintype.card n := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro σ _
  rw [← smul_sub]
  have hp := norm_prod_sub_prod_le Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i) hM hδ
    (fun i => hA _ _) (fun i => hB _ _) (fun i => hAB _ _)
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]
    exact hp
  · rw [Units.neg_smul, one_smul, norm_neg]
    exact hp

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton
