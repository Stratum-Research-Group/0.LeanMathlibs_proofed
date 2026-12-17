import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.RationalSpan
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ProductPolynomials
open MvPolynomial

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {K' : Subfield E} {j m : ℕ} (u : Fin j → K') (w : Fin m → E)

lemma denominator_pos (a : ℕ) : 0 < p ^ a := pow_pos (Fact.out : p.Prime).pos a

noncomputable def idealWeight {a : ℕ} (J : Fin m → Fin (p ^ a)) : E := ∏ l, w l ^ (J l : ℕ)

lemma norm_aeval_le (hw : ∀ i, ‖w i‖ ≤ 1) (P : MvPolynomial (Fin m) K') {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ L, ‖((P.coeff L : K') : E)‖ ≤ C) : ‖aeval w P‖ ≤ C := by
  rw [aeval_eq_sum]
  refine norm_sum_le _ _ hC fun L _ => ?_
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans (h L)
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw l)

lemma pow_eq_mul_pow (a : ℕ) (N : Fin m →₀ ℕ) :
    ∏ l, w l ^ N l = idealWeight w (fun l => (⟨N l % p ^ a, Nat.mod_lt _ (denominator_pos a)⟩ : Fin (p ^ a))) *
      (∏ l, w l ^ (N l / p ^ a)) ^ (p ^ a) := by
  rw [idealWeight, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← pow_mul, ← pow_add]
  congr 1
  simp only
  rw [mul_comm, Nat.mod_add_div]

variable {u}

theorem polynomial_mem_span_rat (hu : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsOrthogonalBasis p u) (a : ℕ) (P : MvPolynomial (Fin m) K') :
    ∃ c : (Fin a → Fin j → Fin p) × (Fin m → Fin (p ^ a)) → E,
      (∀ k, c k ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.Rationality K' w) ∧
      aeval w P = ∑ k, monomialDegree u k.1 * idealWeight w k.2 * c k ^ (p ^ a) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial N b =>
    obtain ⟨d, hdK, hd⟩ := rationalBasis_span_eq_top hu a (b : E) b.2
    set Nm : Fin m → Fin (p ^ a) := fun l => ⟨N l % p ^ a, Nat.mod_lt _ (denominator_pos a)⟩
    set W := ∏ l, w l ^ (N l / p ^ a)
    have hW : W ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.Rationality K' w := Subfield.prod_mem _ fun l _ =>
      Subfield.pow_mem _ ((le_sup_right : _ ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.Rationality K' w) (Subfield.subset_closure ⟨l, rfl⟩)) _
    refine ⟨fun k => if k.2 = Nm then d k.1 * W else 0, fun k => ?_, ?_⟩
    · dsimp only; split_ifs
      · exact mul_mem ((le_sup_left : K' ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.Rationality K' w) (hdK _)) hW
      · exact zero_mem _
    · rw [aeval_monomial_fin, pow_eq_mul_pow w a, hd, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.sum_eq_single Nm]
      · show _ = monomialDegree u D * idealWeight w Nm * (if Nm = Nm then d D * W else 0) ^ p ^ a
        rw [if_pos rfl, mul_pow]; ring
      · intro J _ hJ; simp [hJ, zero_pow (denominator_pos a).ne']
      · simp
  | add P Q hP hQ =>
    obtain ⟨c, hc, hcP⟩ := hP
    obtain ⟨c', hc', hcQ⟩ := hQ
    refine ⟨c + c', fun k => add_mem (hc k) (hc' k), ?_⟩
    rw [map_add, hcP, hcQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.add_apply, add_pow_char_pow, mul_add]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ProductPolynomials
