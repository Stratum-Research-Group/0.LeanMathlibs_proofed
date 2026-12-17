import Desingularization.LogResolution.PurelyInseparableApproximation.RationalFunctionSubfield
open scoped NNReal

namespace Desingularization.LogResolution.DeckTransformations.DigitMonomials
open MvPolynomial

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {K' : Subfield E} {j m : ℕ} (u : Fin j → K') (w : Fin m → E)

lemma p_pow_pos (a : ℕ) : 0 < p ^ a := pow_pos (Fact.out : p.Prime).pos a

noncomputable def wMonomial {a : ℕ} (J : Fin m → Fin (p ^ a)) : E := ∏ l, w l ^ (J l : ℕ)

lemma norm_aeval_le_of_coeff_le (hw : ∀ i, ‖w i‖ ≤ 1) (P : MvPolynomial (Fin m) K') {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ L, ‖((P.coeff L : K') : E)‖ ≤ C) : ‖aeval w P‖ ≤ C := by
  rw [aeval_eq_sum_coeff_mul_prod]
  refine norm_sum_le_of_forall_norm_le _ _ hC fun L _ => ?_
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans (h L)
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw l)

lemma prod_pow_eq_wMonomial_mul_pow (a : ℕ) (N : Fin m →₀ ℕ) :
    ∏ l, w l ^ N l = wMonomial w (fun l => (⟨N l % p ^ a, Nat.mod_lt _ (p_pow_pos a)⟩ : Fin (p ^ a))) *
      (∏ l, w l ^ (N l / p ^ a)) ^ (p ^ a) := by
  rw [wMonomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← pow_mul, ← pow_add]
  congr 1
  simp only
  rw [mul_comm, Nat.mod_add_div]

variable {u}

theorem exists_aeval_eq_sum_digitMonomial_wMonomial (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : ℕ) (P : MvPolynomial (Fin m) K') :
    ∃ c : (Fin a → Fin j → Fin p) × (Fin m → Fin (p ^ a)) → E,
      (∀ k, c k ∈ Desingularization.LogResolution.DeckTransformations.adjoinVariables K' w) ∧
      aeval w P = ∑ k, digitMonomial u k.1 * wMonomial w k.2 * c k ^ (p ^ a) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial N b =>
    obtain ⟨d, hdK, hd⟩ := exists_eq_sum_digitMonomial_mul_pow hu a (b : E) b.2
    set Nm : Fin m → Fin (p ^ a) := fun l => ⟨N l % p ^ a, Nat.mod_lt _ (p_pow_pos a)⟩
    set W := ∏ l, w l ^ (N l / p ^ a)
    have hW : W ∈ Desingularization.LogResolution.DeckTransformations.adjoinVariables K' w := Subfield.prod_mem _ fun l _ =>
      Subfield.pow_mem _ ((le_sup_right : _ ≤ Desingularization.LogResolution.DeckTransformations.adjoinVariables K' w) (Subfield.subset_closure ⟨l, rfl⟩)) _
    refine ⟨fun k => if k.2 = Nm then d k.1 * W else 0, fun k => ?_, ?_⟩
    · dsimp only; split_ifs
      · exact mul_mem ((le_sup_left : K' ≤ Desingularization.LogResolution.DeckTransformations.adjoinVariables K' w) (hdK _)) hW
      · exact zero_mem _
    · rw [aeval_monomial_eq_mul_prod, prod_pow_eq_wMonomial_mul_pow w a, hd, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.sum_eq_single Nm]
      · show _ = digitMonomial u D * wMonomial w Nm * (if Nm = Nm then d D * W else 0) ^ p ^ a
        rw [if_pos rfl, mul_pow]; ring
      · intro J _ hJ; simp [hJ, zero_pow (p_pow_pos a).ne']
      · simp
  | add P Q hP hQ =>
    obtain ⟨c, hc, hcP⟩ := hP
    obtain ⟨c', hc', hcQ⟩ := hQ
    refine ⟨c + c', fun k => add_mem (hc k) (hc' k), ?_⟩
    rw [map_add, hcP, hcQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.add_apply, add_pow_char_pow, mul_add]

end Desingularization.LogResolution.DeckTransformations.DigitMonomials
