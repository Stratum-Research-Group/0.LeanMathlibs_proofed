import Foliation.AllRanks.Local.LieAndTame.BoundedTraceFrame

open Polynomial
open scoped IntermediateField

universe u

namespace Foliation.AllRanks.Local.LieAndTame

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_sub_le_max_norm (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (by rw [norm_neg])

theorem norm_coeff_prod_X_sub_C_mul_pow_le {r : ℝ} (hr : 0 ≤ r) (s : Multiset Ω) (hs : ∀ β ∈ s, ‖β‖ ≤ r) (i : ℕ) :
    ‖((s.map fun β => X - C β).prod).coeff i‖ * r ^ i ≤ r ^ Multiset.card s := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rcases i with _ | i
    · simp
    · simp [coeff_one]
  | cons β s ih =>
    have hβ : ‖β‖ ≤ r := hs β (Multiset.mem_cons_self β s)
    have hs' : ∀ γ ∈ s, ‖γ‖ ≤ r := fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm (X - C β), mul_sub, coeff_sub,
      coeff_mul_C, pow_succ]
    rcases i with _ | i
    · rw [coeff_mul_X_zero, zero_sub, norm_neg, norm_mul, pow_zero, mul_one]
      have := ih hs' 0
      rw [pow_zero, mul_one] at this
      exact mul_le_mul this hβ (norm_nonneg _) (by positivity)
    · rw [coeff_mul_X]
      have h1 := ih hs' i
      have h2 := ih hs' (i + 1)
      calc ‖((s.map fun β => X - C β).prod).coeff i - ((s.map fun β => X - C β).prod).coeff (i + 1) * β‖
            * r ^ (i + 1)
          ≤ max ‖((s.map fun β => X - C β).prod).coeff i‖
              ‖((s.map fun β => X - C β).prod).coeff (i + 1) * β‖ * r ^ (i + 1) :=
            mul_le_mul_of_nonneg_right (norm_sub_le_max_norm _ _) (by positivity)
        _ ≤ r ^ Multiset.card s * r := by
            rw [max_mul_of_nonneg _ _ (by positivity)]
            apply max_le
            · rw [pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hr
            · rw [norm_mul, mul_comm ‖_‖ ‖β‖, mul_assoc]
              calc ‖β‖ * (‖((s.map fun β => X - C β).prod).coeff (i + 1)‖ * r ^ (i + 1))
                  ≤ r * r ^ Multiset.card s := mul_le_mul hβ h2 (by positivity) hr
                _ = r ^ Multiset.card s * r := mul_comm _ _

theorem norm_eval_le_one_of_norm_coeff_le_one {p : Polynomial Ω} (hc : ∀ i, ‖p.coeff i‖ ≤ 1) {x : Ω} (hx : ‖x‖ ≤ 1) :
    ‖p.eval x‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hc i) (by positivity) (pow_le_one₀ (norm_nonneg _) hx)

variable [IsAlgClosed Ω]

theorem norm_coeff_mul_pow_le_of_norm_roots_le {r : ℝ} (hr : 0 ≤ r) {P : Polynomial Ω} (hm : P.Monic) (hs : ∀ β ∈ P.roots, ‖β‖ ≤ r)
    (i : ℕ) : ‖P.coeff i‖ * r ^ i ≤ r ^ P.natDegree := by
  have hsp := IsAlgClosed.splits P
  have e := hsp.eq_prod_roots_of_monic hm
  rw [hsp.natDegree_eq_card_roots]
  conv_lhs => rw [e]
  exact norm_coeff_prod_X_sub_C_mul_pow_le hr _ hs i

theorem hasBoundedTraceFrame_adjoin_of_norm_aeval_derivative_minpoly {F : Type*} [Field F] [Algebra F Ω] [CharZero F] {α : Ω} (hα : IsIntegral F α)
    {r : ℝ} (hr : 0 < r)
    (hroots : ∀ β : Ω, aeval β (minpoly F α) = 0 → ‖β‖ ≤ r)
    (hder : r ^ ((minpoly F α).natDegree - 1) ≤ ‖aeval α (derivative (minpoly F α))‖) :
    HasBoundedTraceFrame F F⟮α⟯ (algebraMap F⟮α⟯ Ω) := by
  classical
  haveI : FiniteDimensional F F⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα
  set pb := IntermediateField.adjoin.powerBasis hα with hpb
  set P := (minpoly F α).map (algebraMap F Ω) with hP
  have hPm : P.Monic := (minpoly.monic hα).map _
  have hsplit := IsAlgClosed.splits P
  have hαroot : α ∈ P.roots := by
    rw [mem_roots hPm.ne_zero, IsRoot, eval_map_algebraMap, minpoly.aeval]
  set Q := ((P.roots.erase α).map (fun β => X - C β)).prod with hQ
  have hPQ : P = (X - C α) * Q := by
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic hPm]
    rw [hQ, ← Multiset.prod_map_erase hαroot]
  have hgen : algebraMap F⟮α⟯ Ω pb.gen = α := by
    rw [hpb, IntermediateField.adjoin.powerBasis_gen, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hmin : minpoly F pb.gen = minpoly F α := by
    rw [hpb, IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
  have hdiv : (minpolyDiv F pb.gen).map (algebraMap F⟮α⟯ Ω) = Q := by
    rw [minpolyDiv, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq, hmin, Polynomial.map_sub, map_X, map_C, hgen, ← hP, hPQ,
      mul_divByMonic_cancel_left _ (monic_X_sub_C α)]
  have hD : algebraMap F⟮α⟯ Ω (aeval pb.gen (derivative (minpoly F pb.gen))) =
      aeval α (derivative (minpoly F α)) := by
    rw [← aeval_algebraMap_apply, hgen, hmin]
  have hcard : Multiset.card (P.roots.erase α) = (minpoly F α).natDegree - 1 := by
    rw [Multiset.card_erase_of_mem hαroot, ← hsplit.natDegree_eq_card_roots, hP,
      (minpoly.monic hα).natDegree_map, Nat.pred_eq_sub_one]
  have hQroots : ∀ β ∈ P.roots.erase α, ‖β‖ ≤ r := by
    intro β hβ
    apply hroots
    have := Multiset.mem_of_mem_erase hβ
    rw [mem_roots hPm.ne_zero, IsRoot, hP, eval_map_algebraMap] at this
    exact this
  have hQc : ∀ i, ‖Q.coeff i‖ * r ^ i ≤ r ^ ((minpoly F α).natDegree - 1) := by
    intro i; rw [← hcard]; exact norm_coeff_prod_X_sub_C_mul_pow_le hr.le _ hQroots i
  have hDpos : 0 < ‖aeval α (derivative (minpoly F α))‖ := lt_of_lt_of_le (by positivity) hder
  have hαr : ‖α‖ ≤ r := hroots α (minpoly.aeval F α)
  refine ⟨pb.dim, fun i => pb.basis i, fun i => pb.basis.traceDual i, ?_, ?_⟩
  · intro y
    conv_lhs => rw [← pb.basis.sum_repr y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_comm]
    congr 2
    have := (pb.basis.traceDual).traceDual_repr_apply y i
    rw [Module.Basis.traceDual_traceDual] at this
    rw [this, Algebra.traceForm_apply, mul_comm]
  · intro i
    dsimp only
    rw [Module.Basis.traceDual_powerBasis_eq, PowerBasis.basis_eq_pow, _root_.map_pow, hgen, map_div₀, hD,
      ← coeff_map, hdiv, norm_pow, norm_div]
    have h1 : ‖α‖ ^ (i : ℕ) * ‖Q.coeff i‖ ≤ r ^ ((minpoly F α).natDegree - 1) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hαr _) (norm_nonneg _)).trans
        (by rw [mul_comm]; exact hQc i)
    rw [← mul_div_assoc, div_le_one hDpos]
    exact h1.trans hder

end Foliation.AllRanks.Local.LieAndTame
