import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleExtension
open Set MvPolynomial IntermediateField
open scoped NNReal
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
universe u

section
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem norm_eq_of_norm_sub_lt {x y : F} (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have e : y = x + (y - x) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)]
  exact max_eq_left h.le

theorem norm_sub_le_max (x y : F) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

end

variable {k : Type u} {F : Type u} [Field k] [NormedField F] [IsUltrametricDist F] [Algebra k F]
  {N : ℕ}

theorem isGaussTuple_of_forall_mem {L M : IntermediateField k F} {φ : L →ₐ[k] F} (hφ : ∀ x, φ x ∈ M)
    {b : Fin N → F} {ρ : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation F) M.val b ρ) : IsGaussTuple (normValuation F) φ b ρ := by
  let ψ : L →ₐ[k] M := φ.codRestrict M.toSubalgebra hφ
  have e : ((M.val : M →+* F).comp (ψ : L →+* M)) = (φ : L →+* F) := by ext; rfl
  refine ⟨hG.1, fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.map (ψ : L →+* M) p) d
  rw [coeff_map, eval₂_map, e] at h
  exact h

theorem isGaussTuple_of_le {L M : IntermediateField k F} (hLM : L ≤ M) {b : Fin N → F}
    {ρ : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation F) M.val b ρ) : IsGaussTuple (normValuation F) L.val b ρ :=
  isGaussTuple_of_forall_mem (fun x => hLM x.2) hG

theorem isGaussTuple_comp_of_injective {L : IntermediateField k F} {Q : L →ₐ[k] F} {n n' : ℕ} {x : Fin n' → F}
    {ρ : Fin n' → ℝ≥0} (hG : IsGaussTuple (normValuation F) Q x ρ) {e : Fin n → Fin n'} (he : Function.Injective e) :
    IsGaussTuple (normValuation F) Q (x ∘ e) (ρ ∘ e) := by
  refine ⟨fun i => hG.1 (e i), fun p d => ?_⟩
  have h := hG.2 (rename e p) (d.mapDomain e)
  rw [coeff_rename_mapDomain _ he, eval₂_rename] at h
  have hp : ∏ i, (ρ ∘ e) i ^ d i = ∏ j, ρ j ^ (d.mapDomain e) j := by
    rw [← Finsupp.prod_pow, ← Finsupp.prod_pow, Finsupp.prod_mapDomain_index_inj he]
    rfl
  rw [hp]
  exact h

theorem isGaussTuple_of_dense {L E : IntermediateField k F} {b : Fin N → F} {ρ : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation F) L.val b ρ) (hE : ∀ z ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ L, ‖z - c‖ < ε) :
    IsGaussTuple (normValuation F) E.val b ρ := by
  classical
  have hb := (norm_le_norm_eval₂_of_isGaussTuple hG).1
  refine isGaussTuple_of_norm_le hb fun p d => ?_
  change ‖((p.coeff d : E) : F)‖ * _ ≤ _
  rcases (mul_nonneg (norm_nonneg ((p.coeff d : E) : F)) (norm_nonneg (∏ i, b i ^ d i))).eq_or_lt
    with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  set A := ‖((p.coeff d : E) : F)‖ * ‖∏ i, b i ^ d i‖ with hA
  have hpd : 0 < ‖((p.coeff d : E) : F)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [hA, ← h, zero_mul] at h0; exact lt_irrefl _ h0
  have hd : d ∈ p.support := by
    rw [mem_support_iff]; intro h; rw [h] at hpd; simp at hpd
  set B := ∑ e ∈ p.support, ‖∏ i, b i ^ e i‖ + 1 with hB
  have hB0 : 0 < B := by
    have : 0 ≤ ∑ e ∈ p.support, ‖∏ i, b i ^ e i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  set ε := min ‖((p.coeff d : E) : F)‖ (A / B) with hε
  have hε0 : 0 < ε := lt_min hpd (div_pos h0 hB0)
  choose c hcL hc using fun e => hE _ (p.coeff e).2 ε hε0
  let q : MvPolynomial (Fin N) L := ∑ e ∈ p.support, monomial e (⟨c e, hcL e⟩ : L)
  have hq : eval₂ (L.val : L →+* F) b q = ∑ e ∈ p.support, c e * ∏ i, b i ^ e i := by
    simp only [q, eval₂_sum, eval₂_monomial, Finsupp.prod_pow]
    rfl
  have hqd : q.coeff d = ⟨c d, hcL d⟩ := by
    simp only [q, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq' p.support d, if_pos hd]
  have hG' := (norm_le_norm_eval₂_of_isGaussTuple hG).2 q d
  rw [hqd, hq] at hG'
  change ‖c d‖ * _ ≤ _ at hG'
  have hcd : ‖c d‖ = ‖((p.coeff d : E) : F)‖ := by
    refine norm_eq_of_norm_sub_lt ?_
    rw [← norm_neg, neg_sub]
    exact (hc d).trans_le (min_le_left _ _)
  rw [hcd] at hG'
  have hdiff : ‖eval₂ (E.val : E →+* F) b p - ∑ e ∈ p.support, c e * ∏ i, b i ^ e i‖ < A := by
    rw [StartingAction.eval₂_eq_sum_support, ← Finset.sum_sub_distrib]
    refine norm_sum_lt _ _ h0 fun e he => ?_
    rw [← sub_mul, norm_mul]
    have hle : ‖∏ i, b i ^ e i‖ ≤ B := by
      have := Finset.single_le_sum (f := fun e => ‖∏ i, b i ^ e i‖) (fun _ _ => norm_nonneg _) he
      linarith
    rcases (norm_nonneg (∏ i, b i ^ e i)).eq_or_lt with h1 | h1
    · rw [← h1, mul_zero]; exact h0
    calc ‖E.val (p.coeff e) - c e‖ * ‖∏ i, b i ^ e i‖ < ε * ‖∏ i, b i ^ e i‖ :=
          mul_lt_mul_of_pos_right (hc e) h1
      _ ≤ (A / B) * B := mul_le_mul (min_le_right _ _) hle (norm_nonneg _) (div_pos h0 hB0).le
      _ = A := div_mul_cancel₀ A hB0.ne'
  set S := ∑ e ∈ p.support, c e * ∏ i, b i ^ e i
  set P := eval₂ (E.val : E →+* F) b p
  have e1 : S = P + (S - P) := by ring
  have h2 : ‖S‖ ≤ max ‖P‖ ‖S - P‖ := by
    conv_lhs => rw [e1]
    exact IsUltrametricDist.norm_add_le_max _ _
  rcases le_max_iff.1 h2 with h3 | h3
  · exact hG'.trans h3
  · rw [norm_sub_rev] at h3
    exact absurd (hG'.trans h3) (not_le.2 hdiff)

theorem isGaussTuple_mul_norm_one {L : IntermediateField k F} {b : Fin N → F} {ρ : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation F) L.val b ρ) (u : Fin N → L) (hu : ∀ i, ‖(u i : F)‖ = 1) :
    IsGaussTuple (normValuation F) L.val (fun i => b i * u i) ρ := by
  classical
  have hb := (norm_le_norm_eval₂_of_isGaussTuple hG).1
  refine isGaussTuple_of_norm_le (fun i => by rw [norm_mul, hu, mul_one, hb]) fun p d => ?_
  let q : MvPolynomial (Fin N) L := ∑ e ∈ p.support, monomial e (p.coeff e * ∏ i, u i ^ e i)
  have hq : eval₂ (L.val : L →+* F) b q = eval₂ (L.val : L →+* F) (fun i => b i * u i) p := by
    rw [StartingAction.eval₂_eq_sum_support L.val (fun i => b i * u i) p]
    simp only [q, eval₂_sum, eval₂_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [RingHom.coe_coe, map_mul, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib]
    simp only [IntermediateField.coe_val]
    ring
  have hqd : q.coeff d = p.coeff d * ∏ i, u i ^ d i := by
    simp only [q, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq' p.support d]
    split_ifs with hd
    · rfl
    · rw [notMem_support_iff.1 hd, zero_mul]
  have hG' := (norm_le_norm_eval₂_of_isGaussTuple hG).2 q d
  rw [hqd, hq] at hG'
  convert hG' using 1
  change ‖((p.coeff d : L) : F)‖ * _ = ‖(((p.coeff d * ∏ i, u i ^ d i : L)) : F)‖ * _
  simp only [IntermediateField.coe_mul, IntermediateField.coe_prod, IntermediateField.coe_pow,
    norm_mul, norm_prod, norm_pow, hu, one_pow, Finset.prod_const_one, mul_one]

theorem norm_algHom_sub_le_of_isGaussTuple {L M : IntermediateField k F} (hM1 : L ≤ M) {b : Fin N → F}
    (hM2 : ∀ i, b i ∈ M) (hM3 : M ≤ L ⊔ adjoin k (range b)) {ρ : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation F) L.val b ρ) {χ₁ χ₂ : M →ₐ[k] F} (hχ : ∀ x, ‖χ₁ x‖ = ‖(x : F)‖) {θ : ℝ}
    (hθ : θ < 1)
    (hL : ∀ x : L, ‖χ₂ (IntermediateField.inclusion hM1 x) - χ₁ (IntermediateField.inclusion hM1 x)‖ ≤ θ * ‖χ₁ (IntermediateField.inclusion hM1 x)‖)
    (hb : ∀ i, χ₁ ⟨b i, hM2 i⟩ = χ₂ ⟨b i, hM2 i⟩) :
    ∀ x, ‖χ₂ x - χ₁ x‖ ≤ θ * ‖χ₁ x‖ := by
  have hθ0 : 0 ≤ θ := by
    have := hL 1
    simpa using this
  have hG1 := isGaussTuple_comp_of_isometry hM1 hM2 hG χ₁ hχ
  have hp : ∀ p, ‖χ₂ (evalTupleHom hM1 hM2 p) - χ₁ (evalTupleHom hM1 hM2 p)‖ ≤ θ * ‖χ₁ (evalTupleHom hM1 hM2 p)‖ := by
    intro p
    rw [apply_evalTupleHom, apply_evalTupleHom]
    simp only [← hb]
    rw [StartingAction.eval₂_eq_sum_support, StartingAction.eval₂_eq_sum_support, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hθ0 (norm_nonneg _)) fun d _ => ?_
    rw [← sub_mul, norm_mul]
    calc _ ≤ θ * ‖(χ₁.comp (IntermediateField.inclusion hM1)) (p.coeff d)‖ * ‖∏ i, χ₁ ⟨b i, hM2 i⟩ ^ d i‖ :=
          mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hθ0
        rw [← StartingAction.eval₂_eq_sum_support]
        exact (norm_le_norm_eval₂_of_isGaussTuple hG1).2 p d
  intro x
  obtain ⟨p, q, rfl⟩ := exists_eq_evalTupleHom_div hM1 hM2 hM3 x
  by_cases hq : evalTupleHom hM1 hM2 q = 0
  · simp [hq]
  have hQ : χ₁ (evalTupleHom hM1 hM2 q) ≠ 0 := by simpa using hq
  have hQQ : ‖χ₂ (evalTupleHom hM1 hM2 q)‖ = ‖χ₁ (evalTupleHom hM1 hM2 q)‖ :=
    norm_eq_of_norm_sub_lt ((hp q).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 hQ) hθ))
  have hQ' : χ₂ (evalTupleHom hM1 hM2 q) ≠ 0 := by
    intro h; rw [h, norm_zero] at hQQ; exact hQ (norm_eq_zero.1 hQQ.symm)
  rw [map_div₀, map_div₀]
  set P := χ₁ (evalTupleHom hM1 hM2 p)
  set Q := χ₁ (evalTupleHom hM1 hM2 q)
  set P' := χ₂ (evalTupleHom hM1 hM2 p)
  set Q' := χ₂ (evalTupleHom hM1 hM2 q)
  have e : P' / Q' - P / Q = ((P' - P) * Q - P * (Q' - Q)) / (Q' * Q) := by
    field_simp
    ring
  have hnum : ‖(P' - P) * Q - P * (Q' - Q)‖ ≤ θ * ‖P‖ * ‖Q‖ := by
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hp p) (norm_nonneg _)
    · rw [norm_mul]
      calc ‖P‖ * ‖Q' - Q‖ ≤ ‖P‖ * (θ * ‖Q‖) := mul_le_mul_of_nonneg_left (hp q) (norm_nonneg _)
        _ = θ * ‖P‖ * ‖Q‖ := by ring
  have hQpos : 0 < ‖Q‖ := norm_pos_iff.2 hQ
  rw [e, norm_div, norm_mul, hQQ, norm_div, div_le_iff₀ (mul_pos hQpos hQpos)]
  calc _ ≤ θ * ‖P‖ * ‖Q‖ := hnum
    _ = θ * (‖P‖ / ‖Q‖) * (‖Q‖ * ‖Q‖) := by field_simp

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
