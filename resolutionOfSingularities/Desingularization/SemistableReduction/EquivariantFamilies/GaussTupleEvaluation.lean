import Desingularization.SemistableReduction.EquivariantFamilies.ThetaActions
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

section
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (f : ι → F) {c : ℝ} (hc : 0 < c)
    (h : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h a (by simp)) ?_)
    exact ih fun i hi => h i (by simp [hi])

theorem norm_div_sub_div_lt_of_norm_sub_lt {A A' B B' : F} (hA : ‖A' - A‖ < ‖A‖) (hB : ‖B' - B‖ < ‖B‖) :
    ‖A' / B' - A / B‖ < ‖A / B‖ := by
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA; exact absurd hA (not_lt.2 (norm_nonneg _))
  have hB0 : B ≠ 0 := by rintro rfl; simp at hB; exact absurd hB (not_lt.2 (norm_nonneg _))
  have hB' : ‖B'‖ = ‖B‖ := Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_eq_of_norm_sub_lt hB
  have hB'0 : B' ≠ 0 := by
    intro h; rw [h, norm_zero] at hB'; exact hB0 (norm_eq_zero.1 hB'.symm)
  have e : A' / B' - A / B = ((A' - A) * B - A * (B' - B)) / (B' * B) := by
    field_simp; ring
  rw [e, norm_div, norm_mul, hB', norm_div]
  have hBp : 0 < ‖B‖ := norm_pos_iff.2 hB0
  rw [div_lt_div_iff₀ (by positivity) hBp]
  have h1 : ‖(A' - A) * B‖ < ‖A‖ * ‖B‖ := by
    rw [norm_mul]; exact mul_lt_mul_of_pos_right hA hBp
  have h2 : ‖A * (B' - B)‖ < ‖A‖ * ‖B‖ := by
    rw [norm_mul]; exact mul_lt_mul_of_pos_left hB (norm_pos_iff.2 hA0)
  have h3 : ‖(A' - A) * B - A * (B' - B)‖ < ‖A‖ * ‖B‖ := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 ?_)
    rwa [norm_neg]
  calc ‖(A' - A) * B - A * (B' - B)‖ * ‖B‖ < ‖A‖ * ‖B‖ * ‖B‖ :=
        mul_lt_mul_of_pos_right h3 hBp
    _ = ‖A‖ * (‖B‖ * ‖B‖) := by ring

end

section
variable {k : Type u} {F : Type u} [Field k] [NormedField F] [IsUltrametricDist F] [Algebra k F]
  {N : ℕ}

theorem normValuation_apply (x : F) : normValuation F x = ‖x‖₊ := rfl

theorem eval₂_eq_sum_support {K : Type*} [Field K] [Algebra k K] (Q : K →ₐ[k] F) (b : Fin N → F)
    (p : MvPolynomial (Fin N) K) :
    eval₂ (Q : K →+* F) b p = ∑ d ∈ p.support, Q (p.coeff d) * ∏ i, b i ^ d i :=
  eval₂_eq' _ _ _

theorem norm_eq_and_norm_coeff_le_of_isGaussTuple {L : IntermediateField k F} {Q : L →ₐ[k] F} {b : Fin N → F} {ρ : Fin N → ℝ≥0}
    (h : IsGaussTuple (normValuation F) Q b ρ) :
    (∀ i, ‖b i‖ = ρ i) ∧ ∀ p d, ‖Q (p.coeff d)‖ * ‖∏ i, b i ^ d i‖ ≤ ‖eval₂ (Q : L →+* F) b p‖ := by
  have hb : ∀ i, ‖b i‖ = ρ i := fun i => by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (h.1 i)
    simpa [normValuation_apply] using this
  refine ⟨hb, fun p d => ?_⟩
  have := h.2 p d
  have := NNReal.coe_le_coe.2 this
  simp only [normValuation_apply, NNReal.coe_mul, coe_nnnorm, NNReal.coe_prod, NNReal.coe_pow] at this
  rw [norm_prod]
  simpa [norm_pow, hb] using this

theorem isGaussTuple_of_norm {L : IntermediateField k F} {Q : L →ₐ[k] F} {b : Fin N → F}
    {ρ : Fin N → ℝ≥0} (hb : ∀ i, ‖b i‖ = ρ i)
    (h : ∀ p d, ‖Q (p.coeff d)‖ * ‖∏ i, b i ^ d i‖ ≤ ‖eval₂ (Q : L →+* F) b p‖) :
    IsGaussTuple (normValuation F) Q b ρ := by
  refine ⟨fun i => ?_, fun p d => ?_⟩
  · ext; simp [hb]
  · have := h p d
    rw [norm_prod] at this
    rw [← NNReal.coe_le_coe]
    simp only [normValuation_apply, NNReal.coe_mul, coe_nnnorm, NNReal.coe_prod, NNReal.coe_pow]
    simpa [norm_pow, hb] using this

end

section
variable {k : Type u} {F : Type u} [Field k] [NormedField F] [IsUltrametricDist F] [Algebra k F]
  {N : ℕ}

theorem norm_sub_le_of_sameGraded {K : Type*} [Field K] [Algebra k K] {P Q : K →ₐ[k] F} (h : Desingularization.AbsorbingWords.SameGraded P Q) (c : K) :
    ‖Q c - P c‖ ≤ ‖P c‖ := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (h c hc).le

theorem norm_eval₂_sub_lt_or_eq_of_sameGraded {L : IntermediateField k F} {P Q : L →ₐ[k] F} (hPQ : Desingularization.AbsorbingWords.SameGraded P Q)
    {b : Fin N → F} {ρ : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation F) P b ρ) (p : MvPolynomial (Fin N) L) :
    ‖eval₂ (Q : L →+* F) b p - eval₂ (P : L →+* F) b p‖ < ‖eval₂ (P : L →+* F) b p‖ ∨
      eval₂ (Q : L →+* F) b p = eval₂ (P : L →+* F) b p := by
  have hG' := (norm_eq_and_norm_coeff_le_of_isGaussTuple hG).2
  have e : eval₂ (Q : L →+* F) b p - eval₂ (P : L →+* F) b p =
      ∑ d ∈ p.support, (Q (p.coeff d) - P (p.coeff d)) * ∏ i, b i ^ d i := by
    rw [eval₂_eq_sum_support, eval₂_eq_sum_support, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  rcases (norm_nonneg (eval₂ (P : L →+* F) b p)).eq_or_lt with h0 | h0
  · right
    rw [← sub_eq_zero, e]
    refine Finset.sum_eq_zero fun d _ => ?_
    have h1 := hG' p d
    rw [← h0] at h1
    have h2 : ‖(Q (p.coeff d) - P (p.coeff d)) * ∏ i, b i ^ d i‖ ≤ 0 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_sub_le_of_sameGraded hPQ _) (norm_nonneg _)).trans h1
    exact norm_le_zero_iff.1 h2
  · left
    rw [e]
    refine norm_sum_lt_of_forall_lt _ _ h0 fun d _ => ?_
    rw [norm_mul]
    rcases (mul_nonneg (norm_nonneg (Q (p.coeff d) - P (p.coeff d))) (norm_nonneg
      (∏ i, b i ^ d i))).eq_or_lt with h3 | h3
    · rw [← h3]; exact h0
    · have hc : p.coeff d ≠ 0 := by
        intro hc; simp [hc] at h3
      have hm : 0 < ‖∏ i, b i ^ d i‖ := by
        rcases (norm_nonneg (∏ i, b i ^ d i)).eq_or_lt with h4 | h4
        · rw [← h4, mul_zero] at h3; exact absurd h3 (lt_irrefl _)
        · exact h4
      exact (mul_lt_mul_of_pos_right (hPQ _ hc) hm).trans_le (hG' p d)

theorem norm_eval₂_eq_of_sameGraded {L : IntermediateField k F} {P Q : L →ₐ[k] F} (hPQ : Desingularization.AbsorbingWords.SameGraded P Q)
    {b : Fin N → F} {ρ : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation F) P b ρ) (p : MvPolynomial (Fin N) L) :
    ‖eval₂ (Q : L →+* F) b p‖ = ‖eval₂ (P : L →+* F) b p‖ := by
  rcases norm_eval₂_sub_lt_or_eq_of_sameGraded hPQ hG p with h | h
  · exact Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_eq_of_norm_sub_lt h
  · rw [h]

theorem isGaussTuple_of_sameGraded {L : IntermediateField k F} {P Q : L →ₐ[k] F} (hPQ : Desingularization.AbsorbingWords.SameGraded P Q)
    {b : Fin N → F} {ρ : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation F) P b ρ) : IsGaussTuple (normValuation F) Q b ρ := by
  refine isGaussTuple_of_norm (norm_eq_and_norm_coeff_le_of_isGaussTuple hG).1 fun p d => ?_
  rw [hPQ.norm_eq, norm_eval₂_eq_of_sameGraded hPQ hG]
  exact (norm_eq_and_norm_coeff_le_of_isGaussTuple hG).2 p d

theorem norm_eval₂_le_of_norm_coeff_eq {L : IntermediateField k F} {P Q : L →ₐ[k] F} {b b' : Fin N → F}
    {ρ : Fin N → ℝ≥0} (hb : ∀ i, ‖b i‖ = ρ i) (hG : IsGaussTuple (normValuation F) Q b' ρ)
    (hn : ∀ c, ‖P c‖ = ‖Q c‖) (p : MvPolynomial (Fin N) L) :
    ‖eval₂ (P : L →+* F) b p‖ ≤ ‖eval₂ (Q : L →+* F) b' p‖ := by
  rw [eval₂_eq_sum_support]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun d _ => ?_
  have := (norm_eq_and_norm_coeff_le_of_isGaussTuple hG).2 p d
  rw [norm_mul, hn]
  convert this using 2
  rw [norm_prod, norm_prod]
  simp [norm_pow, hb, (norm_eq_and_norm_coeff_le_of_isGaussTuple hG).1]

noncomputable def evalTupleInto {L M : IntermediateField k F} (hM1 : L ≤ M) {b : Fin N → F}
    (hM2 : ∀ i, b i ∈ M) : MvPolynomial (Fin N) L →+* M :=
  eval₂Hom ((IntermediateField.inclusion hM1 : L →ₐ[k] M) : L →+* M) fun i => ⟨b i, hM2 i⟩

theorem apply_evalTupleInto {L M : IntermediateField k F} (hM1 : L ≤ M) {b : Fin N → F}
    (hM2 : ∀ i, b i ∈ M) (χ : M →ₐ[k] F) (p : MvPolynomial (Fin N) L) :
    χ (evalTupleInto hM1 hM2 p) =
      eval₂ ((χ.comp (IntermediateField.inclusion hM1) : L →ₐ[k] F) : L →+* F)
        (fun i => χ ⟨b i, hM2 i⟩) p := by
  have : (χ : M →+* F).comp (evalTupleInto hM1 hM2) =
      eval₂Hom ((χ.comp (IntermediateField.inclusion hM1) : L →ₐ[k] F) : L →+* F)
        (fun i => χ ⟨b i, hM2 i⟩) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [evalTupleInto]
    · simp [evalTupleInto]
  exact congrArg (fun f : MvPolynomial (Fin N) L →+* F => f p) this

theorem coe_evalTupleInto {L M : IntermediateField k F} (hM1 : L ≤ M) {b : Fin N → F}
    (hM2 : ∀ i, b i ∈ M) (p : MvPolynomial (Fin N) L) :
    ((evalTupleInto hM1 hM2 p : M) : F) = eval₂ (L.val : L →+* F) b p := by
  have e : ((M.val.comp (IntermediateField.inclusion hM1) : L →ₐ[k] F) : L →+* F) =
      (L.val : L →+* F) := by ext; rfl
  have := apply_evalTupleInto hM1 hM2 M.val p
  rw [e] at this
  exact this

theorem exists_eq_evalTupleInto_div {L M : IntermediateField k F} (hM1 : L ≤ M) {b : Fin N → F}
    (hM2 : ∀ i, b i ∈ M) (hM3 : M ≤ L ⊔ adjoin k (range b)) (x : M) :
    ∃ p q, x = evalTupleInto hM1 hM2 p / evalTupleInto hM1 hM2 q := by
  have hle : L ⊔ adjoin k (range b) ≤ adjoin k (range L.val ∪ range b) :=
    sup_le (fun y hy => subset_adjoin k (range L.val ∪ range b) (Or.inl ⟨⟨y, hy⟩, rfl⟩))
      (adjoin_le_iff.2 fun y hy => subset_adjoin k (range L.val ∪ range b) (Or.inr hy))
  have hx : (x : F) ∈ adjoin k (range L.val ∪ range b) := hle (hM3 x.2)
  obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  have : Algebra.adjoin k (range L.val ∪ range b) ≤ (aevalTower L.val b).range := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨C f, aevalTower_C _ _ _⟩
    · exact ⟨X i, aevalTower_X _ _ _⟩
  obtain ⟨f, rfl⟩ := this hr
  obtain ⟨g, rfl⟩ := this hs
  refine ⟨f, g, Subtype.ext ?_⟩
  rw [hrs, IntermediateField.coe_div, coe_evalTupleInto, coe_evalTupleInto]
  rfl

theorem algHom_ext_of_eq_on_tuple {L M : IntermediateField k F} (hM1 : L ≤ M) {b : Fin N → F}
    (hM2 : ∀ i, b i ∈ M) (hM3 : M ≤ L ⊔ adjoin k (range b)) {ψ₁ ψ₂ : M →ₐ[k] F}
    (h1 : ∀ x : L, ψ₁ (IntermediateField.inclusion hM1 x) = ψ₂ (IntermediateField.inclusion hM1 x))
    (h2 : ∀ i, ψ₁ ⟨b i, hM2 i⟩ = ψ₂ ⟨b i, hM2 i⟩) : ψ₁ = ψ₂ := by
  have hc : ψ₁.comp (IntermediateField.inclusion hM1) = ψ₂.comp (IntermediateField.inclusion hM1) :=
    AlgHom.ext h1
  have hp : ∀ p, ψ₁ (evalTupleInto hM1 hM2 p) = ψ₂ (evalTupleInto hM1 hM2 p) := fun p => by
    rw [apply_evalTupleInto, apply_evalTupleInto, hc]
    simp only [h2]
  ext x
  obtain ⟨p, q, rfl⟩ := exists_eq_evalTupleInto_div hM1 hM2 hM3 x
  rw [map_div₀, map_div₀, hp, hp]

end
end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
