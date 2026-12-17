import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleBasic
open Set MvPolynomial IntermediateField
open scoped NNReal
namespace Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction
universe u

variable {k : Type u} {F : Type u} [Field k] [NormedField F] [IsUltrametricDist F] [Algebra k F]

theorem mem_sup_adjoin_range_self (L : IntermediateField k F) {n : ℕ} (x : Fin n → F) (i : Fin n) :
    x i ∈ L ⊔ adjoin k (range x) :=
  (le_sup_right : adjoin k (range x) ≤ L ⊔ adjoin k (range x)) (subset_adjoin k _ ⟨i, rfl⟩)

theorem exists_ne_zero_mul_coeff_eq_evalTupleInto {L M : IntermediateField k F} (hM1 : L ≤ M) {n m : ℕ} {x : Fin n → F}
    (hM2 : ∀ i, x i ∈ M) (hM3 : M ≤ L ⊔ adjoin k (range x)) (p : MvPolynomial (Fin m) M) :
    ∃ (δ : MvPolynomial (Fin n) L) (q : (Fin m →₀ ℕ) → MvPolynomial (Fin n) L),
      evalTupleInto hM1 hM2 δ ≠ 0 ∧ ∀ e, evalTupleInto hM1 hM2 δ * p.coeff e = evalTupleInto hM1 hM2 (q e) := by
  classical
  have key : ∀ z : M, ∃ u v, evalTupleInto hM1 hM2 v ≠ 0 ∧ z = evalTupleInto hM1 hM2 u / evalTupleInto hM1 hM2 v := by
    intro z
    obtain ⟨u, v, h⟩ := exists_eq_evalTupleInto_div hM1 hM2 hM3 z
    by_cases hv : evalTupleInto hM1 hM2 v = 0
    · exact ⟨0, 1, by simp, by rw [h, hv, div_zero, map_zero, zero_div]⟩
    · exact ⟨u, v, hv, h⟩
  choose u v hv huv using fun e => key (p.coeff e)
  refine ⟨∏ e ∈ p.support, v e,
    fun e => if e ∈ p.support then u e * ∏ e' ∈ p.support.erase e, v e' else 0, ?_, fun e => ?_⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun e _ => hv e
  · show _ = evalTupleInto hM1 hM2 (if e ∈ p.support then _ else _)
    split_ifs with he
    · rw [map_prod, map_mul, map_prod, ← Finset.mul_prod_erase _ _ he, huv e]
      have := hv e
      field_simp
    · rw [notMem_support_iff.1 he, mul_zero, map_zero]

theorem isGaussTuple_sup_adjoin_symm {L : IntermediateField k F} {n m : ℕ} {x : Fin n → F} {y : Fin m → F}
    {ρ : Fin n → ℝ≥0} {σ : Fin m → ℝ≥0} (hx : IsGaussTuple (normValuation F) L.val x ρ)
    (hy : IsGaussTuple (normValuation F) (L ⊔ adjoin k (range x)).val y σ) :
    IsGaussTuple (normValuation F) (L ⊔ adjoin k (range y)).val x ρ := by
  classical
  set Lx := L ⊔ adjoin k (range x)
  set Ly := L ⊔ adjoin k (range y)
  have hLx : L ≤ Lx := le_sup_left
  have hLy : L ≤ Ly := le_sup_left
  refine isGaussTuple_of_norm (norm_eq_and_norm_coeff_le_of_isGaussTuple hx).1 fun p d₀ => ?_
  obtain ⟨δ, q, hδ, hq⟩ := exists_ne_zero_mul_coeff_eq_evalTupleInto hLy (mem_sup_adjoin_range_self L y) le_rfl p
  set D : F := ((evalTupleInto hLy (mem_sup_adjoin_range_self L y) δ : Ly) : F) with hD
  have hD0 : D ≠ 0 := fun h => hδ (Subtype.ext h)
  have hqd : ∀ d, D * ((p.coeff d : Ly) : F) = eval₂ (L.val : L →+* F) y (q d) := by
    intro d
    rw [← coe_evalTupleInto hLy (mem_sup_adjoin_range_self L y), ← hq d, IntermediateField.coe_mul]
  have hkey : D * eval₂ (Ly.val : Ly →+* F) x p =
      ∑ d ∈ p.support, eval₂ (L.val : L →+* F) y (q d) * ∏ i, x i ^ d i := by
    rw [ShiftAction.eval₂_eq_sum_support, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hqd d, mul_assoc]
    rfl
  let xd : (Fin n →₀ ℕ) → Lx := fun d => ∏ i, (⟨x i, mem_sup_adjoin_range_self L x i⟩ : Lx) ^ d i
  let ι : L →+* Lx := ((IntermediateField.inclusion hLx : L →ₐ[k] Lx) : L →+* Lx)
  let P : MvPolynomial (Fin m) Lx := ∑ d ∈ p.support, C (xd d) * MvPolynomial.map ι (q d)
  have hPev : eval₂ (Lx.val : Lx →+* F) y P =
      ∑ d ∈ p.support, eval₂ (L.val : L →+* F) y (q d) * ∏ i, x i ^ d i := by
    simp only [P, eval₂_sum, eval₂_mul, eval₂_map, eval₂_C]
    refine Finset.sum_congr rfl fun d _ => ?_
    have e1 : ((Lx.val : Lx →+* F).comp ι) = (L.val : L →+* F) := by ext; rfl
    rw [e1, mul_comm]
    congr 1
    simp [xd]
  have hPc : ∀ e, Lx.val (P.coeff e) =
      eval₂ (L.val : L →+* F) x (∑ d ∈ p.support, monomial d ((q d).coeff e)) := by
    intro e
    simp only [P, coeff_sum, coeff_C_mul, coeff_map, eval₂_sum, eval₂_monomial, Finsupp.prod_pow,
      map_sum, map_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_comm]
    congr 1
    simp [xd]
  have hQc : ∀ e, (∑ d ∈ p.support, monomial d ((q d).coeff e)).coeff d₀ =
      if d₀ ∈ p.support then (q d₀).coeff e else 0 := by
    intro e; simp only [coeff_sum, coeff_monomial]; rw [Finset.sum_ite_eq']
  by_cases hd₀ : d₀ ∈ p.support
  swap
  · rw [notMem_support_iff.1 hd₀]; simp
  have hbound : ∀ e, ‖L.val ((q d₀).coeff e)‖ * ‖∏ i, y i ^ e i‖ * ‖∏ i, x i ^ d₀ i‖ ≤
      ‖D‖ * ‖eval₂ (Ly.val : Ly →+* F) x p‖ := by
    intro e
    have h1 := (norm_eq_and_norm_coeff_le_of_isGaussTuple hx).2 (∑ d ∈ p.support, monomial d ((q d).coeff e)) d₀
    rw [hQc, if_pos hd₀, ← hPc] at h1
    have h2 := (norm_eq_and_norm_coeff_le_of_isGaussTuple hy).2 P e
    rw [hPev, ← hkey, norm_mul] at h2
    calc _ = (‖L.val ((q d₀).coeff e)‖ * ‖∏ i, x i ^ d₀ i‖) * ‖∏ i, y i ^ e i‖ := by ring
      _ ≤ ‖Lx.val (P.coeff e)‖ * ‖∏ i, y i ^ e i‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ _ := h2
  have hsum : ‖D‖ * (‖((p.coeff d₀ : Ly) : F)‖ * ‖∏ i, x i ^ d₀ i‖) ≤
      ‖D‖ * ‖eval₂ (Ly.val : Ly →+* F) x p‖ := by
    rw [← mul_assoc, ← norm_mul, hqd d₀, ShiftAction.eval₂_eq_sum_support, ← norm_mul, Finset.sum_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun e _ => ?_
    rw [norm_mul, norm_mul]
    exact hbound e
  exact le_of_mul_le_mul_left hsum (norm_pos_iff.2 hD0)

section
variable {n m : ℕ}

noncomputable def appendExponent (d : Fin n →₀ ℕ) (e : Fin m →₀ ℕ) : Fin (n + m) →₀ ℕ :=
  d.mapDomain (Fin.castAdd m) + e.mapDomain (Fin.natAdd n)

theorem castAdd_not_mem_range_natAdd (i : Fin n) : Fin.castAdd m i ∉ range (Fin.natAdd n : Fin m → Fin (n + m)) := by
  rintro ⟨j, hj⟩
  have := congrArg Fin.val hj
  simp at this
  omega

theorem natAdd_not_mem_range_castAdd (j : Fin m) : Fin.natAdd n j ∉ range (Fin.castAdd m : Fin n → Fin (n + m)) := by
  rintro ⟨i, hi⟩
  have := congrArg Fin.val hi
  simp at this
  omega

theorem appendExponent_castAdd (d : Fin n →₀ ℕ) (e : Fin m →₀ ℕ) (i : Fin n) : appendExponent d e (Fin.castAdd m i) = d i := by
  simp only [appendExponent, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective n m),
    Finsupp.mapDomain_of_notMem_range _ _ (castAdd_not_mem_range_natAdd i), add_zero]

theorem appendExponent_natAdd (d : Fin n →₀ ℕ) (e : Fin m →₀ ℕ) (j : Fin m) : appendExponent d e (Fin.natAdd n j) = e j := by
  simp only [appendExponent, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective m n),
    Finsupp.mapDomain_of_notMem_range _ _ (natAdd_not_mem_range_castAdd j), zero_add]

theorem appendExponent_eq_iff {d d' : Fin n →₀ ℕ} {e e' : Fin m →₀ ℕ} : appendExponent d e = appendExponent d' e' ↔ d = d' ∧ e = e' := by
  constructor
  · intro h
    refine ⟨Finsupp.ext fun i => ?_, Finsupp.ext fun j => ?_⟩
    · have := congrArg (fun f => f (Fin.castAdd m i)) h
      simpa [appendExponent_castAdd] using this
    · have := congrArg (fun f => f (Fin.natAdd n j)) h
      simpa [appendExponent_natAdd] using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem prod_pow_appendExponent {M : Type*} [CommMonoid M] (f : Fin (n + m) → M) (d : Fin n →₀ ℕ) (e : Fin m →₀ ℕ) :
    ∏ i, f i ^ appendExponent d e i = (∏ i, f (Fin.castAdd m i) ^ d i) * ∏ j, f (Fin.natAdd n j) ^ e j := by
  rw [Fin.prod_univ_add]
  simp only [appendExponent_castAdd, appendExponent_natAdd]

end

theorem isGaussTuple_sup_adjoin_of_append {L : IntermediateField k F} {n m : ℕ} {x : Fin n → F} {y : Fin m → F}
    {ρ : Fin n → ℝ≥0} {σ : Fin m → ℝ≥0}
    (h : IsGaussTuple (normValuation F) L.val (Fin.append x y) (Fin.append ρ σ)) :
    IsGaussTuple (normValuation F) (L ⊔ adjoin k (range x)).val y σ := by
  classical
  set Lx := L ⊔ adjoin k (range x)
  have hLx : L ≤ Lx := le_sup_left
  refine isGaussTuple_of_norm (fun j => by simpa using (norm_eq_and_norm_coeff_le_of_isGaussTuple h).1 (Fin.natAdd n j)) fun p e₀ => ?_
  obtain ⟨δ, q, hδ, hq⟩ := exists_ne_zero_mul_coeff_eq_evalTupleInto hLx (mem_sup_adjoin_range_self L x) le_rfl p
  set D : F := ((evalTupleInto hLx (mem_sup_adjoin_range_self L x) δ : Lx) : F) with hD
  have hD0 : D ≠ 0 := fun h => hδ (Subtype.ext h)
  have hqd : ∀ e, D * ((p.coeff e : Lx) : F) = eval₂ (L.val : L →+* F) x (q e) := by
    intro e
    rw [← coe_evalTupleInto hLx (mem_sup_adjoin_range_self L x), ← hq e, IntermediateField.coe_mul]
  have hkey : D * eval₂ (Lx.val : Lx →+* F) y p =
      ∑ e ∈ p.support, eval₂ (L.val : L →+* F) x (q e) * ∏ j, y j ^ e j := by
    rw [ShiftAction.eval₂_eq_sum_support, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hqd e, mul_assoc]
    rfl
  let P : MvPolynomial (Fin (n + m)) L :=
    ∑ e ∈ p.support, ∑ d ∈ (q e).support, monomial (appendExponent d e) ((q e).coeff d)
  have hPev : eval₂ (L.val : L →+* F) (Fin.append x y) P =
      ∑ e ∈ p.support, eval₂ (L.val : L →+* F) x (q e) * ∏ j, y j ^ e j := by
    simp only [P, eval₂_sum, eval₂_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ShiftAction.eval₂_eq_sum_support L.val x (q e), Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [prod_pow_appendExponent]
    simp only [Fin.append_left, Fin.append_right, RingHom.coe_coe]
    ring
  by_cases he₀ : e₀ ∈ p.support
  swap
  · rw [notMem_support_iff.1 he₀]; simp
  have hPc : ∀ d, P.coeff (appendExponent d e₀) = (q e₀).coeff d := by
    intro d
    simp only [P, coeff_sum, coeff_monomial, appendExponent_eq_iff]
    rw [Finset.sum_eq_single e₀]
    · simp only [and_true]
      rw [Finset.sum_ite_eq']
      split_ifs with hd
      · rfl
      · exact (notMem_support_iff.1 hd).symm
    · intro e _ he
      exact Finset.sum_eq_zero fun d' _ => if_neg fun h' => he h'.2
    · intro h'; exact absurd he₀ h'
  have hbound : ∀ d, ‖L.val ((q e₀).coeff d)‖ * ‖∏ i, x i ^ d i‖ * ‖∏ j, y j ^ e₀ j‖ ≤
      ‖D‖ * ‖eval₂ (Lx.val : Lx →+* F) y p‖ := by
    intro d
    have h1 := (norm_eq_and_norm_coeff_le_of_isGaussTuple h).2 P (appendExponent d e₀)
    rw [hPc, hPev, ← hkey, prod_pow_appendExponent] at h1
    simp only [Fin.append_left, Fin.append_right, norm_mul] at h1
    rw [mul_assoc]; exact h1
  have hsum : ‖D‖ * (‖((p.coeff e₀ : Lx) : F)‖ * ‖∏ j, y j ^ e₀ j‖) ≤
      ‖D‖ * ‖eval₂ (Lx.val : Lx →+* F) y p‖ := by
    rw [← mul_assoc, ← norm_mul, hqd e₀, ShiftAction.eval₂_eq_sum_support, ← norm_mul, Finset.sum_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d _ => ?_
    rw [norm_mul, norm_mul]
    exact hbound d
  exact le_of_mul_le_mul_left hsum (norm_pos_iff.2 hD0)

end Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend
