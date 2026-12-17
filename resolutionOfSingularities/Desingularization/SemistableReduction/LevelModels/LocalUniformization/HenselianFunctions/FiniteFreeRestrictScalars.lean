import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientSubstitution
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace IsHenselianFunction

variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E] {n : ℕ}

theorem mul_eq_sum_repr_smul_mul_basis (b : Module.Basis (Fin n) A E) (c x : E) : c * x = ∑ K, b.repr x K • (c * b K) := by
  calc c * x = c * ∑ K, b.repr x K • b K := by rw [b.sum_repr]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun K _ => mul_smul_comm _ _ _

theorem repr_mem_of_mem_map (b : Module.Basis (Fin n) A E) (I : Ideal A) {e : E}
    (he : e ∈ I.map (algebraMap A E)) (J : Fin n) : b.repr e J ∈ I := by
  revert J
  refine Submodule.span_induction (p := fun e _ => ∀ J, b.repr e J ∈ I) ?_ ?_ ?_ ?_ he
  · rintro _ ⟨a, ha, rfl⟩ J
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ ha
  · simp
  · intro x y _ _ hx hy J
    simpa using add_mem (hx J) (hy J)
  · intro c x _ hx J
    rw [smul_eq_mul, mul_eq_sum_repr_smul_mul_basis b c x, map_sum, Finsupp.finsetSum_apply]
    refine sum_mem fun K _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ (hx K)

theorem exists_eq_sum_map_mul_C_basis {σ : Type*} (b : Module.Basis (Fin n) A E) (P : MvPolynomial σ E) :
    ∃ R : Fin n → MvPolynomial σ A, P = ∑ J, map (algebraMap A E) (R J) * C (b J) := by
  induction P using MvPolynomial.induction_on with
  | C e =>
    refine ⟨fun J => C (b.repr e J), ?_⟩
    simp only [map_C, ← C_mul, ← map_sum]
    congr 1
    conv_lhs => rw [← b.sum_repr e]
    simp [Algebra.smul_def]
  | add p q hp hq =>
    obtain ⟨R₁, h₁⟩ := hp
    obtain ⟨R₂, h₂⟩ := hq
    refine ⟨R₁ + R₂, ?_⟩
    rw [h₁, h₂]
    simp [add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    obtain ⟨R, h⟩ := hp
    refine ⟨fun J => R J * X i, ?_⟩
    rw [h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [map_mul, map_X]
    ring

theorem aeval_algebraMap_map {σ : Type*} (w₀ : σ → A) (R : MvPolynomial σ A) :
    aeval (fun k => algebraMap A E (w₀ k)) (map (algebraMap A E) R) = algebraMap A E (aeval w₀ R) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left (algebraMap A E) (algebraMap A A) w₀ R]
  simp [Function.comp_def]

theorem repr_aeval_algebraMap_of_eq_sum {σ : Type*} (b : Module.Basis (Fin n) A E) (w₀ : σ → A) (Q : MvPolynomial σ E)
    (R : Fin n → MvPolynomial σ A) (h : Q = ∑ J, map (algebraMap A E) (R J) * C (b J)) (J : Fin n) :
    b.repr (aeval (fun k => algebraMap A E (w₀ k)) Q) J = aeval w₀ (R J) := by
  have : aeval (fun k => algebraMap A E (w₀ k)) Q = ∑ J, aeval w₀ (R J) • b J := by
    rw [h, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_mul, aeval_algebraMap_map, aeval_C, Algebra.smul_def]
    rfl
  rw [this, b.repr_sum_self]

noncomputable def restrictScalarsMatrix {m : ℕ} (b : Module.Basis (Fin n) A E) (M : Matrix (Fin m) (Fin m) E) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) A :=
  fun x y => b.repr (M x.1 y.1 * b y.2) x.2

variable {m : ℕ} (b : Module.Basis (Fin n) A E)

theorem restrictScalarsMatrix_mul (M M' : Matrix (Fin m) (Fin m) E) : restrictScalarsMatrix b (M * M') = restrictScalarsMatrix b M * restrictScalarsMatrix b M' := by
  ext ⟨i, J⟩ ⟨q, R⟩
  simp only [restrictScalarsMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, mul_eq_sum_repr_smul_mul_basis b (M i l) (M' l q * b R), map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem restrictScalarsMatrix_one : restrictScalarsMatrix (m := m) b 1 = 1 := by
  ext ⟨i, J⟩ ⟨l, K⟩
  simp only [restrictScalarsMatrix, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = l
  · subst h
    simp [Finsupp.single_apply, eq_comm]
  · simp [h]

theorem restrictScalarsMatrix_sub (M M' : Matrix (Fin m) (Fin m) E) : restrictScalarsMatrix b (M - M') = restrictScalarsMatrix b M - restrictScalarsMatrix b M' := by
  ext x y
  simp [restrictScalarsMatrix, sub_mul]

theorem exists_mul_det_restrictScalarsMatrix_sub_one_mem (I : Ideal A) (M : Matrix (Fin m) (Fin m) E)
    (h : ∃ u : E, u * M.det - 1 ∈ I.map (algebraMap A E)) : ∃ u : A, u * (restrictScalarsMatrix b M).det - 1 ∈ I := by
  obtain ⟨u, hu⟩ := h
  let W : Matrix (Fin m) (Fin m) E := u • M.adjugate
  refine ⟨(restrictScalarsMatrix b W).det, ?_⟩
  rw [← Matrix.det_mul, ← restrictScalarsMatrix_mul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, RingHom.map_det]
  have : (Ideal.Quotient.mk I).mapMatrix (restrictScalarsMatrix b (W * M)) = 1 := by
    ext x y
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply, ← map_one (Ideal.Quotient.mk I)]
    have h1 : restrictScalarsMatrix b (W * M) x y - (1 : Matrix _ _ A) x y = restrictScalarsMatrix b (W * M - 1) x y := by
      rw [restrictScalarsMatrix_sub, restrictScalarsMatrix_one]; rfl
    have h2 : restrictScalarsMatrix b (W * M - 1) x y ∈ I := by
      refine repr_mem_of_mem_map b I (Ideal.mul_mem_right _ _ ?_) _
      have : W * M - 1 = (u * M.det - 1) • (1 : Matrix (Fin m) (Fin m) E) := by
        simp only [W, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, sub_smul, one_smul]
      rw [this, Matrix.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hu
    rw [← h1] at h2
    have h3 := Ideal.Quotient.eq.2 h2
    rw [h3, Matrix.one_apply]
    split_ifs <;> simp
  rw [this, Matrix.det_one, sub_self]

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_sum_lt_of_forall_norm_lt {ι : Type*} (s : Finset ι) (f : ι → F) (c : ℝ) (hc : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) :
    ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem norm_le_one_of_eval₂_monic_eq_zero (P : Polynomial A) (hP : P.Monic) (π : A →+* F) (hπ : ∀ a, ‖π a‖ ≤ 1) (x : F)
    (hx : Polynomial.eval₂ π x P = 0) : ‖x‖ ≤ 1 := by
  by_contra hc
  push Not at hc
  have hpos : 0 < ‖x‖ ^ P.natDegree := pow_pos (by linarith) _
  have h1 : x ^ P.natDegree = - ∑ i ∈ Finset.range P.natDegree, π (P.coeff i) * x ^ i := by
    have := hx
    rw [hP.as_sum] at this
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C] at this
    exact eq_neg_of_add_eq_zero_left this
  have h2 : ‖∑ i ∈ Finset.range P.natDegree, π (P.coeff i) * x ^ i‖ < ‖x‖ ^ P.natDegree := by
    refine norm_sum_lt_of_forall_norm_lt _ _ _ hpos fun i hi => ?_
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (hπ _))
      (pow_lt_pow_right₀ hc (Finset.mem_range.1 hi))
  have h3 : ‖x‖ ^ P.natDegree = ‖∑ i ∈ Finset.range P.natDegree, π (P.coeff i) * x ^ i‖ := by
    rw [← norm_pow, h1, norm_neg]
  linarith

theorem isAdmissiblePoint_map_of_comp_algebraMap [Module.Finite A E] (I : Ideal A) (π : A →+* F) (hπ : IsAdmissiblePoint I π) (χ : E →+* F)
    (hχ : χ.comp (algebraMap A E) = π) : IsAdmissiblePoint (I.map (algebraMap A E)) χ := by
  have h1 : ∀ e, ‖χ e‖ ≤ 1 := fun e => by
    obtain ⟨P, hP, h0⟩ := (Algebra.IsIntegral.of_finite A E).isIntegral e
    refine norm_le_one_of_eval₂_monic_eq_zero P hP π hπ.1 (χ e) ?_
    rw [← hχ, ← Polynomial.hom_eval₂, h0, map_zero]
  refine ⟨h1, fun e he => ?_⟩
  refine Submodule.span_induction (p := fun e _ => ‖χ e‖ < 1) ?_ ?_ ?_ ?_ he
  · rintro _ ⟨a, ha, rfl⟩
    have : χ (algebraMap A E a) = π a := by rw [← hχ]; rfl
    rw [this]
    exact hπ.2 a ha
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  · intro c x _ hx
    rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (h1 c)) hx

end IsHenselianFunction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
