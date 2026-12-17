import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FiniteFreeRestrictScalars
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace IsHenselianFunction

variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E] {n m : ℕ}
  (b : Module.Basis (Fin n) A E)

noncomputable def genericPoint (i : Fin m) : MvPolynomial (Fin m × Fin n) E := ∑ K, X (i, K) * C (b K)

noncomputable def substGenericPoint : MvPolynomial (Fin m) E →ₐ[E] MvPolynomial (Fin m × Fin n) E := aeval (genericPoint b)

theorem pderiv_genericPoint (i l : Fin m) (K : Fin n) :
    pderiv (l, K) (genericPoint b i) = if i = l then C (b K) else 0 := by
  classical
  simp only [genericPoint, map_sum, Derivation.leibniz, pderiv_C, smul_eq_mul]
  by_cases h : i = l
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single K]
    · simp
    · intro K' _ hK
      rw [pderiv_X_of_ne (by simpa using hK)]
      simp
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun K' _ => ?_
    rw [pderiv_X_of_ne (by simp [h])]
    simp

theorem pderiv_substGenericPoint (l : Fin m) (K : Fin n) (P : MvPolynomial (Fin m) E) :
    pderiv (l, K) (substGenericPoint b P) = substGenericPoint b (pderiv l P) * C (b K) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C e => simp [substGenericPoint]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | mul_X p i hp =>
    have hX : substGenericPoint b (X i : MvPolynomial (Fin m) E) = genericPoint b i := by simp [substGenericPoint]
    rw [map_mul, hX, Derivation.leibniz, Derivation.leibniz, hp, pderiv_genericPoint]
    simp only [smul_eq_mul, map_add, map_mul, hX]
    by_cases h : i = l
    · subst h
      simp only [if_true, pderiv_X_self, map_one]
      ring
    · rw [if_neg h, pderiv_X_of_ne h]
      simp only [map_zero]
      ring

theorem eval₂_substGenericPoint {F : Type u} [CommRing F] (χ : E →+* F) (ŷ : Fin m × Fin n → F)
    (P : MvPolynomial (Fin m) E) :
    eval₂ χ ŷ (substGenericPoint b P) = eval₂ χ (fun i => ∑ K, ŷ (i, K) * χ (b K)) P := by
  induction P using MvPolynomial.induction_on with
  | C e => simp [substGenericPoint]
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, eval₂_mul, hp, eval₂_X]
    congr 1
    simp [substGenericPoint, genericPoint, eval₂_sum]

theorem eval₂_eq_sum_eval₂_mul_basis {F : Type u} [CommRing F] {σ : Type*} (χ : E →+* F) (π : A →+* F)
    (hχ : χ.comp (algebraMap A E) = π) (ŷ : σ → F) (Q : MvPolynomial σ E) (R : Fin n → MvPolynomial σ A)
    (h : Q = ∑ J, map (algebraMap A E) (R J) * C (b J)) :
    eval₂ χ ŷ Q = ∑ J, eval₂ π ŷ (R J) * χ (b J) := by
  rw [h, eval₂_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [eval₂_mul, eval₂_map, hχ, eval₂_C]

variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem isHenselianFunctionWithResidue_eval_of_mk_eq (I : Ideal A) (c a : A) (h : Ideal.Quotient.mk I a = Ideal.Quotient.mk I c) :
    IsHenselianFunctionWithResidue I (fun π : A →+* F => π c) a :=
  isHenselianFunctionWithResidue_of_sub_mem (isHenselianFunctionWithResidue_apply c) (Ideal.Quotient.eq.1 h.symm)

theorem exists_isHenselianFunction_basis_coords [Module.Finite A E] (I : Ideal A) (p : HenselSystem E (I.map (algebraMap A E)))
    (z : MvPolynomial (Fin p.m) E) :
    ∃ gs : Fin n → (A →+* F) → F, (∀ J, IsHenselianFunction I (gs J)) ∧ ∀ π : A →+* F, IsAdmissiblePoint I π →
      ∀ χ : E →+* F, χ.comp (algebraMap A E) = π → ∀ t, p.IsHenselSolution χ t →
        eval₂ χ t z = ∑ J, gs J π * χ (b J) := by
  classical
  let w₀ : Fin p.m × Fin n → A := fun x => b.repr (p.y₀ x.1) x.2
  have hw : ∀ i, ∑ K, algebraMap A E (w₀ (i, K)) * b K = p.y₀ i := fun i => by
    conv_rhs => rw [← b.sum_repr (p.y₀ i)]
    simp only [Algebra.smul_def, w₀]
  choose R hR using fun i => exists_eq_sum_map_mul_C_basis b (substGenericPoint b (p.G i))
  let H : Fin p.m × Fin n → MvPolynomial (Fin p.m × Fin n) A := fun x => R x.1 x.2
  have hev : ∀ P, aeval (fun k => algebraMap A E (w₀ k)) (substGenericPoint b P) = aeval p.y₀ P := fun P => by
    rw [substGenericPoint, comp_aeval_apply]
    congr 2
    funext i
    simp only [genericPoint, map_sum, map_mul, aeval_X, aeval_C]
    exact hw i
  have hH : ∀ x, aeval w₀ (H x) ∈ I := by
    rintro ⟨i, J⟩
    show aeval w₀ (R i J) ∈ I
    rw [← repr_aeval_algebraMap_of_eq_sum b w₀ _ _ (hR i) J, hev]
    exact repr_mem_of_mem_map b I (p.hG i) J
  have hJm : (Matrix.of fun x y => aeval w₀ (pderiv y (H x))) = restrictScalarsMatrix b (jacobian p.G p.y₀) := by
    ext ⟨i, J⟩ ⟨l, K⟩
    have hd : pderiv (l, K) (substGenericPoint b (p.G i)) =
        ∑ J', map (algebraMap A E) (pderiv (l, K) (R i J')) * C (b J') := by
      conv_lhs => rw [hR i, map_sum]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [Derivation.leibniz, pderiv_C, smul_zero, zero_add, smul_eq_mul, pderiv_map, mul_comm]
    have h1 := repr_aeval_algebraMap_of_eq_sum b w₀ _ _ hd J
    simp only [Matrix.of_apply, restrictScalarsMatrix, jacobian, H]
    rw [← h1, pderiv_substGenericPoint, map_mul, hev, aeval_C]
    rfl
  have hJ : ∃ u : A, u * (Matrix.of fun x y => aeval w₀ (pderiv y (H x))).det - 1 ∈ I := by
    rw [hJm]
    exact exists_mul_det_restrictScalarsMatrix_sub_one_mem b I _ p.hJ
  obtain ⟨q, e, h0, hs⟩ := exists_henselSystem_of_fintype (F := F) H w₀ hH hJ
  have hex : ∀ π : A →+* F, IsAdmissiblePoint I π → ∃ y, q.IsHenselSolution π y := fun π hπ => (existsUnique_isHenselSolution q π hπ).exists
  let sol : (A →+* F) → Fin q.m → F := fun π => if h : IsAdmissiblePoint I π then (hex π h).choose else 0
  have hsolP : ∀ π, IsAdmissiblePoint I π → q.IsHenselSolution π (sol π) := fun π h => by
    simp only [sol, h, dif_pos]
    exact (hex π h).choose_spec
  have hy : ∀ k, IsHenselianFunctionWithResidue I (fun π => sol π (e k)) (w₀ k) := fun k =>
    ⟨q, X (e k), by simp [h0], fun π hπ y hy => by
      rw [eval₂_X]
      show sol π (e k) = y (e k)
      rw [(existsUnique_isHenselSolution q π hπ).unique (hsolP π hπ) hy]⟩
  obtain ⟨Z, hZ⟩ := exists_eq_sum_map_mul_C_basis b (substGenericPoint b z)
  refine ⟨fun J π => eval₂ π (fun k => sol π (e k)) (Z J), fun J => ?_, fun π hπ χ hχ t ht => ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
      (eval₂ (Ideal.Quotient.mk I) (fun l => Ideal.Quotient.mk I (w₀ l)) (Z J))
    exact ⟨a, isHenselianFunctionWithResidue_eval₂ (fun π => π) (Ideal.Quotient.mk I) (fun c a h => isHenselianFunctionWithResidue_eval_of_mk_eq I c a h)
      (fun π k => sol π (e k)) w₀ hy (Z J) a ha⟩
  obtain ⟨s1, s2⟩ := (hs π (sol π)).1 (hsolP π hπ)
  have hA := isAdmissiblePoint_map_of_comp_algebraMap I π hπ χ hχ
  have hχπ : ∀ a, χ (algebraMap A E a) = π a := fun a => by rw [← hχ]; rfl
  set ŷ : Fin p.m × Fin n → F := fun k => sol π (e k) with hŷ
  have ht' : p.IsHenselSolution χ (fun i => ∑ K, ŷ (i, K) * χ (b K)) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [← eval₂_substGenericPoint, eval₂_eq_sum_eval₂_mul_basis b χ π hχ ŷ _ _ (hR i)]
      refine Finset.sum_eq_zero fun J _ => ?_
      have := s1 (i, J)
      simp only [H] at this
      rw [show ŷ = sol π ∘ e from rfl, this, zero_mul]
    · have e1 : χ (p.y₀ i) = ∑ K, π (w₀ (i, K)) * χ (b K) := by
        conv_lhs => rw [← hw i, map_sum]
        simp only [map_mul, hχπ]
      rw [e1, ← Finset.sum_sub_distrib]
      refine norm_sum_lt_of_forall_norm_lt _ _ _ one_pos fun K _ => ?_
      rw [← sub_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hA.1 _)) (s2 (i, K))
  rw [(existsUnique_isHenselSolution p χ hA).unique ht ht', ← eval₂_substGenericPoint, eval₂_eq_sum_eval₂_mul_basis b χ π hχ ŷ _ _ hZ]

end IsHenselianFunction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
