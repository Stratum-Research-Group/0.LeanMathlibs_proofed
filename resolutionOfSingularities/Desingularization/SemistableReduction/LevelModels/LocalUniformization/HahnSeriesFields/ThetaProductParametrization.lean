import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GenericSubgroup
open Set Polynomial Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  {p : ℕ} [Fact p.Prime] [CharP κ p]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

variable (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : IsEquivariantAdditiveFamily h u) {n : ℕ}
  (hF : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) {e : ℕ}
  (he : ∀ β : Fin e → Fin N → κ, IsJointlyGeneric L ∅ β → (e : ℕ∞) ≤ genericDim (κ ≃ₐ[L] κ)
    (AlgebraicIndependent.matroid L κ) (imageClosure h β))
  (hL1 : ∀ (α : Fin N → κ) (β : Fin e → Fin N → κ),
    IsJointlyGeneric L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ) → ∀ s, ∃ z, thetaProduct h β z = h α s)
include hinf H hF he

lemma aeval_ne_zero_and_isJointlyGeneric_of_cons {α : Fin N → κ} {β : Fin e → Fin N → κ}
    (hab : IsJointlyGeneric L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ)) :
    (∀ j, MvPolynomial.aeval (β j) u ≠ 0) ∧ MvPolynomial.aeval α u ≠ 0 ∧ IsJointlyGeneric L ∅ β := by
  refine ⟨fun j => by simpa using hab.aeval_ne_zero H isRkFinite_empty j.succ, by simpa using hab.aeval_ne_zero H isRkFinite_empty 0,
    ?_⟩
  have := (isGenericOver_and_isJointlyGeneric_of_cons isRkFinite_empty hab).2
  rw [empty_union] at this
  exact isGenericOver_mono isRkFinite_empty (isRkFinite_range_of_finite α) (empty_subset _) this

omit hinf H hF he in
lemma thetaProduct_sub {m : ℕ} {β : Fin m → Fin N → κ} (hadd : IsAdditive (thetaProduct h β)) (a b : Fin m → κ) :
    thetaProduct h β (a - b) = thetaProduct h β a * (thetaProduct h β b)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← hadd, sub_add_cancel]

lemma noPolynomialLineInKernel_thetaProduct {β : Fin e → Fin N → κ} (hβ : IsJointlyGeneric L ∅ β) : NoPolynomialLineInKernel p (thetaProduct h β) :=
  noPolynomialLineInKernel_of_forall_mem_closure hinf p (isRkFinite_range_uncurry β) fun _ hz i =>
    mem_closure_of_thetaProduct_eq_one hinf H hF (hβ.aeval_ne_zero H isRkFinite_empty) (he β hβ) hz i

include hL1 in
lemma exists_isPolynomialParametrization_thetaProduct_of_cons {α : Fin N → κ} {β : Fin e → Fin N → κ}
    (hab : IsJointlyGeneric L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ)) :
    ∃ P Q, IsPolynomialParametrization p (h α) (thetaProduct h β) P Q ∧
      CoeffsMem (stabilizerInvariantField L (range α ∪ range fun x : Fin e × Fin N => β x.1 x.2) : Set κ) P ∧
      ∀ l, CoeffsMem (stabilizerInvariantField L (range α ∪ range fun x : Fin e × Fin N => β x.1 x.2) : Set κ) (Q l) := by
  obtain ⟨hUβ, hUα, hβ⟩ := aeval_ne_zero_and_isJointlyGeneric_of_cons hinf H hF he hab
  set S := range α ∪ range fun x : Fin e × Fin N => β x.1 x.2
  have fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S :=
    (isRkFinite_range_of_finite α).union (isRkFinite_range_uncurry β)
  refine exists_isPolynomialParametrization_coeffsMem p hinf (isAdditive_thetaProduct_of_aeval_ne_zero hinf H hUβ) fS
    (fun σ hσ z => smul_thetaProduct_of_mem_fixingSubgroup H hUβ (mem_fixingSubgroup_of_subset hσ subset_union_right) z)
    (fun z hz i => (AlgebraicIndependent.matroid L κ).closure_subset_closure subset_union_right
      (mem_closure_of_thetaProduct_eq_one hinf H hF hUβ (he β hβ) hz i))
    (isAdditive_of_aeval_ne_zero hinf H hUα) (fun σ hσ s => ?_) (hL1 α β hab)
  rw [H.eqv σ α s hUα]
  congr 1
  funext i
  exact mem_fixingSubgroup_iff.1 hσ _ (Or.inl ⟨i, rfl⟩)

lemma natDegree_le_of_isPolynomialParametrization_thetaProduct {α : Fin N → κ} {β : Fin e → Fin N → κ}
    (hab : IsJointlyGeneric L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ)) {P : κ[X]} {Q : Fin e → κ[X]}
    (hpar : IsPolynomialParametrization p (h α) (thetaProduct h β) P Q) (l : Fin e) : (Q l).natDegree ≤ P.natDegree := by
  classical
  obtain ⟨hUβ, hUα, hβ⟩ := aeval_ne_zero_and_isJointlyGeneric_of_cons hinf H hF he hab
  by_cases hq : Q l = 0
  · rw [hq, natDegree_zero]; exact Nat.zero_le _
  set γ : Fin (e + 1) → Fin N → κ := Fin.cons α β
  set τ := Equiv.swap (0 : Fin (e + 1)) l.succ
  have hγ' : IsJointlyGeneric L ∅ (fun j => γ (τ j)) := hab.comp isRkFinite_empty τ.injective
  obtain ⟨σ, -, hσ⟩ := exists_mem_fixingSubgroup_apply_eq_of_isGenericOver isRkFinite_empty hab hγ'
  have e4 : (fun i => σ (α i)) = β l := by
    funext i; have := hσ (0, i); simpa [γ, τ, Equiv.swap_apply_left] using this
  have e3 : (fun j i => σ (β j i)) = Function.update β l α := by
    funext j i
    have := hσ (j.succ, i)
    by_cases hj : j = l
    · subst hj; simpa [γ, τ, Equiv.swap_apply_right] using this
    · have hne : j.succ ≠ l.succ := fun h' => hj (Fin.succ_injective _ h')
      have h7 : σ (γ j.succ i) = γ (τ j.succ) i := this
      rw [show τ j.succ = j.succ from Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) hne] at h7
      simpa [γ, hj] using h7
  have hUup : ∀ j, MvPolynomial.aeval (Function.update β l α j) u ≠ 0 := by
    intro j; by_cases hj : j = l
    · subst hj; simpa using hUα
    · simpa [hj] using hUβ j
  have hparσ := isPolynomialParametrization_map (p := p) σ (f' := h (β l)) (Θ' := thetaProduct h (Function.update β l α))
    (fun s => by rw [H.eqv σ α s hUα, e4]) (fun z => by
      rw [smul_thetaProduct σ (fun j s => H.eqv σ (β j) s (hUβ j)), e3]) hpar
  have hadd := isAdditive_thetaProduct_of_aeval_ne_zero hinf H hUβ
  let Qσ : Fin e → κ[X] := fun l' => (Q l').map (σ : κ →+* κ)
  let Pσ : κ[X] := P.map (σ : κ →+* κ)
  let R : Fin e → κ[X] := fun l' => if l' = l then Pσ else -Qσ l'
  have hpar2 : IsPolynomialParametrization p (h α) (thetaProduct h β) (Qσ l) R := by
    refine ⟨(Polynomial.map_ne_zero_iff σ.injective).2 hq, fun t => ?_⟩
    have k := hparσ.2 t
    rw [thetaProduct_update (fun j => isAdditive_of_aeval_ne_zero hinf H (hUβ j))
      (fun i j => commute_of_aeval_ne_zero hinf H (hUβ i) (hUβ j)) l α (isAdditive_of_aeval_ne_zero hinf H hUα)
      (fun i j => commute_of_aeval_ne_zero hinf H (hUup i) (hUup j))] at k
    have e5 : (fun l' => evalAdditive p (R l') t) = Pi.single l (evalAdditive p Pσ t) -
        Function.update (fun l' => evalAdditive p (Qσ l') t) l 0 := by
      funext l'
      by_cases hl : l' = l
      · subst hl; simp [R]
      · simp [R, hl, evalAdditive_neg_left]
    rw [e5, thetaProduct_sub hadd, thetaProduct_single (fun j => isAdditive_of_aeval_ne_zero hinf H (hUβ j)), k]
    exact (mul_inv_cancel_right _ _).symm
  have := natDegree_le_of_isPolynomialParametrization_swap (isAdditive_thetaProduct_of_aeval_ne_zero hinf H hUβ) (noPolynomialLineInKernel_thetaProduct hinf H hF he hβ) hpar hpar2 l
    (natDegree_map_eq_of_injective σ.injective _)
    (by simp only [R, if_pos rfl, Pσ]; exact natDegree_map_eq_of_injective σ.injective _)
  exact this

include hL1 in
theorem exists_isPolynomialParametrization_det_ne_zero {α β : Fin e → Fin N → κ}
    (hab : IsJointlyGeneric L ∅ (fun x : Fin e ⊕ Fin e => Sum.elim α β x)) :
    ∃ (P : Fin e → κ[X]) (Q : Fin e → Fin e → κ[X]),
      (∀ i, IsPolynomialParametrization p (h (α i)) (thetaProduct h β) (P i) (Q i) ∧
        CoeffsMem (stabilizerInvariantField L (range (α i) ∪ range fun x : Fin e × Fin N => β x.1 x.2) : Set κ) (P i) ∧
        ∀ l, CoeffsMem (stabilizerInvariantField L (range (α i) ∪ range fun x : Fin e × Fin N => β x.1 x.2) : Set κ)
          (Q i l)) ∧
      (∀ i l, (Q i l).natDegree ≤ (P i).natDegree) ∧
      (Matrix.of fun i l => (Q i l).coeff (P i).natDegree).det ≠ 0 := by
  have c1 : ∀ i, IsJointlyGeneric L ∅ (Fin.cons (α i) β : Fin (e + 1) → Fin N → κ) := by
    intro i
    have := hab.comp isRkFinite_empty
      (f := (Fin.cons (Sum.inl i) Sum.inr : Fin (e + 1) → Fin e ⊕ Fin e))
      (Fin.cons_injective_iff.2 ⟨by simp, Sum.inr_injective⟩)
    have eq : (Fin.cons (α i) β : Fin (e + 1) → Fin N → κ) =
        fun j => Sum.elim α β ((Fin.cons (Sum.inl i) Sum.inr : Fin (e + 1) → Fin e ⊕ Fin e) j) := by
      funext j; cases j using Fin.cases <;> rfl
    rw [eq]; exact this
  have c2 : ∀ l, IsJointlyGeneric L ∅ (Fin.cons (β l) α : Fin (e + 1) → Fin N → κ) := by
    intro l
    have := hab.comp isRkFinite_empty
      (f := (Fin.cons (Sum.inr l) Sum.inl : Fin (e + 1) → Fin e ⊕ Fin e))
      (Fin.cons_injective_iff.2 ⟨by simp, Sum.inl_injective⟩)
    have eq : (Fin.cons (β l) α : Fin (e + 1) → Fin N → κ) =
        fun j => Sum.elim α β ((Fin.cons (Sum.inr l) Sum.inl : Fin (e + 1) → Fin e ⊕ Fin e) j) := by
      funext j; cases j using Fin.cases <;> rfl
    rw [eq]; exact this
  have hUα : ∀ i, MvPolynomial.aeval (α i) u ≠ 0 := fun i => hab.aeval_ne_zero H isRkFinite_empty (Sum.inl i)
  have hUβ : ∀ l, MvPolynomial.aeval (β l) u ≠ 0 := fun l => hab.aeval_ne_zero H isRkFinite_empty (Sum.inr l)
  have hβ : IsJointlyGeneric L ∅ β := hab.comp isRkFinite_empty Sum.inr_injective
  choose P Q hPQ hP hQ using fun i => exists_isPolynomialParametrization_thetaProduct_of_cons hinf H hF he hL1 (p := p) (c1 i)
  choose P' Q' hPQ' _ _ using fun l => exists_isPolynomialParametrization_thetaProduct_of_cons hinf H hF he hL1 (p := p) (c2 l)
  have d1 := fun i l => natDegree_le_of_isPolynomialParametrization_thetaProduct hinf H hF he (c1 i) (hPQ i) l
  have d2 := fun l i => natDegree_le_of_isPolynomialParametrization_thetaProduct hinf H hF he (c2 l) (hPQ' l) i
  refine ⟨P, Q, fun i => ⟨hPQ i, hP i, hQ i⟩, d1, ?_⟩
  exact det_coeff_ne_zero_of_isPolynomialParametrization (isAdditive_thetaProduct_of_aeval_ne_zero hinf H hUα) (isAdditive_thetaProduct_of_aeval_ne_zero hinf H hUβ) (noPolynomialLineInKernel_thetaProduct hinf H hF he hβ)
    (thetaProduct_single fun j => isAdditive_of_aeval_ne_zero hinf H (hUα j)) (thetaProduct_single fun j => isAdditive_of_aeval_ne_zero hinf H (hUβ j))
    hPQ hPQ' d1 d2

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
