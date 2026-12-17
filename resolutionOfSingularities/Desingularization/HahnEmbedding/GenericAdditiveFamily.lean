import Desingularization.HahnEmbedding.PolynomialParametrization
open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u v w

lemma aeval_eq_zero_of_injective_specialization {L κ R : Type*} [Field L] [Field κ] [Algebra L κ] [CommRing R] (Ψ Ψ' : R →+* κ)
    (ι₀ : L →+* R) (hΨ : Function.Injective Ψ) (h0 : ∀ c, Ψ (ι₀ c) = algebraMap L κ c)
    (h0' : ∀ c, Ψ' (ι₀ c) = algebraMap L κ c) {σ : Type*} (x : σ → R) (f : MvPolynomial σ L)
    (hf : MvPolynomial.aeval (fun i => Ψ (x i)) f = 0) :
    MvPolynomial.aeval (fun i => Ψ' (x i)) f = 0 := by
  have e1 : ∀ (Φ : R →+* κ), (∀ c, Φ (ι₀ c) = algebraMap L κ c) →
      MvPolynomial.aeval (fun i => Φ (x i)) f = Φ (MvPolynomial.eval₂ ι₀ x f) := by
    intro Φ hΦ
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
    congr 1
    exact RingHom.ext fun c => (hΦ c).symm
  rw [e1 Ψ h0] at hf
  rw [e1 Ψ' h0', (map_eq_zero_iff Ψ hΨ).1 hf, map_zero]

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}

structure GenericAdditiveFamily (h : (Fin N → κ) → κ → G) (u : MvPolynomial (Fin N) L) : Prop where
  u0 : u ≠ 0
  eqv : ∀ (σ : κ ≃ₐ[L] κ) α s, MvPolynomial.aeval α u ≠ 0 →
    σ • h α s = h (fun i => σ (α i)) (σ s)
  gen : ∀ α, IsGenericTupleOver L ∅ α → (∀ s t, h α (s + t) = h α s * h α t) ∧ (∃ s, h α s ≠ 1) ∧
    ∀ β s t, IsGenericTupleOver L ∅ β → Commute (h α s) (h β t)
  spec : ∀ (m : ℕ) (ε : Fin m → ℤ) (α α' : Fin m → Fin N → κ) (s s' : Fin m → κ),
    (∀ j, MvPolynomial.aeval (α j) u ≠ 0) → (∀ j, MvPolynomial.aeval (α' j) u ≠ 0) →
    (∀ f : MvPolynomial _ L, MvPolynomial.aeval (affinePoint α s) f = 0 →
      MvPolynomial.aeval (affinePoint α' s') f = 0) →
    valueWord h ε α s = 1 → valueWord h ε α' s' = 1

noncomputable def wordProduct (h : (Fin N → κ) → κ → G) {m : ℕ} (β : Fin m → Fin N → κ) (z : Fin m → κ) :
    G := valueWord h (fun _ => 1) β z

variable {h : (Fin N → κ) → κ → G}

@[simp] lemma wordProduct_of_fin_zero (β : Fin 0 → Fin N → κ) (z : Fin 0 → κ) : wordProduct h β z = 1 := by
  simp [wordProduct, valueWord]

lemma wordProduct_succ {m : ℕ} (β : Fin (m + 1) → Fin N → κ) (z : Fin (m + 1) → κ) :
    wordProduct h β z = h (β 0) (z 0) * wordProduct h (Fin.tail β) (Fin.tail z) := by
  simp [wordProduct, valueWord, List.ofFn_succ, Fin.tail]

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G}

lemma wordProduct_zero {m : ℕ} {β : Fin m → Fin N → κ} (hA : ∀ j, IsAdditiveToMul (h (β j))) :
    wordProduct h β 0 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordProduct_succ, Pi.zero_apply, (hA 0).map_zero, one_mul]
    exact ih (β := Fin.tail β) fun j => hA j.succ

lemma commute_wordProduct {m : ℕ} {β : Fin m → Fin N → κ} {z : Fin m → κ} {x : G}
    (hc : ∀ j, Commute x (h (β j) (z j))) : Commute x (wordProduct h β z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordProduct_succ]
    exact (hc 0).mul_right (ih (β := Fin.tail β) (z := Fin.tail z) fun j => hc j.succ)

lemma isAdditiveToMul_wordProduct_of_commute {m : ℕ} {β : Fin m → Fin N → κ} (hA : ∀ j, IsAdditiveToMul (h (β j)))
    (hC : ∀ i j s t, Commute (h (β i) s) (h (β j) t)) : IsAdditiveToMul (wordProduct h β) := by
  induction m with
  | zero => intro s t; simp
  | succ m ih =>
    intro s t
    rw [wordProduct_succ, wordProduct_succ, wordProduct_succ, Pi.add_apply, hA 0,
      show Fin.tail (s + t) = Fin.tail s + Fin.tail t from rfl,
      ih (β := Fin.tail β) (fun j => hA j.succ) (fun i j => hC i.succ j.succ)]
    have hc : Commute (h (β 0) (t 0)) (wordProduct h (Fin.tail β) (Fin.tail s)) :=
      commute_wordProduct fun j => hC 0 j.succ _ _
    simp only [mul_assoc]
    rw [← mul_assoc (h _ (t 0)), hc.eq, mul_assoc]

lemma wordProduct_single {m : ℕ} {β : Fin m → Fin N → κ} (hA : ∀ j, IsAdditiveToMul (h (β j))) (j : Fin m)
    (s : κ) : wordProduct h β (Pi.single j s) = h (β j) s := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    rw [wordProduct_succ]
    cases j using Fin.cases with
    | zero =>
      have e1 : Fin.tail (Pi.single (0 : Fin (m + 1)) s : Fin (m + 1) → κ) = 0 := by
        funext k; simp [Fin.tail, Pi.single_apply, Fin.succ_ne_zero]
      rw [e1, wordProduct_zero (β := Fin.tail β) (fun j => hA j.succ), mul_one, Pi.single_eq_same]
    | succ j =>
      have e1 : Fin.tail (Pi.single j.succ s : Fin (m + 1) → κ) = Pi.single j s := by
        funext k; simp [Fin.tail, Pi.single_apply]
      have e2 : (Pi.single j.succ s : Fin (m + 1) → κ) 0 = 0 := by
        simp [Pi.single_apply, (Fin.succ_ne_zero j).symm]
      rw [e1, e2, (hA 0).map_zero, one_mul, ih (β := Fin.tail β) (fun j => hA j.succ)]
      rfl

lemma smul_wordProduct (σ : κ ≃ₐ[L] κ) {m : ℕ} {β : Fin m → Fin N → κ}
    (hσ : ∀ j s, σ • h (β j) s = h (fun i => σ (β j i)) (σ s)) (z : Fin m → κ) :
    σ • wordProduct h β z = wordProduct h (fun j i => σ (β j i)) (fun j => σ (z j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordProduct_succ, wordProduct_succ, smul_mul', hσ, ih (β := Fin.tail β) (fun j => hσ j.succ)]
    rfl

lemma wordProduct_update {m : ℕ} {β : Fin m → Fin N → κ} (hA : ∀ j, IsAdditiveToMul (h (β j)))
    (hC : ∀ i j s t, Commute (h (β i) s) (h (β j) t)) (l : Fin m) (a : Fin N → κ)
    (ha : IsAdditiveToMul (h a)) (hC' : ∀ i j s t, Commute (h (Function.update β l a i) s)
      (h (Function.update β l a j) t)) (z : Fin m → κ) :
    wordProduct h (Function.update β l a) z = h a (z l) * wordProduct h β (Function.update z l 0) := by
  classical
  have hA' : ∀ j, IsAdditiveToMul (h (Function.update β l a j)) := by
    intro j; by_cases hj : j = l
    · subst hj; simpa using ha
    · simpa [hj] using hA j
  have ez : z = Pi.single l (z l) + Function.update z l 0 := by
    funext i; by_cases hi : i = l
    · subst hi; simp
    · simp [hi]
  have hup : ∀ s t : Fin m → κ, Function.update (s + t) l 0 =
      Function.update s l 0 + Function.update t l 0 := by
    intro s t; funext i; by_cases hi : i = l
    · subst hi; simp
    · simp [hi]
  conv_lhs => rw [ez]
  rw [isAdditiveToMul_wordProduct_of_commute hA' hC', wordProduct_single hA', Function.update_self]
  congr 1
  refine isAdditiveToMul_ext (F := fun z => wordProduct h (Function.update β l a) (Function.update z l 0))
    (F' := fun z => wordProduct h β (Function.update z l 0)) ?_ ?_ ?_ z
  · intro s t; beta_reduce; rw [hup, isAdditiveToMul_wordProduct_of_commute hA' hC']
  · intro s t; beta_reduce; rw [hup, isAdditiveToMul_wordProduct_of_commute hA hC]
  · intro j s
    beta_reduce
    by_cases hj : j = l
    · subst hj
      have : Function.update (Pi.single j s : Fin m → κ) j 0 = 0 := by
        funext i; by_cases hi : i = j
        · subst hi; simp
        · simp [hi]
      rw [this, wordProduct_zero hA', wordProduct_zero hA]
    · have : Function.update (Pi.single j s : Fin m → κ) l 0 = Pi.single j s := by
        funext i; by_cases hi : i = l
        · subst hi; simp [Pi.single_apply, Ne.symm hj]
        · simp [hi]
      rw [this, wordProduct_single hA', wordProduct_single hA, Function.update_of_ne hj]

end

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords
