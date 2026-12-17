import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.PolynomialParametrizationExistence
open Set Polynomial Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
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

structure IsEquivariantAdditiveFamily (h : (Fin N → κ) → κ → G) (u : MvPolynomial (Fin N) L) : Prop where
  u0 : u ≠ 0
  eqv : ∀ (σ : κ ≃ₐ[L] κ) α s, MvPolynomial.aeval α u ≠ 0 →
    σ • h α s = h (fun i => σ (α i)) (σ s)
  gen : ∀ α, IsAlgebraicallyGenericOver L ∅ α → (∀ s t, h α (s + t) = h α s * h α t) ∧ (∃ s, h α s ≠ 1) ∧
    ∀ β s t, IsAlgebraicallyGenericOver L ∅ β → Commute (h α s) (h β t)
  spec : ∀ (m : ℕ) (ε : Fin m → ℤ) (α α' : Fin m → Fin N → κ) (s s' : Fin m → κ),
    (∀ j, MvPolynomial.aeval (α j) u ≠ 0) → (∀ j, MvPolynomial.aeval (α' j) u ≠ 0) →
    (∀ f : MvPolynomial _ L, MvPolynomial.aeval (affinePoint α s) f = 0 →
      MvPolynomial.aeval (affinePoint α' s') f = 0) →
    wordEval h ε α s = 1 → wordEval h ε α' s' = 1

noncomputable def thetaProduct (h : (Fin N → κ) → κ → G) {m : ℕ} (β : Fin m → Fin N → κ) (z : Fin m → κ) :
    G := wordEval h (fun _ => 1) β z

variable {h : (Fin N → κ) → κ → G}

@[simp] lemma thetaProduct_of_fin_zero (β : Fin 0 → Fin N → κ) (z : Fin 0 → κ) : thetaProduct h β z = 1 := by
  simp [thetaProduct, wordEval]

lemma thetaProduct_succ {m : ℕ} (β : Fin (m + 1) → Fin N → κ) (z : Fin (m + 1) → κ) :
    thetaProduct h β z = h (β 0) (z 0) * thetaProduct h (Fin.tail β) (Fin.tail z) := by
  simp [thetaProduct, wordEval, List.ofFn_succ, Fin.tail]

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G}

lemma thetaProduct_zero {m : ℕ} {β : Fin m → Fin N → κ} (hA : ∀ j, IsAdditive (h (β j))) :
    thetaProduct h β 0 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [thetaProduct_succ, Pi.zero_apply, (hA 0).map_zero, one_mul]
    exact ih (β := Fin.tail β) fun j => hA j.succ

lemma commute_thetaProduct {m : ℕ} {β : Fin m → Fin N → κ} {z : Fin m → κ} {x : G}
    (hc : ∀ j, Commute x (h (β j) (z j))) : Commute x (thetaProduct h β z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [thetaProduct_succ]
    exact (hc 0).mul_right (ih (β := Fin.tail β) (z := Fin.tail z) fun j => hc j.succ)

lemma isAdditive_thetaProduct_of_commute {m : ℕ} {β : Fin m → Fin N → κ} (hA : ∀ j, IsAdditive (h (β j)))
    (hC : ∀ i j s t, Commute (h (β i) s) (h (β j) t)) : IsAdditive (thetaProduct h β) := by
  induction m with
  | zero => intro s t; simp
  | succ m ih =>
    intro s t
    rw [thetaProduct_succ, thetaProduct_succ, thetaProduct_succ, Pi.add_apply, hA 0,
      show Fin.tail (s + t) = Fin.tail s + Fin.tail t from rfl,
      ih (β := Fin.tail β) (fun j => hA j.succ) (fun i j => hC i.succ j.succ)]
    have hc : Commute (h (β 0) (t 0)) (thetaProduct h (Fin.tail β) (Fin.tail s)) :=
      commute_thetaProduct fun j => hC 0 j.succ _ _
    simp only [mul_assoc]
    rw [← mul_assoc (h _ (t 0)), hc.eq, mul_assoc]

lemma thetaProduct_single {m : ℕ} {β : Fin m → Fin N → κ} (hA : ∀ j, IsAdditive (h (β j))) (j : Fin m)
    (s : κ) : thetaProduct h β (Pi.single j s) = h (β j) s := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    rw [thetaProduct_succ]
    cases j using Fin.cases with
    | zero =>
      have e1 : Fin.tail (Pi.single (0 : Fin (m + 1)) s : Fin (m + 1) → κ) = 0 := by
        funext k; simp [Fin.tail, Pi.single_apply, Fin.succ_ne_zero]
      rw [e1, thetaProduct_zero (β := Fin.tail β) (fun j => hA j.succ), mul_one, Pi.single_eq_same]
    | succ j =>
      have e1 : Fin.tail (Pi.single j.succ s : Fin (m + 1) → κ) = Pi.single j s := by
        funext k; simp [Fin.tail, Pi.single_apply]
      have e2 : (Pi.single j.succ s : Fin (m + 1) → κ) 0 = 0 := by
        simp [Pi.single_apply, (Fin.succ_ne_zero j).symm]
      rw [e1, e2, (hA 0).map_zero, one_mul, ih (β := Fin.tail β) (fun j => hA j.succ)]
      rfl

lemma smul_thetaProduct (σ : κ ≃ₐ[L] κ) {m : ℕ} {β : Fin m → Fin N → κ}
    (hσ : ∀ j s, σ • h (β j) s = h (fun i => σ (β j i)) (σ s)) (z : Fin m → κ) :
    σ • thetaProduct h β z = thetaProduct h (fun j i => σ (β j i)) (fun j => σ (z j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [thetaProduct_succ, thetaProduct_succ, smul_mul', hσ, ih (β := Fin.tail β) (fun j => hσ j.succ)]
    rfl

lemma thetaProduct_update {m : ℕ} {β : Fin m → Fin N → κ} (hA : ∀ j, IsAdditive (h (β j)))
    (hC : ∀ i j s t, Commute (h (β i) s) (h (β j) t)) (l : Fin m) (a : Fin N → κ)
    (ha : IsAdditive (h a)) (hC' : ∀ i j s t, Commute (h (Function.update β l a i) s)
      (h (Function.update β l a j) t)) (z : Fin m → κ) :
    thetaProduct h (Function.update β l a) z = h a (z l) * thetaProduct h β (Function.update z l 0) := by
  classical
  have hA' : ∀ j, IsAdditive (h (Function.update β l a j)) := by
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
  rw [isAdditive_thetaProduct_of_commute hA' hC', thetaProduct_single hA', Function.update_self]
  congr 1
  refine isAdditive_ext (F := fun z => thetaProduct h (Function.update β l a) (Function.update z l 0))
    (F' := fun z => thetaProduct h β (Function.update z l 0)) ?_ ?_ ?_ z
  · intro s t; beta_reduce; rw [hup, isAdditive_thetaProduct_of_commute hA' hC']
  · intro s t; beta_reduce; rw [hup, isAdditive_thetaProduct_of_commute hA hC]
  · intro j s
    beta_reduce
    by_cases hj : j = l
    · subst hj
      have : Function.update (Pi.single j s : Fin m → κ) j 0 = 0 := by
        funext i; by_cases hi : i = j
        · subst hi; simp
        · simp [hi]
      rw [this, thetaProduct_zero hA', thetaProduct_zero hA]
    · have : Function.update (Pi.single j s : Fin m → κ) l 0 = Pi.single j s := by
        funext i; by_cases hi : i = l
        · subst hi; simp [Pi.single_apply, Ne.symm hj]
        · simp [hi]
      rw [this, thetaProduct_single hA', thetaProduct_single hA, Function.update_of_ne hj]

end

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
