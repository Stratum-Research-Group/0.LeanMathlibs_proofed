import Desingularization.LogResolution.OrthonormalPBasis.CoeffPowRoot
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

section
variable {κ : Type u} [Field κ] {σ : Type}

lemma algHom_apply_aeval {τ : Type} {B : Type*} [CommRing B] [Algebra κ B] (φ : MvPolynomial σ κ →ₐ[κ] B)
    (χ : τ → MvPolynomial σ κ) (q : MvPolynomial τ κ) :
    φ (aeval χ q) = aeval (fun j => φ (χ j)) q := by
  rw [← AlgHom.comp_apply, comp_aeval]

def IsAdditive (q : MvPolynomial σ κ) : Prop :=
  aeval (fun j => (X (Sum.inl j) + X (Sum.inr j) : MvPolynomial (σ ⊕ σ) κ)) q =
    rename Sum.inl q + rename Sum.inr q

lemma aeval_add_of_isAdditive {q : MvPolynomial σ κ} (hq : IsAdditive q) {R : Type*} [CommRing R] [Algebra κ R]
    (u v : σ → R) : aeval (u + v) q = aeval u q + aeval v q := by
  have h := congrArg (aeval (Sum.elim u v)) hq
  rw [map_add, aeval_rename, aeval_rename, algHom_apply_aeval] at h
  have e1 : (fun j => aeval (Sum.elim u v)
      (X (Sum.inl j) + X (Sum.inr j) : MvPolynomial (σ ⊕ σ) κ)) = u + v := by
    funext j; simp
  rw [e1] at h
  rw [h]; rfl

lemma isAdditive_aeval {τ : Type} (χ : τ → MvPolynomial σ κ) (hχ : ∀ j, IsAdditive (χ j))
    (q : MvPolynomial τ κ) (hq : IsAdditive q) : IsAdditive (aeval χ q) := by
  unfold IsAdditive
  rw [algHom_apply_aeval, algHom_apply_aeval (rename Sum.inl), algHom_apply_aeval (rename Sum.inr)]
  have e1 : (fun j => aeval (fun j => (X (Sum.inl j) + X (Sum.inr j) : MvPolynomial (σ ⊕ σ) κ))
      (χ j)) = (fun j => rename Sum.inl (χ j)) + (fun j => rename Sum.inr (χ j)) := by
    funext j; exact hχ j
  rw [e1, aeval_add_of_isAdditive hq]

lemma isAdditive_X (j : σ) : IsAdditive (X j : MvPolynomial σ κ) := by
  simp [IsAdditive]

lemma isAdditive_sub {q q' : MvPolynomial σ κ} (h : IsAdditive q) (h' : IsAdditive q') : IsAdditive (q - q') := by
  unfold IsAdditive at *; rw [map_sub, h, h', map_sub, map_sub]; ring

lemma isAdditive_C_mul {q : MvPolynomial σ κ} (h : IsAdditive q) (a : κ) : IsAdditive (C a * q) := by
  unfold IsAdditive at *; rw [map_mul, h, map_mul, map_mul]; simp; ring

lemma isAdditive_X_pow_prime_pow {p : ℕ} [Fact p.Prime] [CharP κ p] (j : σ) (k : ℕ) :
    IsAdditive (X j ^ p ^ k : MvPolynomial σ κ) := by
  unfold IsAdditive
  simp only [map_pow, aeval_X, rename_X]
  exact add_pow_char_pow (X (Sum.inl j) : MvPolynomial (σ ⊕ σ) κ) (X (Sum.inr j)) p k

end

section
variable (p : ℕ) {κ : Type u} [Field κ]

lemma map_evalAdditivePolynomial {σ : Type} {B : Type u} [CommRing B] [Algebra κ B] {r : ℕ} (d : Fin r → ℕ)
    (α : Fin r → ℕ → κ) (φ : MvPolynomial σ κ →ₐ[κ] B) (y : Fin r → MvPolynomial σ κ) :
    φ (evalAdditivePolynomial p d α y) = evalAdditivePolynomial p d α (fun l => φ (y l)) := by
  simp [evalAdditivePolynomial, map_sum, map_mul, map_pow]

def HasAdditiveNormalForm {s : ℕ} (L : MvPolynomial (Fin s) κ) : Prop :=
  ∃ (r e : ℕ) (ψ : Fin (r + e) → MvPolynomial (Fin s) κ) (ψ' : Fin s → MvPolynomial (Fin (r + e)) κ)
    (d' : Fin r → ℕ) (α' : Fin r → ℕ → κ), 0 < r ∧ r + e = s ∧ IsAnisotropicPrincipalPart p d' α' ∧
    (∀ i, aeval ψ' (ψ i) = X i) ∧ (∀ i, aeval ψ (ψ' i) = X i) ∧ (∀ i, IsAdditive (ψ i)) ∧
    L = evalAdditivePolynomial p d' α' (fun l => ψ (Fin.castAdd e l))

lemma hasAdditiveNormalForm_aeval_of_isAdditive {s : ℕ} (L : MvPolynomial (Fin s) κ) (hL : HasAdditiveNormalForm p L) (χ φ : Fin s → MvPolynomial (Fin s) κ)
    (h1 : ∀ i, aeval φ (χ i) = X i) (h2 : ∀ i, aeval χ (φ i) = X i) (hχ : ∀ i, IsAdditive (χ i)) :
    HasAdditiveNormalForm p (aeval χ L) := by
  obtain ⟨r, e, ψ, ψ', d', α', hr, hre, hA, hi1, hi2, hadd, hLe⟩ := hL
  refine ⟨r, e, fun i => aeval χ (ψ i), fun i => aeval ψ' (φ i), d', α', hr, hre, hA, ?_, ?_,
    fun i => isAdditive_aeval χ hχ _ (hadd i), ?_⟩
  · intro i
    rw [algHom_apply_aeval]
    have : (fun j => aeval (fun i => aeval ψ' (φ i)) (χ j)) = ψ' := by
      funext j; rw [← algHom_apply_aeval (aeval ψ') φ (χ j), h1, aeval_X]
    rw [this, hi1]
  · intro i
    rw [algHom_apply_aeval]
    have : (fun j => aeval (fun i => aeval χ (ψ i)) (ψ' j)) = χ := by
      funext j; rw [← algHom_apply_aeval (aeval χ) ψ (ψ' j), hi2, aeval_X]
    rw [this, h2]
  · rw [hLe, map_evalAdditivePolynomial]

end
end Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm
