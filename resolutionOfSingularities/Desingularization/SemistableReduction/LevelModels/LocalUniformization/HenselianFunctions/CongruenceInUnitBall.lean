import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DominantTerm
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def IsCongruentInUnitBall (z : Ω × Ω) : Prop := ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧ ‖z.1 - z.2‖ < 1

theorem IsCongruentInUnitBall.mul {a b : Ω × Ω} (ha : IsCongruentInUnitBall a) (hb : IsCongruentInUnitBall b) : IsCongruentInUnitBall (a * b) := by
  obtain ⟨a, a'⟩ := a
  obtain ⟨b, b'⟩ := b
  obtain ⟨h1, h2, h3⟩ := ha
  obtain ⟨g1, g2, g3⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · show ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ h1 (norm_nonneg _) g1
  · show ‖a' * b'‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ h2 (norm_nonneg _) g2
  · show ‖a * b - a' * b'‖ < 1
    rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      calc _ ≤ ‖a - a'‖ * 1 := mul_le_mul_of_nonneg_left g1 (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact h3
    · rw [norm_mul]
      calc _ ≤ 1 * ‖b - b'‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact g3

theorem IsCongruentInUnitBall.add {a b : Ω × Ω} (ha : IsCongruentInUnitBall a) (hb : IsCongruentInUnitBall b) : IsCongruentInUnitBall (a + b) := by
  obtain ⟨a, a'⟩ := a
  obtain ⟨b, b'⟩ := b
  obtain ⟨h1, h2, h3⟩ := ha
  obtain ⟨g1, g2, g3⟩ := hb
  refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 g1),
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 g2), ?_⟩
  show ‖a + b - (a' + b')‖ < 1
  rw [show a + b - (a' + b') = (a - a') + (b - b') by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h3 g3)

theorem IsCongruentInUnitBall.pow {a : Ω × Ω} (ha : IsCongruentInUnitBall a) (n : ℕ) : IsCongruentInUnitBall (a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨by simp, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul ha

theorem norm_aeval_le_one_and_sub_lt_one {m : ℕ} {x x' : Fin m → Ω} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hx' : ∀ i, ‖x' i‖ ≤ 1) (hxx : ∀ i, ‖x i - x' i‖ < 1) (P : MvPolynomial (Fin m) k)
    (hP : ∀ d, ‖algebraMap k Ω (P.coeff d)‖ ≤ 1) :
    ‖aeval x P‖ ≤ 1 ∧ ‖aeval x' P‖ ≤ 1 ∧ ‖aeval x P - aeval x' P‖ < 1 := by
  have hmon : ∀ d : Fin m →₀ ℕ, IsCongruentInUnitBall (∏ i, ((x i, x' i) : Ω × Ω) ^ d i) := fun d =>
    Finset.prod_induction _ IsCongruentInUnitBall (fun _ _ => IsCongruentInUnitBall.mul) ⟨by simp, by simp, by simp⟩
      fun i _ => IsCongruentInUnitBall.pow ⟨hx i, hx' i, hxx i⟩ _
  have hsum : IsCongruentInUnitBall (∑ d ∈ P.support,
      ((algebraMap k Ω (P.coeff d), algebraMap k Ω (P.coeff d)) : Ω × Ω) *
      ∏ i, ((x i, x' i) : Ω × Ω) ^ d i) :=
    Finset.sum_induction _ IsCongruentInUnitBall (fun _ _ => IsCongruentInUnitBall.add) ⟨by simp, by simp, by simp⟩
      fun d _ => IsCongruentInUnitBall.mul ⟨hP d, hP d, by simp⟩ (hmon d)
  simp only [IsCongruentInUnitBall, Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul, Prod.fst_prod,
    Prod.snd_prod, Prod.pow_fst, Prod.pow_snd] at hsum
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq']
  exact hsum

theorem aeval_cons_eq_eval₂_finSuccEquiv {s : ℕ} (z : Ω) (W : Fin s → Ω) (P : MvPolynomial (Fin (s + 1)) k) :
    aeval (Fin.cons z W : Fin (s + 1) → Ω) P =
      Polynomial.eval₂ ((aeval W : MvPolynomial (Fin s) k →ₐ[k] Ω) : MvPolynomial (Fin s) k →+* Ω) z
        (finSuccEquiv k s P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, ← algebraMap_eq, AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  | add P Q hP hQ =>
    rw [map_add, map_add, Polynomial.eval₂_add, hP, hQ]
  | mul_X P i hP =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hP, aeval_X]
    congr 1
    induction i using Fin.cases with
    | zero => simp [finSuccEquiv_X_zero]
    | succ j => simp [finSuccEquiv_X_succ]

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
