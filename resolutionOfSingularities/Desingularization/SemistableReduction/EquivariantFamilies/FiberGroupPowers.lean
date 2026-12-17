import Desingularization.SemistableReduction.EquivariantFamilies.FiberPermutation
open Set MvPolynomial

namespace Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure

open Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordBaseData S R sh)
  (hsh : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α →
    (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
    ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
  [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) {n0 : ℕ} (hn : Algebra.trdeg k K ≤ n0)

namespace WordBaseData

theorem wordOnClasses_append {ι : Type} (A B : List (ParameterLetter ι (M * N))) (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) :
    St.wordOnClasses hc (A ++ B) x y = St.wordOnClasses hc A x (St.wordOnClasses hc B x y) := List.foldr_append ..

theorem wordOnClasses_replicate {ι : Type} (k' : ℕ) (l : ParameterLetter ι (M * N)) (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) :
    St.wordOnClasses hc (List.replicate k' l) x y = (St.classMap hc (x ∘ l.1) (aeval x l.2))^[k'] y := by
  induction k' with
  | zero => rfl
  | succ k' ih => rw [List.replicate_succ, wordOnClasses_cons, ih, Function.iterate_succ_apply']

theorem fiberGroupElement_pow_apply {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (k' : ℕ) (y : S.Fiber y₀) :
    (((St.fiberGroupElement hc hsh hinf hn y₀ α s) ^ k').1 y).1 = (St.classMap hc α s)^[k'] y.1 := by
  induction k' generalizing y with
  | zero => rfl
  | succ k' ih =>
    rw [pow_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih, St.fiberGroupElement_apply hc hsh hinf hn hα,
      Function.iterate_succ_apply]

theorem fiberGroupElement_inv_pow_apply {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (k' : ℕ) (y : S.Fiber y₀) :
    ((((St.fiberGroupElement hc hsh hinf hn y₀ α s)⁻¹) ^ k').1 y).1 = (St.classMap hc α (-s))^[k'] y.1 := by
  induction k' generalizing y with
  | zero => rfl
  | succ k' ih =>
    rw [pow_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih, St.fiberGroupElement_inv_apply hc hsh hinf hn hα,
      Function.iterate_succ_apply]

theorem fiberGroupElement_zpow_apply {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (n : ℤ) (y : S.Fiber y₀) :
    (((St.fiberGroupElement hc hsh hinf hn y₀ α s) ^ n).1 y).1 =
      (St.classMap hc α (if n < 0 then -s else s))^[n.natAbs] y.1 := by
  rcases n with k' | k'
  · rw [Int.ofNat_eq_natCast, zpow_natCast, St.fiberGroupElement_pow_apply hc hsh hinf hn hα, if_neg (by omega)]
    rfl
  · rw [zpow_negSucc, ← inv_pow, St.fiberGroupElement_inv_pow_apply hc hsh hinf hn hα,
      if_pos (Int.negSucc_lt_zero k')]
    rfl

variable {m : ℕ} (ε : Fin m → ℤ)

noncomputable def factorLetter (j : Fin m) : ParameterLetter ((Fin m × Fin (M * N)) ⊕ Fin m) (M * N) :=
  ((fun i => Sum.inl (j, i)), if ε j < 0 then -X (Sum.inr j) else X (Sum.inr j))

noncomputable def wordLetters (js : List (Fin m)) : List (ParameterLetter ((Fin m × Fin (M * N)) ⊕ Fin m) (M * N)) :=
  js.flatMap fun j => List.replicate (ε j).natAbs (factorLetter ε j)

theorem exists_eq_factorLetter_of_mem_wordLetters {js : List (Fin m)} {l : ParameterLetter ((Fin m × Fin (M * N)) ⊕ Fin m) (M * N)}
    (h : l ∈ wordLetters ε js) : ∃ j, l = factorLetter ε j := by
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
  exact ⟨j, List.eq_of_mem_replicate hj⟩

theorem list_prod_fiberGroupElement_apply {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v} (α : Fin m → Fin (M * N) → κ) (s : Fin m → κ)
    (hu : ∀ j, aeval (α j) (St.reducedDenominator hc y₀) ≠ 0) (js : List (Fin m)) (y : S.Fiber y₀) :
    (((js.map fun j => St.fiberGroupElement hc hsh hinf hn y₀ (α j) (s j) ^ ε j).prod).1 y).1 =
      St.wordOnClasses hc (wordLetters ε js) (Desingularization.AbsorbingWords.affinePoint α s) y.1 := by
  induction js generalizing y with
  | nil => rfl
  | cons j js ih =>
    have e : wordLetters (M := M) (N := N) ε (j :: js) =
        List.replicate (ε j).natAbs (factorLetter ε j) ++ wordLetters ε js := List.flatMap_cons ..
    rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, Equiv.Perm.mul_apply,
      St.fiberGroupElement_zpow_apply hc hsh hinf hn (hu j), ih, e, wordOnClasses_append, wordOnClasses_replicate]
    congr 2
    simp only [factorLetter]
    split_ifs <;> simp [Desingularization.AbsorbingWords.affinePoint]

end WordBaseData

end

end Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure
