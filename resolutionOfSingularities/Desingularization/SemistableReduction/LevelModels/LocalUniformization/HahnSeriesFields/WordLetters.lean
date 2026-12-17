import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FiberPermutation
open Set MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
universe uk

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

section
variable {k₀ k : Type uk} [Field k₀] {K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)] [hT : CoeffsInBaseField k₀ k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) v N}
  {S : MoveSystem k₀ κ (isometries k (RealHahnSeriesField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordBaseData S R sh)
  (hsh : ∀ y α, IsGenericBlock k₀ (S.L (S.xi y)) α →
    (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
    ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
  [IsAlgClosed κ] (hinf : ¬ (algebraicMatroid k₀ κ).IsRkFinite univ) {n0 : ℕ} (hn : Algebra.trdeg k K ≤ n0)

namespace WordBaseData

theorem composeClassMaps_append {ι : Type} (A B : List (LetterParams ι (M * N))) (x : ι → κ) (y : PointClass k κ v) :
    St.composeClassMaps hc (A ++ B) x y = St.composeClassMaps hc A x (St.composeClassMaps hc B x y) := List.foldr_append ..

theorem composeClassMaps_replicate {ι : Type} (k' : ℕ) (l : LetterParams ι (M * N)) (x : ι → κ) (y : PointClass k κ v) :
    St.composeClassMaps hc (List.replicate k' l) x y = (St.classMap hc (x ∘ l.1) (aeval x l.2))^[k'] y := by
  induction k' with
  | zero => rfl
  | succ k' ih => rw [List.replicate_succ, composeClassMaps_cons, ih, Function.iterate_succ_apply']

theorem groupElement_pow_apply {y₀ : PointClass k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (k' : ℕ) (y : S.Fiber y₀) :
    (((St.groupElement hc hsh hinf hn y₀ α s) ^ k').1 y).1 = (St.classMap hc α s)^[k'] y.1 := by
  induction k' generalizing y with
  | zero => rfl
  | succ k' ih =>
    rw [pow_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih, St.groupElement_apply hc hsh hinf hn hα,
      Function.iterate_succ_apply]

theorem groupElement_inv_pow_apply {y₀ : PointClass k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (k' : ℕ) (y : S.Fiber y₀) :
    ((((St.groupElement hc hsh hinf hn y₀ α s)⁻¹) ^ k').1 y).1 = (St.classMap hc α (-s))^[k'] y.1 := by
  induction k' generalizing y with
  | zero => rfl
  | succ k' ih =>
    rw [pow_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih, St.groupElement_inv_apply hc hsh hinf hn hα,
      Function.iterate_succ_apply]

theorem groupElement_zpow_apply {y₀ : PointClass k κ v} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (n : ℤ) (y : S.Fiber y₀) :
    (((St.groupElement hc hsh hinf hn y₀ α s) ^ n).1 y).1 =
      (St.classMap hc α (if n < 0 then -s else s))^[n.natAbs] y.1 := by
  rcases n with k' | k'
  · rw [Int.ofNat_eq_natCast, zpow_natCast, St.groupElement_pow_apply hc hsh hinf hn hα, if_neg (by omega)]
    rfl
  · rw [zpow_negSucc, ← inv_pow, St.groupElement_inv_pow_apply hc hsh hinf hn hα,
      if_pos (Int.negSucc_lt_zero k')]
    rfl

variable {m : ℕ} (ε : Fin m → ℤ)

noncomputable def factorLetter (j : Fin m) : LetterParams ((Fin m × Fin (M * N)) ⊕ Fin m) (M * N) :=
  ((fun i => Sum.inl (j, i)), if ε j < 0 then -X (Sum.inr j) else X (Sum.inr j))

noncomputable def wordLetters (js : List (Fin m)) : List (LetterParams ((Fin m × Fin (M * N)) ⊕ Fin m) (M * N)) :=
  js.flatMap fun j => List.replicate (ε j).natAbs (factorLetter ε j)

theorem mem_wordLetters {js : List (Fin m)} {l : LetterParams ((Fin m × Fin (M * N)) ⊕ Fin m) (M * N)}
    (h : l ∈ wordLetters ε js) : ∃ j, l = factorLetter ε j := by
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
  exact ⟨j, List.eq_of_mem_replicate hj⟩

theorem list_prod_map_groupElement_zpow_apply {y₀ : PointClass k κ v} (α : Fin m → Fin (M * N) → κ) (s : Fin m → κ)
    (hu : ∀ j, aeval (α j) (St.reducedDenominator hc y₀) ≠ 0) (js : List (Fin m)) (y : S.Fiber y₀) :
    (((js.map fun j => St.groupElement hc hsh hinf hn y₀ (α j) (s j) ^ ε j).prod).1 y).1 =
      St.composeClassMaps hc (wordLetters ε js) (affinePoint α s) y.1 := by
  induction js generalizing y with
  | nil => rfl
  | cons j js ih =>
    have e : wordLetters (M := M) (N := N) ε (j :: js) =
        List.replicate (ε j).natAbs (factorLetter ε j) ++ wordLetters ε js := List.flatMap_cons ..
    rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, Equiv.Perm.mul_apply,
      St.groupElement_zpow_apply hc hsh hinf hn (hu j), ih, e, composeClassMaps_append, composeClassMaps_replicate]
    congr 2
    simp only [factorLetter]
    split_ifs <;> simp [affinePoint]

end WordBaseData

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
