import Desingularization.SemistableReduction.EquivariantFamilies.FiberGroupPowers
open Set MvPolynomial

namespace Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure

open Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}

theorem WordBaseData.exists_extendsEquivariantly_classMap [IsAlgClosed κ] [Algebra.EssFiniteType k K]
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ) (hc : IsAttachedSystem T S)
    (hsh : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α →
      (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
      ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
    (St : WordBaseData S R sh) :
    ∃ h, ExtendsEquivariantly S R sh (St.reducedDenominator hc) h ∧ ∀ y α s, aeval α (St.reducedDenominator hc y) ≠ 0 →
      ((h y α s).1 ⟨y, rfl⟩).1 = St.classMap hc α s y := by
  obtain ⟨n0, hn⟩ := exists_nat_trdeg_le k K
  refine ⟨St.fiberGroupElement hc hsh hinf hn, ⟨St.reducedDenominator_ne_zero hc, fun g y₀ α hα => ?_, fun y₀ y₁ α hxi hα => ?_,
    fun y₀ α s y hα => ?_, fun g y₀ α s y y' hα hy' => ?_,
    fun y₀ m ε α α' s s' hu hu' hsp hw => ?_⟩, fun y α s hα => St.fiberGroupElement_apply hc hsh hinf hn hα s _⟩
  · rw [St.aeval_reducedDenominator_smul hc]
    exact (map_ne_zero _).2 hα
  · rw [St.aeval_reducedDenominator_eq_of_index_eq hc hxi.symm]
    exact hα
  · have hu : aeval α (St.reducedDenominator hc y₀) ≠ 0 :=
      aeval_ne_zero_of_isGenericOver ((Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).2 hα) (St.reducedDenominator_ne_zero hc y₀)
    rw [St.fiberGroupElement_apply hc hsh hinf hn hu]
    exact St.classMap_eq_evalShape_of_algebraicIndependent hc hsh hinf hn y.1 α (by rw [y.2]; exact hα) s
  · have hu' : aeval (fun i => S.res g (α i)) (St.reducedDenominator hc (g • y₀)) ≠ 0 := by
      rw [St.aeval_reducedDenominator_smul hc]
      exact (map_ne_zero _).2 hα
    have hu : aeval α (St.reducedDenominator hc y.1) ≠ 0 := by
      rw [St.aeval_reducedDenominator_eq_of_index_eq hc y.2]
      exact hα
    rw [St.fiberGroupElement_apply hc hsh hinf hn hu', hy', St.fiberGroupElement_apply hc hsh hinf hn hα]
    exact St.classMap_smul hc g y.1 α s hu
  · have key : ∀ (α : Fin m → Fin (M * N) → κ) (s : Fin m → κ),
        (∀ j, aeval (α j) (St.reducedDenominator hc y₀) ≠ 0) → ∀ y : S.Fiber y₀,
        (((Desingularization.AbsorbingWords.valueWord (St.fiberGroupElement hc hsh hinf hn y₀) ε α s).1 y).1 =
          St.wordOnClasses hc (WordBaseData.wordLetters ε (List.finRange m)) (Desingularization.AbsorbingWords.affinePoint α s) y.1) := fun α s hu y => by
      rw [Desingularization.AbsorbingWords.valueWord, List.ofFn_eq_map]
      exact St.list_prod_fiberGroupElement_apply hc hsh hinf hn ε α s hu _ y
    refine Subtype.ext (Equiv.ext fun y => Subtype.ext ?_)
    rw [key α' s' hu' y]
    have h1 : St.wordOnClasses hc (WordBaseData.wordLetters ε (List.finRange m)) (Desingularization.AbsorbingWords.affinePoint α s) y.1 =
        St.wordOnClasses hc [] (Desingularization.AbsorbingWords.affinePoint α s) y.1 := by
      rw [← key α s hu y, hw]
      rfl
    have hsp' : ∀ f : MvPolynomial ((Fin m × Fin (M * N)) ⊕ Fin m) (S.L (S.xi y.1)),
        aeval (Desingularization.AbsorbingWords.affinePoint α s) f = 0 → aeval (Desingularization.AbsorbingWords.affinePoint α' s') f = 0 := by
      rw [y.2]
      exact hsp
    have hul : ∀ (α : Fin m → Fin (M * N) → κ) (s : Fin m → κ),
        (∀ j, aeval (α j) (St.reducedDenominator hc y₀) ≠ 0) →
        ∀ l ∈ WordBaseData.wordLetters ε (List.finRange m) ++ [], aeval (Desingularization.AbsorbingWords.affinePoint α s ∘ l.1) (St.reducedDenominator hc y.1) ≠ 0 :=
      fun α s hu l hl => by
        rw [List.append_nil] at hl
        obtain ⟨j, rfl⟩ := WordBaseData.exists_eq_factorLetter_of_mem_wordLetters ε hl
        rw [St.aeval_reducedDenominator_eq_of_index_eq hc y.2]
        exact hu j
    exact St.wordOnClasses_eq_of_specialization hc hinf hn y.1 _ [] (Desingularization.AbsorbingWords.affinePoint α s) (Desingularization.AbsorbingWords.affinePoint α' s') hsp' (hul α s hu) (hul α' s' hu') h1

end

end Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure
