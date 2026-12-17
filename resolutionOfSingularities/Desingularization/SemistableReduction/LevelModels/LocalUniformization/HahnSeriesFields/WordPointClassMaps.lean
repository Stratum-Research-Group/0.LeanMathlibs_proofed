import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ClassMap
open Set MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

abbrev LetterParams (ι : Type) (n : ℕ) := (Fin n → ι) × MvPolynomial ι ℤ

section
variable {k₀ : Type*} [Field k₀] {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)] [hT : CoeffsInBaseField k₀ k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) v N}
  {S : MoveSystem k₀ κ (isometries k (RealHahnSeriesField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordBaseData S R sh) {ι : Type}

namespace WordBaseData

noncomputable def composeClassMaps (Λ : List (LetterParams ι (M * N))) (x : ι → κ) (y : PointClass k κ v) : PointClass k κ v :=
  Λ.foldr (fun l z => St.classMap hc (x ∘ l.1) (aeval x l.2) z) y

theorem composeClassMaps_nil (x : ι → κ) (y : PointClass k κ v) : St.composeClassMaps hc [] x y = y := rfl

theorem composeClassMaps_cons (l : LetterParams ι (M * N)) (Λ : List (LetterParams ι (M * N))) (x : ι → κ)
    (y : PointClass k κ v) : St.composeClassMaps hc (l :: Λ) x y = St.classMap hc (x ∘ l.1) (aeval x l.2) (St.composeClassMaps hc Λ x y) :=
  rfl

theorem aeval_reducedDenominator_of_grade_eq {y z : PointClass k κ v} (h : S.xi z = S.xi y) (α : Fin (M * N) → κ) :
    aeval α (St.reducedDenominator hc z) = aeval α (St.reducedDenominator hc y) := by
  rw [St.aeval_reducedDenominator_eq_coeff_zero_evalAt hc z (representative_mem z) (by rw [pointClass_representative]) α 0,
    St.aeval_reducedDenominator_eq_coeff_zero_evalAt hc y (representative_mem z) (by rw [pointClass_representative, h]) α 0]

include hc in
theorem grade_pointClass_eq_of_hasSameLeadingTerms {P Q : K →ₐ[k] RealHahnSeriesField κ} (hP : P ∈ pointsOverValuation k κ v) (hQ : Q ∈ pointsOverValuation k κ v) (h : HasSameLeadingTerms P Q) :
    S.xi (pointClass Q hQ) = S.xi (pointClass P hP) := by
  rw [hc.1, hc.1]; exact Quotient.sound h.symm

theorem grade_classMap (α : Fin (M * N) → κ) (s : κ) (z : PointClass k κ v) : S.xi (St.classMap hc α s z) = S.xi z := by
  by_cases h : aeval α (St.reducedDenominator hc z) = 0
  · rw [St.classMap_of_aeval_eq_zero hc h]
  · rw [St.classMap_eq_transformedPoint_representative hc h]
    refine (grade_pointClass_eq_of_hasSameLeadingTerms hc (representative_mem z) _ (St.B.hasSameLeadingTerms_transformedPoint _)).trans ?_
    rw [pointClass_representative]

theorem grade_composeClassMaps (Λ : List (LetterParams ι (M * N))) (x : ι → κ) (y : PointClass k κ v) :
    S.xi (St.composeClassMaps hc Λ x y) = S.xi y := by
  induction Λ with
  | nil => rfl
  | cons l Λ ih => rw [composeClassMaps_cons, grade_classMap, ih]

theorem aeval_residueAction (g : isometries k (RealHahnSeriesField κ)) (x : ι → κ) (q : MvPolynomial ι ℤ) :
    aeval (fun i => S.res g (x i)) q = S.res g (aeval x q) :=
  (MvPolynomial.comp_aeval_apply (f := x) ((S.res g : κ →+* κ).toIntAlgHom) q).symm

theorem composeClassMaps_smul (Λ : List (LetterParams ι (M * N))) (x : ι → κ) (y : PointClass k κ v)
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) (g : isometries k (RealHahnSeriesField κ)) :
    St.composeClassMaps hc Λ (fun i => S.res g (x i)) (g • y) = g • St.composeClassMaps hc Λ x y := by
  induction Λ with
  | nil => rfl
  | cons l Λ ih =>
    rw [composeClassMaps_cons, composeClassMaps_cons, ih fun l' hl' => hu l' (List.mem_cons_of_mem _ hl'), aeval_residueAction]
    have hu' : aeval (x ∘ l.1) (St.reducedDenominator hc (St.composeClassMaps hc Λ x y)) ≠ 0 := by
      rw [St.aeval_reducedDenominator_of_grade_eq hc (St.grade_composeClassMaps hc Λ x y)]; exact hu l List.mem_cons_self
    exact St.classMap_smul hc g _ (x ∘ l.1) _ hu'

open Classical in
noncomputable def stepPoint (Q : K →ₐ[k] RealHahnSeriesField κ) (c : Fin (M * N + 1) → RealHahnSeriesField κ) : K →ₐ[k] RealHahnSeriesField κ :=
  if h : IsAdmissible v St.denominator Q c then St.B.transformedPoint h else Q

theorem stepPoint_eq_transformedPoint {Q : K →ₐ[k] RealHahnSeriesField κ} {c : Fin (M * N + 1) → RealHahnSeriesField κ} (h : IsAdmissible v St.denominator Q c) :
    St.stepPoint Q c = St.B.transformedPoint h := dif_pos h

theorem hasSameLeadingTerms_stepPoint (Q : K →ₐ[k] RealHahnSeriesField κ) (c : Fin (M * N + 1) → RealHahnSeriesField κ) : HasSameLeadingTerms Q (St.stepPoint Q c) := by
  by_cases h : IsAdmissible v St.denominator Q c
  · rw [St.stepPoint_eq_transformedPoint h]; exact St.B.hasSameLeadingTerms_transformedPoint h
  · rw [stepPoint, dif_neg h]; exact HasSameLeadingTerms.refl Q

noncomputable def wordPoint (Λ : List (LetterParams ι (M * N))) (x : ι → κ) (Q : K →ₐ[k] RealHahnSeriesField κ) :
    K →ₐ[k] RealHahnSeriesField κ :=
  Λ.foldr (fun l Q' => St.stepPoint Q' (paramsOfConst (x ∘ l.1) (aeval x l.2))) Q

theorem wordPoint_cons (l : LetterParams ι (M * N)) (Λ : List (LetterParams ι (M * N))) (x : ι → κ)
    (Q : K →ₐ[k] RealHahnSeriesField κ) :
    St.wordPoint (l :: Λ) x Q = St.stepPoint (St.wordPoint Λ x Q) (paramsOfConst (x ∘ l.1) (aeval x l.2)) := rfl

theorem hasSameLeadingTerms_wordPoint (Λ : List (LetterParams ι (M * N))) (x : ι → κ) (Q : K →ₐ[k] RealHahnSeriesField κ) :
    HasSameLeadingTerms Q (St.wordPoint Λ x Q) := by
  induction Λ with
  | nil => exact HasSameLeadingTerms.refl Q
  | cons l Λ ih => exact ih.trans (St.hasSameLeadingTerms_stepPoint _ _)

theorem wordPoint_mem (Λ : List (LetterParams ι (M * N))) (x : ι → κ) {Q : K →ₐ[k] RealHahnSeriesField κ}
    (hQ : Q ∈ pointsOverValuation k κ v) : St.wordPoint Λ x Q ∈ pointsOverValuation k κ v := fun f =>
  ((St.hasSameLeadingTerms_wordPoint Λ x Q).norm_eq f).trans (hQ f)

include hc in
theorem grade_pointClass_wordPoint (Λ : List (LetterParams ι (M * N))) (x : ι → κ) {Q : K →ₐ[k] RealHahnSeriesField κ}
    (hQ : Q ∈ pointsOverValuation k κ v) : S.xi (pointClass _ (St.wordPoint_mem Λ x hQ)) = S.xi (pointClass Q hQ) := by
  rw [hc.1, hc.1]
  exact Quotient.sound (St.hasSameLeadingTerms_wordPoint Λ x Q).symm

theorem composeClassMaps_eq_pointClass_wordPoint (Λ : List (LetterParams ι (M * N))) (x : ι → κ) {y : PointClass k κ v}
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) {Q : K →ₐ[k] RealHahnSeriesField κ} (hQ : Q ∈ pointsOverValuation k κ v)
    (hy : pointClass Q hQ = y) : St.composeClassMaps hc Λ x y = pointClass _ (St.wordPoint_mem Λ x hQ) := by
  induction Λ with
  | nil => exact hy.symm
  | cons l Λ ih =>
    rw [composeClassMaps_cons, ih fun l' hl' => hu l' (List.mem_cons_of_mem _ hl')]
    have hxi : S.xi (pointClass _ (St.wordPoint_mem Λ x hQ)) = S.xi y := by rw [St.grade_pointClass_wordPoint hc Λ x hQ, hy]
    have hu' : aeval (x ∘ l.1) (St.reducedDenominator hc (pointClass _ (St.wordPoint_mem Λ x hQ))) ≠ 0 := by
      rw [St.aeval_reducedDenominator_of_grade_eq hc hxi]; exact hu l List.mem_cons_self
    have ha := St.isAdmissible_paramsOfConst hc (St.wordPoint_mem Λ x hQ) (rfl : S.xi (pointClass _ _) = _) (aeval x l.2) hu'
    rw [St.classMap_eq_of_norm_sub_paramsOfConst_le hc hu' (St.wordPoint_mem Λ x hQ) rfl ha le_rfl zero_lt_one (fun i => by simp)]
    exact pointClass_congr (St.stepPoint_eq_transformedPoint ha).symm _ _

end WordBaseData

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
