import Desingularization.SemistableReduction.EquivariantFamilies.ClassMap
open Set MvPolynomial

namespace Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure

open Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

abbrev ParameterLetter (ι : Type) (n : ℕ) := (Fin n → ι) × MvPolynomial ι ℤ

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordBaseData S R sh) {ι : Type}

namespace WordBaseData

noncomputable def wordOnClasses (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : Desingularization.AbsorbingWords.PointClassOver k κ v :=
  Λ.foldr (fun l z => St.classMap hc (x ∘ l.1) (aeval x l.2) z) y

theorem wordOnClasses_nil (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : St.wordOnClasses hc [] x y = y := rfl

theorem wordOnClasses_cons (l : ParameterLetter ι (M * N)) (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ)
    (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : St.wordOnClasses hc (l :: Λ) x y = St.classMap hc (x ∘ l.1) (aeval x l.2) (St.wordOnClasses hc Λ x y) :=
  rfl

theorem aeval_reducedDenominator_eq_of_index_eq {y z : Desingularization.AbsorbingWords.PointClassOver k κ v} (h : S.xi z = S.xi y) (α : Fin (M * N) → κ) :
    aeval α (St.reducedDenominator hc z) = aeval α (St.reducedDenominator hc y) := by
  rw [St.aeval_reducedDenominator_eq_coeff_zero hc z (representative_mem_pointsOver z) (by rw [mkPointClassOver_representative]) α 0,
    St.aeval_reducedDenominator_eq_coeff_zero hc y (representative_mem_pointsOver z) (by rw [mkPointClassOver_representative, h]) α 0]

include hc in
theorem index_eq_of_sameGraded {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h : Desingularization.AbsorbingWords.SameGraded P Q) :
    S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = S.xi (Desingularization.AbsorbingWords.mkPointClassOver P hP) := by
  rw [hc.1, hc.1]; exact Quotient.sound h.symm

theorem index_classMap (α : Fin (M * N) → κ) (s : κ) (z : Desingularization.AbsorbingWords.PointClassOver k κ v) : S.xi (St.classMap hc α s z) = S.xi z := by
  by_cases h : aeval α (St.reducedDenominator hc z) = 0
  · rw [St.classMap_of_aeval_eq_zero hc h]
  · rw [St.classMap_of_aeval_ne_zero hc h]
    refine (index_eq_of_sameGraded hc (representative_mem_pointsOver z) _ (St.B.sameGraded_transportedPoint _)).trans ?_
    rw [mkPointClassOver_representative]

theorem index_wordOnClasses (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) :
    S.xi (St.wordOnClasses hc Λ x y) = S.xi y := by
  induction Λ with
  | nil => rfl
  | cons l Λ ih => rw [wordOnClasses_cons, index_classMap, ih]

theorem aeval_toAut (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (x : ι → κ) (q : MvPolynomial ι ℤ) :
    aeval (fun i => S.res g (x i)) q = S.res g (aeval x q) :=
  (MvPolynomial.comp_aeval_apply (f := x) ((S.res g : κ →+* κ).toIntAlgHom) q).symm

theorem wordOnClasses_smul (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v)
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) :
    St.wordOnClasses hc Λ (fun i => S.res g (x i)) (g • y) = g • St.wordOnClasses hc Λ x y := by
  induction Λ with
  | nil => rfl
  | cons l Λ ih =>
    rw [wordOnClasses_cons, wordOnClasses_cons, ih fun l' hl' => hu l' (List.mem_cons_of_mem _ hl'), aeval_toAut]
    have hu' : aeval (x ∘ l.1) (St.reducedDenominator hc (St.wordOnClasses hc Λ x y)) ≠ 0 := by
      rw [St.aeval_reducedDenominator_eq_of_index_eq hc (St.index_wordOnClasses hc Λ x y)]; exact hu l List.mem_cons_self
    exact St.classMap_smul hc g _ (x ∘ l.1) _ hu'

open Classical in
noncomputable def applyAtPoint (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ) : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
  if h : IsAdmissible v St.liftedDenominator Q c then St.B.transportedPoint h else Q

theorem applyAtPoint_eq_transportedPoint {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : IsAdmissible v St.liftedDenominator Q c) :
    St.applyAtPoint Q c = St.B.transportedPoint h := dif_pos h

theorem sameGraded_applyAtPoint (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.SameGraded Q (St.applyAtPoint Q c) := by
  by_cases h : IsAdmissible v St.liftedDenominator Q c
  · rw [St.applyAtPoint_eq_transportedPoint h]; exact St.B.sameGraded_transportedPoint h
  · rw [applyAtPoint, dif_neg h]; exact Desingularization.AbsorbingWords.SameGraded.refl Q

noncomputable def wordAtPoint (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) :
    K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Λ.foldr (fun l Q' => St.applyAtPoint Q' (constantParameters (x ∘ l.1) (aeval x l.2))) Q

theorem wordAtPoint_cons (l : ParameterLetter ι (M * N)) (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ)
    (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) :
    St.wordAtPoint (l :: Λ) x Q = St.applyAtPoint (St.wordAtPoint Λ x Q) (constantParameters (x ∘ l.1) (aeval x l.2)) := rfl

theorem sameGraded_wordAtPoint (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) :
    Desingularization.AbsorbingWords.SameGraded Q (St.wordAtPoint Λ x Q) := by
  induction Λ with
  | nil => exact Desingularization.AbsorbingWords.SameGraded.refl Q
  | cons l Λ ih => exact ih.trans (St.sameGraded_applyAtPoint _ _)

theorem wordAtPoint_mem_pointsOver (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) : St.wordAtPoint Λ x Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v := fun f =>
  ((St.sameGraded_wordAtPoint Λ x Q).norm_eq f).trans (hQ f)

include hc in
theorem index_mkPointClassOver_wordAtPoint (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) : S.xi (Desingularization.AbsorbingWords.mkPointClassOver _ (St.wordAtPoint_mem_pointsOver Λ x hQ)) = S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) := by
  rw [hc.1, hc.1]
  exact Quotient.sound (St.sameGraded_wordAtPoint Λ x Q).symm

theorem wordOnClasses_eq_mkPointClassOver_wordAtPoint (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) {y : Desingularization.AbsorbingWords.PointClassOver k κ v}
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hy : Desingularization.AbsorbingWords.mkPointClassOver Q hQ = y) : St.wordOnClasses hc Λ x y = Desingularization.AbsorbingWords.mkPointClassOver _ (St.wordAtPoint_mem_pointsOver Λ x hQ) := by
  induction Λ with
  | nil => exact hy.symm
  | cons l Λ ih =>
    rw [wordOnClasses_cons, ih fun l' hl' => hu l' (List.mem_cons_of_mem _ hl')]
    have hxi : S.xi (Desingularization.AbsorbingWords.mkPointClassOver _ (St.wordAtPoint_mem_pointsOver Λ x hQ)) = S.xi y := by rw [St.index_mkPointClassOver_wordAtPoint hc Λ x hQ, hy]
    have hu' : aeval (x ∘ l.1) (St.reducedDenominator hc (Desingularization.AbsorbingWords.mkPointClassOver _ (St.wordAtPoint_mem_pointsOver Λ x hQ))) ≠ 0 := by
      rw [St.aeval_reducedDenominator_eq_of_index_eq hc hxi]; exact hu l List.mem_cons_self
    have ha := St.isAdmissible_constantParameters hc (St.wordAtPoint_mem_pointsOver Λ x hQ) (rfl : S.xi (Desingularization.AbsorbingWords.mkPointClassOver _ _) = _) (aeval x l.2) hu'
    rw [St.classMap_eq_mkPointClassOver_transportedPoint hc hu' (St.wordAtPoint_mem_pointsOver Λ x hQ) rfl ha le_rfl zero_lt_one (fun i => by simp)]
    exact mkPointClassOver_congr (St.applyAtPoint_eq_transportedPoint ha).symm _ _

end WordBaseData

end

end Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure
