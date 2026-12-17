import Desingularization.LogResolution.HahnFieldEmbeddings.ClassMap
open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

abbrev Letter (ι : Type) (n : ℕ) := (Fin n → ι) × MvPolynomial ι ℤ

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordSetup S R sh) {ι : Type}

namespace WordSetup

noncomputable def classComposite (Λ : List (Letter ι (M * N))) (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : Desingularization.AbsorbingWords.PointClassOver k κ v :=
  Λ.foldr (fun l z => St.classMap hc (x ∘ l.1) (aeval x l.2) z) y

theorem classComposite_nil (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : St.classComposite hc [] x y = y := rfl

theorem classComposite_cons (l : Letter ι (M * N)) (Λ : List (Letter ι (M * N))) (x : ι → κ)
    (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : St.classComposite hc (l :: Λ) x y = St.classMap hc (x ∘ l.1) (aeval x l.2) (St.classComposite hc Λ x y) :=
  rfl

theorem aeval_reducedDenominator_of_index_eq {y z : Desingularization.AbsorbingWords.PointClassOver k κ v} (h : S.xi z = S.xi y) (α : Fin (M * N) → κ) :
    aeval α (St.reducedDenominator hc z) = aeval α (St.reducedDenominator hc y) := by
  rw [St.aeval_reducedDenominator_eq_coeff_zero hc z (representative_mem_pointsOver z) (by rw [mkPointClassOver_representative]) α 0,
    St.aeval_reducedDenominator_eq_coeff_zero hc y (representative_mem_pointsOver z) (by rw [mkPointClassOver_representative, h]) α 0]

include hc in
theorem index_eq_of_sameGraded {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h : Desingularization.AbsorbingWords.SameGraded P Q) :
    S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = S.xi (Desingularization.AbsorbingWords.mkPointClassOver P hP) := by
  rw [hc.1, hc.1]; exact Quotient.sound h.symm

theorem index_classMap (α : Fin (M * N) → κ) (s : κ) (z : Desingularization.AbsorbingWords.PointClassOver k κ v) : S.xi (St.classMap hc α s z) = S.xi z := by
  by_cases h : aeval α (St.reducedDenominator hc z) = 0
  · rw [St.classMap_eq_self_of_aeval_eq_zero hc h]
  · rw [St.classMap_eq_representative_of_ne_zero hc h]
    refine (index_eq_of_sameGraded hc (representative_mem_pointsOver z) _ (St.B.sameGraded_pointOf _)).trans ?_
    rw [mkPointClassOver_representative]

theorem index_classComposite (Λ : List (Letter ι (M * N))) (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) :
    S.xi (St.classComposite hc Λ x y) = S.xi y := by
  induction Λ with
  | nil => rfl
  | cons l Λ ih => rw [classComposite_cons, index_classMap, ih]

theorem aeval_toAut (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (x : ι → κ) (q : MvPolynomial ι ℤ) :
    aeval (fun i => S.res g (x i)) q = S.res g (aeval x q) :=
  (MvPolynomial.comp_aeval_apply (f := x) ((S.res g : κ →+* κ).toIntAlgHom) q).symm

theorem classComposite_smul (Λ : List (Letter ι (M * N))) (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v)
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) :
    St.classComposite hc Λ (fun i => S.res g (x i)) (g • y) = g • St.classComposite hc Λ x y := by
  induction Λ with
  | nil => rfl
  | cons l Λ ih =>
    rw [classComposite_cons, classComposite_cons, ih fun l' hl' => hu l' (List.mem_cons_of_mem _ hl'), aeval_toAut]
    have hu' : aeval (x ∘ l.1) (St.reducedDenominator hc (St.classComposite hc Λ x y)) ≠ 0 := by
      rw [St.aeval_reducedDenominator_of_index_eq hc (St.index_classComposite hc Λ x y)]; exact hu l List.mem_cons_self
    exact St.classMap_smul hc g _ (x ∘ l.1) _ hu'

open Classical in
noncomputable def pointStep (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ) : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
  if h : IsAdmissible v St.denominator Q c then St.B.pointOf h else Q

theorem pointStep_eq_pointOf {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : IsAdmissible v St.denominator Q c) :
    St.pointStep Q c = St.B.pointOf h := dif_pos h

theorem sameGraded_pointStep (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.SameGraded Q (St.pointStep Q c) := by
  by_cases h : IsAdmissible v St.denominator Q c
  · rw [St.pointStep_eq_pointOf h]; exact St.B.sameGraded_pointOf h
  · rw [pointStep, dif_neg h]; exact Desingularization.AbsorbingWords.SameGraded.refl Q

noncomputable def pointComposite (Λ : List (Letter ι (M * N))) (x : ι → κ) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) :
    K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Λ.foldr (fun l Q' => St.pointStep Q' (constParams (x ∘ l.1) (aeval x l.2))) Q

theorem pointComposite_cons (l : Letter ι (M * N)) (Λ : List (Letter ι (M * N))) (x : ι → κ)
    (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) :
    St.pointComposite (l :: Λ) x Q = St.pointStep (St.pointComposite Λ x Q) (constParams (x ∘ l.1) (aeval x l.2)) := rfl

theorem sameGraded_pointComposite (Λ : List (Letter ι (M * N))) (x : ι → κ) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) :
    Desingularization.AbsorbingWords.SameGraded Q (St.pointComposite Λ x Q) := by
  induction Λ with
  | nil => exact Desingularization.AbsorbingWords.SameGraded.refl Q
  | cons l Λ ih => exact ih.trans (St.sameGraded_pointStep _ _)

theorem pointComposite_mem_pointsOver (Λ : List (Letter ι (M * N))) (x : ι → κ) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) : St.pointComposite Λ x Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v := fun f =>
  ((St.sameGraded_pointComposite Λ x Q).norm_eq f).trans (hQ f)

include hc in
theorem index_mkPointClassOver_pointComposite (Λ : List (Letter ι (M * N))) (x : ι → κ) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) : S.xi (Desingularization.AbsorbingWords.mkPointClassOver _ (St.pointComposite_mem_pointsOver Λ x hQ)) = S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) := by
  rw [hc.1, hc.1]
  exact Quotient.sound (St.sameGraded_pointComposite Λ x Q).symm

theorem classComposite_eq_mkPointClassOver_pointComposite (Λ : List (Letter ι (M * N))) (x : ι → κ) {y : Desingularization.AbsorbingWords.PointClassOver k κ v}
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hy : Desingularization.AbsorbingWords.mkPointClassOver Q hQ = y) : St.classComposite hc Λ x y = Desingularization.AbsorbingWords.mkPointClassOver _ (St.pointComposite_mem_pointsOver Λ x hQ) := by
  induction Λ with
  | nil => exact hy.symm
  | cons l Λ ih =>
    rw [classComposite_cons, ih fun l' hl' => hu l' (List.mem_cons_of_mem _ hl')]
    have hxi : S.xi (Desingularization.AbsorbingWords.mkPointClassOver _ (St.pointComposite_mem_pointsOver Λ x hQ)) = S.xi y := by rw [St.index_mkPointClassOver_pointComposite hc Λ x hQ, hy]
    have hu' : aeval (x ∘ l.1) (St.reducedDenominator hc (Desingularization.AbsorbingWords.mkPointClassOver _ (St.pointComposite_mem_pointsOver Λ x hQ))) ≠ 0 := by
      rw [St.aeval_reducedDenominator_of_index_eq hc hxi]; exact hu l List.mem_cons_self
    have ha := St.isAdmissible_constParams hc (St.pointComposite_mem_pointsOver Λ x hQ) (rfl : S.xi (Desingularization.AbsorbingWords.mkPointClassOver _ _) = _) (aeval x l.2) hu'
    rw [St.classMap_eq_of_norm_sub_lt hc hu' (St.pointComposite_mem_pointsOver Λ x hQ) rfl ha le_rfl zero_lt_one (fun i => by simp)]
    exact mkPointClassOver_congr (St.pointStep_eq_pointOf ha).symm _ _

end WordSetup

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup
