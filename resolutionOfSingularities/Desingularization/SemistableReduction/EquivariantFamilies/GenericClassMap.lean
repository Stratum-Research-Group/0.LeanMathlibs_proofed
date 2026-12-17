import Desingularization.SemistableReduction.EquivariantFamilies.WordSpecialization
open Set MvPolynomial

namespace Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure

open Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  (R : S.AdditiveFamily i₀ j₀) {M : ℕ}

theorem smul_evalShape (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool))
    (α : Fin M → Fin N → κ) (s : κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v), S.IsLegalShape R l α s y →
    g • S.evalShape R l α s y = S.evalShape R l (fun i j => S.res g (α i j)) (S.res g s) (g • y)
  | [], _, _, _, _ => rfl
  | x :: l, α, s, y, h => by
    rw [evalShape_cons, evalShape_cons, smul_evalShape g l α s _ (isLegalShape_of_cons R h)]
    congr 1
    rcases x with ⟨l', j⟩ | b
    · rw [applyShapeLetter_inl, applyShapeLetter_inl]
      exact S.mv_smul g l' (α j) y (h [] l l' j rfl)
    · rw [applyShapeLetter_inr, applyShapeLetter_inr, R.rho_smul]
      cases b <;> simp [map_neg]

theorem evalShape_inj_of_isLegalShape : ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (α : Fin M → Fin N → κ) (s : κ)
    (y y' : Desingularization.AbsorbingWords.PointClassOver k κ v), S.IsLegalShape R l α s y → S.IsLegalShape R l α s y' →
    S.evalShape R l α s y = S.evalShape R l α s y' → y = y'
  | [], _, _, _, _, _, _, e => e
  | x :: l, α, s, y, y', h, h', e => by
    rw [evalShape_cons, evalShape_cons] at e
    have e' := evalShape_inj_of_isLegalShape l α s _ _ (isLegalShape_of_cons R h) (isLegalShape_of_cons R h') e
    rcases x with ⟨l', j⟩ | b
    · rw [applyShapeLetter_inl, applyShapeLetter_inl] at e'
      exact S.move_injective l' (h [] l l' j rfl) (h' [] l l' j rfl) e'
    · rw [applyShapeLetter_inr, applyShapeLetter_inr] at e'
      have := congrArg (R.rho (-(if b then s else -s))) e'
      rwa [← R.rho_add, ← R.rho_add, neg_add_cancel, R.rho_zero, R.rho_zero] at this

end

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

namespace WordBaseData

theorem aeval_reducedDenominator_basePoint_ne_zero : aeval St.α₀ (St.reducedDenominator hc (Desingularization.AbsorbingWords.mkPointClassOver St.B.P₀ St.hP₀)) ≠ 0 := by
  rw [St.aeval_reducedDenominator_eq_coeff_zero hc _ St.hP₀ rfl St.α₀ St.t₀, ← St.hc₀]
  intro h0
  have := (Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_zero_iff_norm_lt_one (le_of_eq St.B.adm.norm_U)).1 h0
  rw [St.B.adm.norm_U] at this
  exact lt_irrefl _ this

theorem classMap_basePoint_eq_evalShape : St.classMap hc St.α₀ St.t₀ (Desingularization.AbsorbingWords.mkPointClassOver St.B.P₀ St.hP₀) =
    S.evalShape R sh (fun i j => St.α₀ (finProdFinEquiv (i, j))) St.t₀ (Desingularization.AbsorbingWords.mkPointClassOver St.B.P₀ St.hP₀) := by
  have ha : IsAdmissible v St.liftedDenominator St.B.P₀ (constantParameters St.α₀ St.t₀) := St.hc₀ ▸ St.B.adm
  rw [St.classMap_eq_mkPointClassOver_transportedPoint hc (St.aeval_reducedDenominator_basePoint_ne_zero hc) St.hP₀ rfl ha le_rfl zero_lt_one (fun i => by simp), ← St.hev]
  refine mkPointClassOver_congr ?_ _ _
  rw [St.B.transportedPoint_congr rfl St.hc₀.symm ha St.B.adm, St.B.transportedPoint_self]

include hsh in
theorem classMap_eq_evalShape_of_isGenericOver [IsAlgClosed κ] (z : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ) (s : κ)
    (hg : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) α s)) :
    St.classMap hc α s z = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s z := by
  set y₀ := Desingularization.AbsorbingWords.mkPointClassOver St.B.P₀ St.hP₀
  have hL₀ : (S.L (S.xi y₀) : Set κ) = Desingularization.AbsorbingWords.residueFieldImage St.B.P₀ := hc.2.1 _ _
  have hB₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (S.L (S.xi y₀)) := S.L_fin _
  have hBz : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (S.L (S.xi z)) := S.L_fin _
  obtain ⟨g₁, hg₁⟩ := S.trans y₀ z
  have h1 : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) fun j => S.res g₁ (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ j) := by
    have := (hL₀ ▸ St.gen).image hB₀ (S.res g₁)
    rwa [← S.defField_index_smul, hg₁] at this
  obtain ⟨τ, hτfix, hτ⟩ := Desingularization.AbsorbingWords.IsGenericOver.exists_algEquiv_eq_on_closure_apply_eq hBz h1 hg
  obtain ⟨g₂, hg₂z, hg₂⟩ := S.lift z τ fun c hc' => hτfix c
    (Matroid.subset_closure (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ) _ (by rw [Desingularization.AbsorbingWords.algebraicMatroid_ground_eq_univ]; exact subset_univ _) hc')
  set g := g₂ * g₁
  have hgz : g • y₀ = z := by rw [mul_smul, hg₁, hg₂z]
  have hgx : ∀ j, S.res g (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ j) =
      Fin.snoc (α := fun _ => κ) α s j := fun j => by
    rw [map_mul, AlgEquiv.mul_apply, hg₂, hτ j]
  have hα : (fun i => S.res g (St.α₀ i)) = α := funext fun i => by
    have := hgx (Fin.castSucc i); simpa using this
  have hs : S.res g St.t₀ = s := by
    have := hgx (Fin.last _); simpa using this
  have hgen0 : Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y₀)) fun i j => St.α₀ (finProdFinEquiv (i, j)) := by
    have := (hL₀ ▸ St.gen).comp (fun x : Fin M × Fin N => Fin.castSucc (finProdFinEquiv (x.1, x.2)))
      (fun a b e => by simpa using e)
    have e : (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ ∘ fun x : Fin M × Fin N =>
        Fin.castSucc (finProdFinEquiv (x.1, x.2))) = fun x => St.α₀ (finProdFinEquiv (x.1, x.2)) := by
      funext x; simp
    rw [e] at this
    exact this
  obtain ⟨hall, -⟩ := hsh y₀ _ hgen0
  rw [← hgz, ← hα, ← hs, St.classMap_smul hc g y₀ St.α₀ St.t₀ (St.aeval_reducedDenominator_basePoint_ne_zero hc), St.classMap_basePoint_eq_evalShape hc,
    smul_evalShape R g sh _ _ _ (hall St.t₀).1]

end WordBaseData

end

end Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure
