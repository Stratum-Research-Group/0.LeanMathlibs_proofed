import Desingularization.SemistableReduction.EquivariantFamilies.GenericClassMap
open Set MvPolynomial
attribute [local simp] MvPolynomial.bind₁_X_right

namespace Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure

open Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.AbsorbingWords.AlgebraicClosureMatroid

theorem isGenericOver_aeval_of_bind_eq_X {k κ : Type*} [Field k] [Field κ] [Algebra k κ] {B : Set κ} {ι ι' : Type*}
    {x : ι → κ} (hx : Desingularization.AbsorbingWords.IsGenericOver k B x) (p : ι' → MvPolynomial ι (IntermediateField.adjoin k B))
    (r : ι → MvPolynomial ι' (IntermediateField.adjoin k B)) (hr : ∀ j, bind₁ r (p j) = X j) :
    Desingularization.AbsorbingWords.IsGenericOver k B fun j => aeval x (p j) := by
  unfold Desingularization.AbsorbingWords.IsGenericOver at hx ⊢
  rw [algebraicIndependent_iff] at hx ⊢
  intro f hf
  rw [← aeval_bind₁] at hf
  have h0 := hx _ hf
  have e : bind₁ r (bind₁ p f) = f := by
    rw [bind₁_bind₁, show (fun j => bind₁ r (p j)) = X from funext hr, bind₁_X_left,
      AlgHom.id_apply]
  rw [← e, h0, map_zero]

theorem aeval_ne_zero_of_isGenericOver {k κ : Type*} [Field k] [Field κ] [Algebra k κ] {L : IntermediateField k κ}
    {n : ℕ} {α : Fin n → κ} (h : Desingularization.AbsorbingWords.IsGenericOver k (L : Set κ) α) {p : MvPolynomial (Fin n) L} (hp : p ≠ 0) :
    aeval α p ≠ 0 := fun e => hp (algebraicIndependent_iff.1 ((Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent L).1 h) p e)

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

theorem reducedDenominator_ne_zero (z : Desingularization.AbsorbingWords.PointClassOver k κ v) : St.reducedDenominator hc z ≠ 0 := by
  obtain ⟨g, hg⟩ := S.trans (Desingularization.AbsorbingWords.mkPointClassOver St.B.P₀ St.hP₀) z
  intro h0
  have := St.aeval_reducedDenominator_smul hc g (Desingularization.AbsorbingWords.mkPointClassOver St.B.P₀ St.hP₀) St.α₀
  rw [hg, h0, map_zero] at this
  exact St.aeval_reducedDenominator_basePoint_ne_zero hc ((map_eq_zero_iff _ (S.res g).injective).1 this.symm)

include hsh in
theorem evalShape_zero {z : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin M → Fin N → κ} (hα : Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi z)) α) :
    S.evalShape R sh α 0 z = z := by
  obtain ⟨hall, hadd⟩ := hsh z α hα
  have hα' : Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi (S.evalShape R sh α 0 z))) α := by rw [(hall 0).2]; exact hα
  refine evalShape_inj_of_isLegalShape R sh α 0 _ _ ((hsh _ α hα').1 0).1 (hall 0).1 ?_
  rw [← hadd, add_zero]

theorem isGenericFamilyOver_of_isGenericOver (z : Desingularization.AbsorbingWords.PointClassOver k κ v) {α : Fin (M * N) → κ} (h : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) α) :
    Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi z)) fun i j => α (finProdFinEquiv (i, j)) :=
  h.comp (fun x : Fin M × Fin N => finProdFinEquiv (x.1, x.2)) (fun a b e => by simpa using e)

theorem isGenericOver_snoc_aeval {z : Desingularization.AbsorbingWords.PointClassOver k κ v} {ι : Type} {x : ι → κ} (hx : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) x)
    (e : Fin (M * N) → ι) (q : MvPolynomial ι (IntermediateField.adjoin k (S.L (S.xi z) : Set κ)))
    (r : ι → MvPolynomial (Fin (M * N + 1)) (IntermediateField.adjoin k (S.L (S.xi z) : Set κ)))
    (hr1 : ∀ i, r (e i) = X (Fin.castSucc i)) (hr2 : bind₁ r q = X (Fin.last _)) :
    Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) (x ∘ e) (aeval x q)) := by
  have := isGenericOver_aeval_of_bind_eq_X hx (fun j => Fin.lastCases q (fun i => X (e i)) j) r (fun j => by
    induction j using Fin.lastCases with
    | last => simpa using hr2
    | cast i => simp [hr1])
  convert this using 1
  funext j
  induction j using Fin.lastCases with
  | last => simp
  | cast i => simp

include hsh in
theorem classMap_add [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) {n0 : ℕ}
    (hn : Algebra.trdeg k K ≤ n0) (z : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ)
    (hα : aeval α (St.reducedDenominator hc z) ≠ 0) (s t : κ) :
    St.classMap hc α (s + t) z = St.classMap hc α s (St.classMap hc α t z) := by
  classical
  let ι := Fin (M * N) ⊕ Fin 2
  obtain ⟨x, hx⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf (S.L_fin (S.xi z)) ι
  let F := IntermediateField.adjoin k (S.L (S.xi z) : Set κ)
  let l₁ : ParameterLetter ι (M * N) := (Sum.inl, X (Sum.inr 0) + X (Sum.inr 1))
  let l₂ : ParameterLetter ι (M * N) := (Sum.inl, X (Sum.inr 0))
  let l₃ : ParameterLetter ι (M * N) := (Sum.inl, X (Sum.inr 1))
  let x' : ι → κ := Sum.elim α ![s, t]
  have hgα : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) (x ∘ Sum.inl) := hx.comp Sum.inl Sum.inl_injective
  have hux : aeval (x ∘ Sum.inl) (St.reducedDenominator hc z) ≠ 0 := aeval_ne_zero_of_isGenericOver hgα (St.reducedDenominator_ne_zero hc z)
  let rr : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![X (Fin.last _), 0]
  let rr' : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![0, X (Fin.last _)]
  have g1 := isGenericOver_snoc_aeval hx Sum.inl (X (Sum.inr 0) + X (Sum.inr 1)) rr (fun i => rfl) (by simp [rr])
  have g3 := isGenericOver_snoc_aeval hx Sum.inl (X (Sum.inr 1)) rr' (fun i => rfl) (by simp [rr'])
  have g2 := isGenericOver_snoc_aeval hx Sum.inl (X (Sum.inr 0)) rr (fun i => rfl) (by simp [rr])
  simp only [map_add, aeval_X] at g1 g2 g3
  have hxi3 : S.xi (S.evalShape R sh (fun i j => (x ∘ Sum.inl) (finProdFinEquiv (i, j))) (x (Sum.inr 1)) z) =
      S.xi z := ((hsh z _ (isGenericFamilyOver_of_isGenericOver z hgα)).1 _).2
  have heq : St.wordOnClasses hc [l₁] x z = St.wordOnClasses hc [l₂, l₃] x z := by
    simp only [wordOnClasses_cons, wordOnClasses_nil, l₁, l₂, l₃, map_add, aeval_X]
    rw [St.classMap_eq_evalShape_of_isGenericOver hc hsh z _ _ g1, St.classMap_eq_evalShape_of_isGenericOver hc hsh z _ _ g3,
      St.classMap_eq_evalShape_of_isGenericOver hc hsh _ _ _ (by rw [hxi3]; exact g2), (hsh z _ (isGenericFamilyOver_of_isGenericOver z hgα)).2]
  have hsp : ∀ f : MvPolynomial ι (S.L (S.xi z)), aeval x f = 0 → aeval x' f = 0 := fun f hf => by
    rw [algebraicIndependent_iff.1 ((Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).1 hx) f hf, map_zero]
  have hu : ∀ l ∈ [l₁] ++ [l₂, l₃], aeval (x ∘ l.1) (St.reducedDenominator hc z) ≠ 0 := by
    intro l hl
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil] at hl
    rcases hl with rfl | rfl | rfl | h <;> first | exact hux | exact absurd h id
  have hu' : ∀ l ∈ [l₁] ++ [l₂, l₃], aeval (x' ∘ l.1) (St.reducedDenominator hc z) ≠ 0 := by
    intro l hl
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil] at hl
    rcases hl with rfl | rfl | rfl | h <;> first | exact hα | exact absurd h id
  have := St.wordOnClasses_eq_of_specialization hc hinf hn z [l₁] [l₂, l₃] x x' hsp hu hu' heq
  simp only [wordOnClasses_cons, wordOnClasses_nil, l₁, l₂, l₃, map_add, aeval_X, x', Sum.elim_inr] at this
  exact this

include hsh in
theorem classMap_zero [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) {n0 : ℕ}
    (hn : Algebra.trdeg k K ≤ n0) (z : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ)
    (hα : aeval α (St.reducedDenominator hc z) ≠ 0) : St.classMap hc α 0 z = z := by
  classical
  let ι := Fin (M * N) ⊕ Fin 1
  obtain ⟨x, hx⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf (S.L_fin (S.xi z)) ι
  let F := IntermediateField.adjoin k (S.L (S.xi z) : Set κ)
  have hgα : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) (x ∘ Sum.inl) := hx.comp Sum.inl Sum.inl_injective
  have hux : aeval (x ∘ Sum.inl) (St.reducedDenominator hc z) ≠ 0 := aeval_ne_zero_of_isGenericOver hgα (St.reducedDenominator_ne_zero hc z)
  let rp : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![X (Fin.last _)]
  let rm : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![-X (Fin.last _)]
  have gp := isGenericOver_snoc_aeval hx Sum.inl (X (Sum.inr 0)) rp (fun i => rfl) (by simp [rp])
  have gm := isGenericOver_snoc_aeval hx Sum.inl (-X (Sum.inr 0)) rm (fun i => rfl) (by simp [rm])
  simp only [map_neg, aeval_X] at gp gm
  have hxi : S.xi (S.evalShape R sh (fun i j => (x ∘ Sum.inl) (finProdFinEquiv (i, j))) (-x (Sum.inr 0)) z) =
      S.xi z := ((hsh z _ (isGenericFamilyOver_of_isGenericOver z hgα)).1 _).2
  have hgen : St.classMap hc (x ∘ Sum.inl) 0 z = z := by
    rw [← add_neg_cancel (x (Sum.inr 0)), St.classMap_add hc hsh hinf hn z _ hux, St.classMap_eq_evalShape_of_isGenericOver hc hsh z _ _ gm,
      St.classMap_eq_evalShape_of_isGenericOver hc hsh _ _ _ (by rw [hxi]; exact gp), ← (hsh z _ (isGenericFamilyOver_of_isGenericOver z hgα)).2, add_neg_cancel,
      evalShape_zero hsh (isGenericFamilyOver_of_isGenericOver z hgα)]
  let l₀ : ParameterLetter ι (M * N) := (Sum.inl, 0)
  let x' : ι → κ := Sum.elim α fun _ => 0
  have hsp : ∀ f : MvPolynomial ι (S.L (S.xi z)), aeval x f = 0 → aeval x' f = 0 := fun f hf => by
    rw [algebraicIndependent_iff.1 ((Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).1 hx) f hf, map_zero]
  have := St.wordOnClasses_eq_of_specialization hc hinf hn z [l₀] [] x x' hsp
    (by
      intro l hl
      simp only [List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hl
      subst hl
      exact hux)
    (by
      intro l hl
      simp only [List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hl
      subst hl
      exact hα)
    (by simp only [wordOnClasses_cons, wordOnClasses_nil, l₀, map_zero]; exact hgen)
  simp only [wordOnClasses_cons, wordOnClasses_nil, l₀, map_zero] at this
  exact this

include hsh in
theorem classMap_eq_evalShape_of_algebraicIndependent [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) {n0 : ℕ}
    (hn : Algebra.trdeg k K ≤ n0) (z : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ)
    (hα : AlgebraicIndependent (S.L (S.xi z)) α) (s : κ) :
    St.classMap hc α s z = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s z := by
  classical
  have hgα : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) α := (Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).2 hα
  have hL := S.L_fin (S.xi z)
  have hB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite ((S.L (S.xi z) : Set κ) ∪ range α ∪ {s}) :=
    (hL.union (Desingularization.AbsorbingWords.isRkFinite_range _ α)).union (Matroid.isRkFinite_of_finite _ (finite_singleton s))
  obtain ⟨w, hw⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf hB Unit
  set s₁ := w ()
  have hsm : s ∈ IntermediateField.adjoin k ((S.L (S.xi z) : Set κ) ∪ range α ∪ {s}) :=
    IntermediateField.subset_adjoin k _ (Or.inr rfl)
  have hw2 := isGenericOver_aeval_of_bind_eq_X hw (fun _ : Unit => C ⟨s, hsm⟩ - X ()) (fun _ : Unit => C ⟨s, hsm⟩ - X ())
    (fun _ => by simp)
  simp only [map_sub, aeval_C, aeval_X] at hw2
  have hsub : (S.L (S.xi z) : Set κ) ∪ range α ⊆ (S.L (S.xi z) : Set κ) ∪ range α ∪ {s} :=
    subset_union_left
  have hg1 : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z) ∪ range α) fun _ : Unit => s₁ :=
    (show Desingularization.AbsorbingWords.IsGenericOver k _ w from hw).mono hB hsub
  have hg2 : Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z) ∪ range α) fun _ : Unit => s - s₁ := hw2.mono hB hsub
  have snoc_of : ∀ c : κ, Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z) ∪ range α) (fun _ : Unit => c) →
      Desingularization.AbsorbingWords.IsGenericOver k (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) α c) := fun c hc' => by
    have h1 := (Desingularization.AbsorbingWords.isGenericOver_sumElim_iff hL (a := α) (b := fun _ : Unit => c)).2 ⟨hgα, hc'⟩
    have h2 := h1.comp (fun j : Fin (M * N + 1) => Fin.lastCases (Sum.inr ()) Sum.inl j) (by
      intro a b e
      induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp_all)
    convert h2 using 1
    funext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp
  have hu : aeval α (St.reducedDenominator hc z) ≠ 0 := aeval_ne_zero_of_isGenericOver hgα (St.reducedDenominator_ne_zero hc z)
  have hxi : S.xi (S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) (s - s₁) z) = S.xi z :=
    ((hsh z _ (isGenericFamilyOver_of_isGenericOver z hgα)).1 _).2
  have e : s = s₁ + (s - s₁) := by ring
  rw [e, St.classMap_add hc hsh hinf hn z α hu, St.classMap_eq_evalShape_of_isGenericOver hc hsh z α _ (snoc_of _ hg2),
    St.classMap_eq_evalShape_of_isGenericOver hc hsh _ α _ (by rw [hxi]; exact snoc_of _ hg1), ← (hsh z _ (isGenericFamilyOver_of_isGenericOver z hgα)).2]

end WordBaseData

end

end Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure
