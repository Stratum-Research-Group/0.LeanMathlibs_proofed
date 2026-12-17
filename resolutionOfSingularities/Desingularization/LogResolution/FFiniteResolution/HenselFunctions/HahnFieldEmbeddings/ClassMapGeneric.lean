import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.NiceBasePointsSpecialization
open Set MvPolynomial
attribute [local simp] MvPolynomial.bind₁_X_right

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation

section
variable {k g K κ I : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [IsScalarTower k g K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}
  {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : ClassMapData S R sh)
  (hsh : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi y)) α →
    (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
    ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))

namespace ClassMapData

theorem aeval_initialParams_reducedDenominator_ne_zero : aeval St.α₀ (St.reducedDenominator hc (pointClass v St.B.P₀ St.hP₀ St.gP₀)) ≠ 0 := by
  rw [St.aeval_reducedDenominator_eq_coeff_evalAt hc _ St.hP₀ St.gP₀ rfl St.α₀ St.t₀, ← St.hc₀]
  intro h
  have := (Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_zero_iff_norm_lt_one (le_of_eq St.B.adm.norm_U)).1 h
  rw [St.B.adm.norm_U] at this
  exact lt_irrefl _ this

theorem classMap_initialParams_eq_evalShape : St.classMap hc St.α₀ St.t₀ (pointClass v St.B.P₀ St.hP₀ St.gP₀) =
    S.evalShape R sh (fun i j => St.α₀ (finProdFinEquiv (i, j))) St.t₀ (pointClass v St.B.P₀ St.hP₀ St.gP₀) := by
  have ha : LetterSetup.IsAdmissible v St.denominator St.B.P₀ (constParams St.α₀ St.t₀) := St.hc₀ ▸ St.B.adm
  rw [St.classMap_eq_pointClass_of_isAdmissible hc (St.aeval_initialParams_reducedDenominator_ne_zero hc) St.hP₀ St.gP₀ rfl ha le_rfl zero_lt_one (fun i => by simp), ← St.hev]
  refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_congr ?_ _ _ _ _
  rw [St.B.pointOf_congr rfl St.hc₀.symm ha St.B.adm, St.B.pointOf_isAdmissible_eq_endPoint]

include hsh in
theorem classMap_eq_evalShape_of_isGenericOver [IsAlgClosed κ] (z : PointClassOver K v ι₀) (α : Fin (M * N) → κ) (s : κ)
    (hg : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) α s)) :
    St.classMap hc α s z = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s z := by
  set y₀ := pointClass v St.B.P₀ St.hP₀ St.gP₀
  have hL₀ : (S.L (S.xi y₀) : Set κ) = Desingularization.AbsorbingWords.residueFieldImage St.B.P₀ := hc.2.1 _ _ _
  have hB₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (S.L (S.xi y₀)) := S.L_fin _
  have hBz : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (S.L (S.xi z)) := S.L_fin _
  obtain ⟨g₁, hg₁⟩ := S.trans y₀ z
  have h1 : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z))
      fun j => S.res g₁ (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ j) := by
    have := (hL₀ ▸ St.gen).image hB₀ (S.res g₁)
    rwa [← S.defField_index_smul, hg₁] at this
  obtain ⟨τ, hτfix, hτ⟩ := Desingularization.AbsorbingWords.IsGenericOver.exists_algEquiv_eq_on_closure_apply_eq hBz h1 hg
  obtain ⟨g₂, hg₂z, hg₂⟩ := S.lift z τ fun c hc' => hτfix c
    (Matroid.subset_closure (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ) _ (by rw [Desingularization.AbsorbingWords.algebraicMatroid_ground_eq_univ]; exact subset_univ _) hc')
  set σ := g₂ * g₁
  have hgz : σ • y₀ = z := by rw [mul_smul, hg₁, hg₂z]
  have hgx : ∀ j, S.res σ (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ j) =
      Fin.snoc (α := fun _ => κ) α s j := fun j => by
    rw [map_mul, AlgEquiv.mul_apply, hg₂, hτ j]
  have hα : (fun i => S.res σ (St.α₀ i)) = α := funext fun i => by
    have := hgx (Fin.castSucc i); simpa using this
  have hs : S.res σ St.t₀ = s := by
    have := hgx (Fin.last _); simpa using this
  have hgen0 : Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi y₀)) fun i j => St.α₀ (finProdFinEquiv (i, j)) := by
    have := (hL₀ ▸ St.gen).comp (fun x : Fin M × Fin N => Fin.castSucc (finProdFinEquiv (x.1, x.2)))
      (fun a b e => by simpa using e)
    have e : (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ ∘ fun x : Fin M × Fin N =>
        Fin.castSucc (finProdFinEquiv (x.1, x.2))) = fun x => St.α₀ (finProdFinEquiv (x.1, x.2)) := by
      funext x; simp
    rw [e] at this
    exact this
  obtain ⟨hall, -⟩ := hsh y₀ _ hgen0
  rw [← hgz, ← hα, ← hs, St.classMap_smul hc σ y₀ St.α₀ St.t₀ (St.aeval_initialParams_reducedDenominator_ne_zero hc), St.classMap_initialParams_eq_evalShape hc,
    ShapeEvaluation.smul_evalShape R σ sh _ _ _ (hall St.t₀).1]

theorem reducedDenominator_ne_zero (z : PointClassOver K v ι₀) : St.reducedDenominator hc z ≠ 0 := by
  obtain ⟨σ, hσ⟩ := S.trans (pointClass v St.B.P₀ St.hP₀ St.gP₀) z
  intro h0
  have := St.aeval_reducedDenominator_smul hc σ (pointClass v St.B.P₀ St.hP₀ St.gP₀) St.α₀
  rw [hσ, h0, map_zero] at this
  exact St.aeval_initialParams_reducedDenominator_ne_zero hc ((map_eq_zero_iff _ (S.res σ).injective).1 this.symm)

include hsh in
theorem evalShape_zero {z : PointClassOver K v ι₀} {α : Fin M → Fin N → κ} (hα : Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi z)) α) :
    S.evalShape R sh α 0 z = z := by
  obtain ⟨hall, hadd⟩ := hsh z α hα
  have hα' : Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi (S.evalShape R sh α 0 z))) α := by rw [(hall 0).2]; exact hα
  refine ShapeEvaluation.evalShape_inj R sh α 0 _ _ ((hsh _ α hα').1 0).1 (hall 0).1 ?_
  rw [← hadd, add_zero]

theorem isGenericFamilyOver_of_isGenericOver (z : PointClassOver K v ι₀) {α : Fin (M * N) → κ} (h : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) α) :
    Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi z)) fun i j => α (finProdFinEquiv (i, j)) :=
  h.comp (fun x : Fin M × Fin N => finProdFinEquiv (x.1, x.2)) (fun a b e => by simpa using e)

theorem isGenericOver_snoc_aeval {z : PointClassOver K v ι₀} {ι : Type} {x : ι → κ} (hx : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) x)
    (e : Fin (M * N) → ι)
    (q : MvPolynomial ι (IntermediateField.adjoin ι₀.fieldRange (S.L (S.xi z) : Set κ)))
    (r : ι → MvPolynomial (Fin (M * N + 1)) (IntermediateField.adjoin ι₀.fieldRange (S.L (S.xi z) : Set κ)))
    (hr1 : ∀ i, r (e i) = X (Fin.castSucc i)) (hr2 : bind₁ r q = X (Fin.last _)) :
    Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) (x ∘ e) (aeval x q)) := by
  have := isGenericOver_aeval_subst hx (fun j => Fin.lastCases q (fun i => X (e i)) j) r (fun j => by
    induction j using Fin.lastCases with
    | last => simpa using hr2
    | cast i => simp [hr1])
  convert this using 1
  funext j
  induction j using Fin.lastCases with
  | last => simp
  | cast i => simp

variable [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ) (hN : NiceBasePoints ι₀ v)

include hsh hinf hN in
theorem classMap_add (z : PointClassOver K v ι₀) (α : Fin (M * N) → κ) (hα : aeval α (St.reducedDenominator hc z) ≠ 0) (s t : κ) :
    St.classMap hc α (s + t) z = St.classMap hc α s (St.classMap hc α t z) := by
  classical
  let ι := Fin (M * N) ⊕ Fin 2
  obtain ⟨x, hx⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf (S.L_fin (S.xi z)) ι
  let F := IntermediateField.adjoin ι₀.fieldRange (S.L (S.xi z) : Set κ)
  let l₁ : LetterSetup.Letter ι (M * N) := (Sum.inl, X (Sum.inr 0) + X (Sum.inr 1))
  let l₂ : LetterSetup.Letter ι (M * N) := (Sum.inl, X (Sum.inr 0))
  let l₃ : LetterSetup.Letter ι (M * N) := (Sum.inl, X (Sum.inr 1))
  let x' : ι → κ := Sum.elim α ![s, t]
  have hgα : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) (x ∘ Sum.inl) := hx.comp Sum.inl Sum.inl_injective
  have hux : aeval (x ∘ Sum.inl) (St.reducedDenominator hc z) ≠ 0 := aeval_ne_zero_of_isGenericOver hgα (St.reducedDenominator_ne_zero hc z)
  let rr : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![X (Fin.last _), 0]
  let rr' : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![0, X (Fin.last _)]
  have g1 := ClassMapData.isGenericOver_snoc_aeval (M := M) hx Sum.inl (X (Sum.inr 0) + X (Sum.inr 1)) rr
    (fun i => rfl) (by simp [rr])
  have g3 := ClassMapData.isGenericOver_snoc_aeval (M := M) hx Sum.inl (X (Sum.inr 1)) rr' (fun i => rfl) (by simp [rr'])
  have g2 := ClassMapData.isGenericOver_snoc_aeval (M := M) hx Sum.inl (X (Sum.inr 0)) rr (fun i => rfl) (by simp [rr])
  simp only [map_add, aeval_X] at g1 g2 g3
  have hxi3 : S.xi (S.evalShape R sh (fun i j => (x ∘ Sum.inl) (finProdFinEquiv (i, j))) (x (Sum.inr 1)) z) =
      S.xi z := ((hsh z _ (ClassMapData.isGenericFamilyOver_of_isGenericOver (M := M) z hgα)).1 _).2
  have heq : St.wordClassMap hc [l₁] x z = St.wordClassMap hc [l₂, l₃] x z := by
    simp only [wordClassMap_cons, wordClassMap_nil, l₁, l₂, l₃, map_add, aeval_X]
    rw [St.classMap_eq_evalShape_of_isGenericOver hc hsh z _ _ g1, St.classMap_eq_evalShape_of_isGenericOver hc hsh z _ _ g3,
      St.classMap_eq_evalShape_of_isGenericOver hc hsh _ _ _ (by rw [hxi3]; exact g2), (hsh z _ (ClassMapData.isGenericFamilyOver_of_isGenericOver (M := M) z hgα)).2]
  have hsp : ∀ f : MvPolynomial ι (S.L (S.xi z)), aeval x f = 0 → aeval x' f = 0 := fun f hf => by
    rw [algebraicIndependent_iff.1 ((Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).1 hx) f hf, map_zero]
  have hu : ∀ l ∈ [l₁] ++ [l₂, l₃], aeval (x ∘ l.1) (St.reducedDenominator hc z) ≠ 0 := by
    intro l hl; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil] at hl
    rcases hl with rfl | rfl | rfl | h <;> first | exact hux | exact absurd h id
  have hu' : ∀ l ∈ [l₁] ++ [l₂, l₃], aeval (x' ∘ l.1) (St.reducedDenominator hc z) ≠ 0 := by
    intro l hl; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil] at hl
    rcases hl with rfl | rfl | rfl | h <;> first | exact hα | exact absurd h id
  have := St.wordClassMap_eq_of_specialization hc hinf hN z [l₁] [l₂, l₃] x x' hsp hu hu' heq
  simp only [wordClassMap_cons, wordClassMap_nil, l₁, l₂, l₃, map_add, aeval_X, x', Sum.elim_inr] at this
  exact this

include hsh hinf hN in
theorem classMap_zero (z : PointClassOver K v ι₀) (α : Fin (M * N) → κ) (hα : aeval α (St.reducedDenominator hc z) ≠ 0) :
    St.classMap hc α 0 z = z := by
  classical
  let ι := Fin (M * N) ⊕ Fin 1
  obtain ⟨x, hx⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf (S.L_fin (S.xi z)) ι
  let F := IntermediateField.adjoin ι₀.fieldRange (S.L (S.xi z) : Set κ)
  have hgα : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) (x ∘ Sum.inl) := hx.comp Sum.inl Sum.inl_injective
  have hux : aeval (x ∘ Sum.inl) (St.reducedDenominator hc z) ≠ 0 := aeval_ne_zero_of_isGenericOver hgα (St.reducedDenominator_ne_zero hc z)
  let rp : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![X (Fin.last _)]
  let rm : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![-X (Fin.last _)]
  have gp := ClassMapData.isGenericOver_snoc_aeval (M := M) hx Sum.inl (X (Sum.inr 0)) rp (fun i => rfl) (by simp [rp])
  have gm := ClassMapData.isGenericOver_snoc_aeval (M := M) hx Sum.inl (-X (Sum.inr 0)) rm (fun i => rfl) (by simp [rm])
  simp only [map_neg, aeval_X] at gp gm
  have hxi : S.xi (S.evalShape R sh (fun i j => (x ∘ Sum.inl) (finProdFinEquiv (i, j))) (-x (Sum.inr 0)) z) =
      S.xi z := ((hsh z _ (ClassMapData.isGenericFamilyOver_of_isGenericOver (M := M) z hgα)).1 _).2
  have hgen : St.classMap hc (x ∘ Sum.inl) 0 z = z := by
    rw [← add_neg_cancel (x (Sum.inr 0)), St.classMap_add hc hsh hinf hN z _ hux, St.classMap_eq_evalShape_of_isGenericOver hc hsh z _ _ gm,
      St.classMap_eq_evalShape_of_isGenericOver hc hsh _ _ _ (by rw [hxi]; exact gp), ← (hsh z _ (ClassMapData.isGenericFamilyOver_of_isGenericOver (M := M) z hgα)).2,
      add_neg_cancel, ClassMapData.evalShape_zero hsh (ClassMapData.isGenericFamilyOver_of_isGenericOver (M := M) z hgα)]
  let l₀ : LetterSetup.Letter ι (M * N) := (Sum.inl, 0)
  let x' : ι → κ := Sum.elim α fun _ => 0
  have hsp : ∀ f : MvPolynomial ι (S.L (S.xi z)), aeval x f = 0 → aeval x' f = 0 := fun f hf => by
    rw [algebraicIndependent_iff.1 ((Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).1 hx) f hf, map_zero]
  have := St.wordClassMap_eq_of_specialization hc hinf hN z [l₀] [] x x' hsp
    (by intro l hl; simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hl; subst hl; exact hux)
    (by intro l hl; simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hl; subst hl; exact hα)
    (by simp only [wordClassMap_cons, wordClassMap_nil, l₀, map_zero]; exact hgen)
  simp only [wordClassMap_cons, wordClassMap_nil, l₀, map_zero] at this
  exact this

include hsh hinf hN in
theorem classMap_eq_evalShape_of_algebraicIndependent (z : PointClassOver K v ι₀) (α : Fin (M * N) → κ)
    (hα : AlgebraicIndependent (S.L (S.xi z)) α) (s : κ) :
    St.classMap hc α s z = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s z := by
  classical
  have hgα : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) α := (Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).2 hα
  have hL := S.L_fin (S.xi z)
  have hB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite ((S.L (S.xi z) : Set κ) ∪ range α ∪ {s}) :=
    (hL.union (Desingularization.AbsorbingWords.isRkFinite_range _ α)).union (Matroid.isRkFinite_of_finite _ (finite_singleton s))
  obtain ⟨w, hw⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf hB Unit
  set s₁ := w ()
  have hsm : s ∈ IntermediateField.adjoin ι₀.fieldRange ((S.L (S.xi z) : Set κ) ∪ range α ∪ {s}) :=
    IntermediateField.subset_adjoin ι₀.fieldRange _ (Or.inr rfl)
  have hw2 := isGenericOver_aeval_subst hw (fun _ : Unit => C ⟨s, hsm⟩ - X ()) (fun _ : Unit => C ⟨s, hsm⟩ - X ())
    (fun _ => by simp)
  simp only [map_sub, aeval_C, aeval_X] at hw2
  have hsub : (S.L (S.xi z) : Set κ) ∪ range α ⊆ (S.L (S.xi z) : Set κ) ∪ range α ∪ {s} :=
    subset_union_left
  have hg1 : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z) ∪ range α) fun _ : Unit => s₁ :=
    (show Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange _ w from hw).mono hB hsub
  have hg2 : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z) ∪ range α) fun _ : Unit => s - s₁ := hw2.mono hB hsub
  have snoc_of : ∀ c : κ, Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z) ∪ range α) (fun _ : Unit => c) →
      Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) α c) := fun c hc' => by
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
    ((hsh z _ (ClassMapData.isGenericFamilyOver_of_isGenericOver (M := M) z hgα)).1 _).2
  have e : s = s₁ + (s - s₁) := by ring
  rw [e, St.classMap_add hc hsh hinf hN z α hu, St.classMap_eq_evalShape_of_isGenericOver hc hsh z α _ (snoc_of _ hg2),
    St.classMap_eq_evalShape_of_isGenericOver hc hsh _ α _ (by rw [hxi]; exact snoc_of _ hg1),
    ← (hsh z _ (ClassMapData.isGenericFamilyOver_of_isGenericOver (M := M) z hgα)).2]

end ClassMapData

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
