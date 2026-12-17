import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ClassMapGeneric
open Set MvPolynomial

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
  [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ) (hN : NiceBasePoints ι₀ v)

namespace ClassMapData

include hsh hinf hN in
theorem classMap_neg_classMap {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0) (s : κ)
    (z : PointClassOver K v ι₀) (hz : S.xi z = S.xi y₀) : St.classMap hc α (-s) (St.classMap hc α s z) = z := by
  have hα' : aeval α (St.reducedDenominator hc z) ≠ 0 := by rw [St.aeval_reducedDenominator_eq_of_index_eq hc hz]; exact hα
  rw [← St.classMap_add hc hsh hinf hN z α hα', neg_add_cancel, St.classMap_zero hc hsh hinf hN z α hα']

noncomputable def classMapPerm {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) : Equiv.Perm (S.Fiber y₀) where
  toFun y := ⟨St.classMap hc α s y.1, (St.index_classMap hc α s y.1).trans y.2⟩
  invFun y := ⟨St.classMap hc α (-s) y.1, (St.index_classMap hc α (-s) y.1).trans y.2⟩
  left_inv y := Subtype.ext (St.classMap_neg_classMap hc hsh hinf hN hα s y.1 y.2)
  right_inv y := Subtype.ext (by
    have := St.classMap_neg_classMap hc hsh hinf hN hα (-s) y.1 y.2
    rwa [neg_neg] at this)

theorem classMapPerm_apply {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (y : S.Fiber y₀) : (St.classMapPerm hc hsh hinf hN hα s y).1 = St.classMap hc α s y.1 := rfl

theorem classMapPerm_mem_finiteRankSupportSubgroup {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) : St.classMapPerm hc hsh hinf hN hα s ∈ S.finiteRankSupportSubgroup y₀ := by
  refine ⟨fun σ hσ y y' e => ?_, range α ∪ {s}, ?_, fun σ hσ y => ?_⟩
  · have hu : aeval α (St.reducedDenominator hc y.1) ≠ 0 := by rw [St.aeval_reducedDenominator_eq_of_index_eq hc y.2]; exact hα
    have := St.classMap_smul hc σ y.1 α s hu
    rw [S.Gp_res σ hσ] at this
    rw [classMapPerm_apply, classMapPerm_apply, e]
    exact this
  · exact (Desingularization.AbsorbingWords.isRkFinite_range _ α).union (Matroid.isRkFinite_of_finite _ (finite_singleton s))
  · apply Subtype.ext
    have hu : aeval α (St.reducedDenominator hc y.1) ≠ 0 := by rw [St.aeval_reducedDenominator_eq_of_index_eq hc y.2]; exact hα
    have h1 : (fun i => S.res σ.val (α i)) = α := funext fun i => hσ _ (Or.inl ⟨i, rfl⟩)
    have h2 : S.res σ.val s = s := hσ _ (Or.inr rfl)
    have := St.classMap_smul hc σ.val y.1 α s hu
    rw [h1, h2] at this
    rw [classMapPerm_apply, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.coe_smul, this, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.coe_smul, classMapPerm_apply]

open Classical in
noncomputable def classMapElement (y₀ : PointClassOver K v ι₀) (α : Fin (M * N) → κ) (s : κ) : S.finiteRankSupportSubgroup y₀ :=
  if hα : aeval α (St.reducedDenominator hc y₀) ≠ 0 then ⟨_, St.classMapPerm_mem_finiteRankSupportSubgroup hc hsh hinf hN hα s⟩ else 1

theorem classMapElement_apply {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0) (s : κ)
    (y : S.Fiber y₀) : ((St.classMapElement hc hsh hinf hN y₀ α s).1 y).1 = St.classMap hc α s y.1 := by
  rw [classMapElement, dif_pos hα]; rfl

theorem classMapElement_inv_apply {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (y : S.Fiber y₀) : (((St.classMapElement hc hsh hinf hN y₀ α s)⁻¹).1 y).1 = St.classMap hc α (-s) y.1 := by
  rw [classMapElement, dif_pos hα]; rfl

theorem wordClassMap_append {ι : Type} (A B : List (LetterSetup.Letter ι (M * N))) (x : ι → κ) (y : PointClassOver K v ι₀) :
    St.wordClassMap hc (A ++ B) x y = St.wordClassMap hc A x (St.wordClassMap hc B x y) := List.foldr_append ..

theorem wordClassMap_replicate {ι : Type} (k' : ℕ) (l : LetterSetup.Letter ι (M * N)) (x : ι → κ) (y : PointClassOver K v ι₀) :
    St.wordClassMap hc (List.replicate k' l) x y = (St.classMap hc (x ∘ l.1) (aeval x l.2))^[k'] y := by
  induction k' with
  | zero => rfl
  | succ k' ih => rw [List.replicate_succ, wordClassMap_cons, ih, Function.iterate_succ_apply']

theorem classMapElement_pow_apply {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (k' : ℕ) (y : S.Fiber y₀) :
    (((St.classMapElement hc hsh hinf hN y₀ α s) ^ k').1 y).1 = (St.classMap hc α s)^[k'] y.1 := by
  induction k' generalizing y with
  | zero => rfl
  | succ k' ih =>
    rw [pow_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih, St.classMapElement_apply hc hsh hinf hN hα,
      Function.iterate_succ_apply]

theorem classMapElement_inv_pow_apply {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (k' : ℕ) (y : S.Fiber y₀) :
    ((((St.classMapElement hc hsh hinf hN y₀ α s)⁻¹) ^ k').1 y).1 = (St.classMap hc α (-s))^[k'] y.1 := by
  induction k' generalizing y with
  | zero => rfl
  | succ k' ih =>
    rw [pow_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih, St.classMapElement_inv_apply hc hsh hinf hN hα,
      Function.iterate_succ_apply]

theorem classMapElement_zpow_apply {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (n : ℤ) (y : S.Fiber y₀) :
    (((St.classMapElement hc hsh hinf hN y₀ α s) ^ n).1 y).1 =
      (St.classMap hc α (if n < 0 then -s else s))^[n.natAbs] y.1 := by
  rcases n with k' | k'
  · rw [Int.ofNat_eq_natCast, zpow_natCast, St.classMapElement_pow_apply hc hsh hinf hN hα, if_neg (by omega)]
    rfl
  · rw [zpow_negSucc, ← inv_pow, St.classMapElement_inv_pow_apply hc hsh hinf hN hα, if_pos (Int.negSucc_lt_zero k')]
    rfl

theorem list_prod_classMapElement_apply {m : ℕ} (ε : Fin m → ℤ) {y₀ : PointClassOver K v ι₀} (α : Fin m → Fin (M * N) → κ) (s : Fin m → κ)
    (hu : ∀ j, aeval (α j) (St.reducedDenominator hc y₀) ≠ 0) (js : List (Fin m)) (y : S.Fiber y₀) :
    (((js.map fun j => St.classMapElement hc hsh hinf hN y₀ (α j) (s j) ^ ε j).prod).1 y).1 =
      St.wordClassMap hc (WordSetup.wordLetters ε js) (Desingularization.AbsorbingWords.affinePoint α s) y.1 := by
  induction js generalizing y with
  | nil => rfl
  | cons j js ih =>
    have e : WordSetup.wordLetters (M := M) (N := N) ε (j :: js) =
        List.replicate (ε j).natAbs (WordSetup.factorLetter ε j) ++ WordSetup.wordLetters ε js := List.flatMap_cons ..
    rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, Equiv.Perm.mul_apply,
      St.classMapElement_zpow_apply hc hsh hinf hN (hu j), ih, e, wordClassMap_append, wordClassMap_replicate]
    congr 2
    simp only [WordSetup.factorLetter]
    split_ifs <;> simp [Desingularization.AbsorbingWords.affinePoint]

end ClassMapData

include hsh hinf hN in
theorem ClassMapData.exists_extendsToOpenParameters_classMap :
    ∃ h, ExtendsToOpenParameters S R sh (St.reducedDenominator hc) h ∧ ∀ y α s, aeval α (St.reducedDenominator hc y) ≠ 0 →
      ((h y α s).1 ⟨y, rfl⟩).1 = St.classMap hc α s y := by
  refine ⟨St.classMapElement hc hsh hinf hN, ⟨St.reducedDenominator_ne_zero hc, fun σ y₀ α hα => ?_, fun y₀ y₁ α hxi hα => ?_,
    fun y₀ α s y hα => ?_, fun σ y₀ α s y y' hα hy' => ?_,
    fun y₀ m ε α α' s s' hu hu' hsp hw => ?_⟩, fun y α s hα => St.classMapElement_apply hc hsh hinf hN hα s _⟩
  · rw [St.aeval_reducedDenominator_smul hc]; exact (map_ne_zero _).2 hα
  · rw [St.aeval_reducedDenominator_eq_of_index_eq hc hxi.symm]; exact hα
  · have hu : aeval α (St.reducedDenominator hc y₀) ≠ 0 :=
      aeval_ne_zero_of_isGenericOver ((Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).2 hα) (St.reducedDenominator_ne_zero hc y₀)
    rw [St.classMapElement_apply hc hsh hinf hN hu]
    exact St.classMap_eq_evalShape_of_algebraicIndependent hc hsh hinf hN y.1 α (by rw [y.2]; exact hα) s
  · have hu' : aeval (fun i => S.res σ (α i)) (St.reducedDenominator hc (σ • y₀)) ≠ 0 := by
      rw [St.aeval_reducedDenominator_smul hc]; exact (map_ne_zero _).2 hα
    have hu : aeval α (St.reducedDenominator hc y.1) ≠ 0 := by rw [St.aeval_reducedDenominator_eq_of_index_eq hc y.2]; exact hα
    rw [St.classMapElement_apply hc hsh hinf hN hu', hy', St.classMapElement_apply hc hsh hinf hN hα]
    exact St.classMap_smul hc σ y.1 α s hu
  · have key : ∀ (α : Fin m → Fin (M * N) → κ) (s : Fin m → κ),
        (∀ j, aeval (α j) (St.reducedDenominator hc y₀) ≠ 0) → ∀ y : S.Fiber y₀,
        (((Desingularization.AbsorbingWords.valueWord (St.classMapElement hc hsh hinf hN y₀) ε α s).1 y).1 =
          St.wordClassMap hc (WordSetup.wordLetters ε (List.finRange m)) (Desingularization.AbsorbingWords.affinePoint α s) y.1) := fun α s hu y => by
      rw [Desingularization.AbsorbingWords.valueWord, List.ofFn_eq_map]
      exact St.list_prod_classMapElement_apply hc hsh hinf hN ε α s hu _ y
    refine Subtype.ext (Equiv.ext fun y => Subtype.ext ?_)
    rw [key α' s' hu' y]
    have h1 : St.wordClassMap hc (WordSetup.wordLetters ε (List.finRange m)) (Desingularization.AbsorbingWords.affinePoint α s) y.1 = St.wordClassMap hc [] (Desingularization.AbsorbingWords.affinePoint α s) y.1 := by
      rw [← key α s hu y, hw]; rfl
    have hsp' : ∀ f : MvPolynomial ((Fin m × Fin (M * N)) ⊕ Fin m) (S.L (S.xi y.1)),
        aeval (Desingularization.AbsorbingWords.affinePoint α s) f = 0 → aeval (Desingularization.AbsorbingWords.affinePoint α' s') f = 0 := by
      rw [y.2]; exact hsp
    have hul : ∀ (α : Fin m → Fin (M * N) → κ) (s : Fin m → κ), (∀ j, aeval (α j) (St.reducedDenominator hc y₀) ≠ 0) →
        ∀ l ∈ WordSetup.wordLetters ε (List.finRange m) ++ [], aeval (Desingularization.AbsorbingWords.affinePoint α s ∘ l.1) (St.reducedDenominator hc y.1) ≠ 0 :=
      fun α s hu l hl => by
        rw [List.append_nil] at hl
        obtain ⟨j, rfl⟩ := WordSetup.exists_eq_factorLetter_of_mem_wordLetters ε hl
        rw [St.aeval_reducedDenominator_eq_of_index_eq hc y.2]
        exact hu j
    exact St.wordClassMap_eq_of_specialization hc hinf hN y.1 _ [] (Desingularization.AbsorbingWords.affinePoint α s) (Desingularization.AbsorbingWords.affinePoint α' s') hsp' (hul α s hu) (hul α' s' hu') h1

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
