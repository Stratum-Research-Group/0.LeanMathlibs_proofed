import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GenericBlocks
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeriesExistence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterStep
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordSetup
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ClassMap
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ClassWord
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MapCoeffsPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ClassWordSpecialization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalShape
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeries
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.FixingFlatRank
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldFiniteRank
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.IsometryCharacter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.StabilizerFlatRank
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
attribute [local simp] MvPolynomial.bind₁_X_right
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding WordBaseData evalShape_injective_of_isLegalShape
universe uk

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
section
variable {k₀ k : Type uk} [Field k₀] {K κ I : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) v N}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsMoveSystemOfFamilies T S) (St : WordSetup S R sh)
  (hsh : ∀ y α, IsGenericBlock k₀ (S.L (S.xi y)) α →
    (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
    ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))

namespace WordSetup
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding WordBaseData evalShape_injective_of_isLegalShape
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure.WordBaseData hiding classMap classMap_add classMap_eq_evalShape_of_algebraicIndependent classMap_zero composeClassMaps_cons evalShape_zero isGenericBlock_of_isGeneric isGeneric_snoc_of_bind₁_eq_X reducedDenominator reducedDenominator_ne_zero
theorem reducedDenominator_ne_zero (z : PointClass k κ v) : St.reducedDenominator hc z ≠ 0 := by
  obtain ⟨g, hg⟩ := S.trans (toPointClass St.B.P₀ St.hP₀) z
  intro h0
  have := St.aeval_reducedDenominator_smul hc g (toPointClass St.B.P₀ St.hP₀) St.α₀
  rw [hg, h0, map_zero] at this
  exact St.aeval_constants_reducedDenominator_ne_zero hc ((map_eq_zero_iff _ (S.res g).injective).1 this.symm)

include hsh in
theorem evalShape_zero_of_isGenericBlock {z : PointClass k κ v} {α : Fin M → Fin N → κ} (hα : IsGenericBlock k₀ (S.L (S.xi z)) α) :
    S.evalShape R sh α 0 z = z := by
  obtain ⟨hall, hadd⟩ := hsh z α hα
  have hα' : IsGenericBlock k₀ (S.L (S.xi (S.evalShape R sh α 0 z))) α := by rw [(hall 0).2]; exact hα
  refine evalShape_injective R sh α 0 _ _ ((hsh _ α hα').1 0).1 (hall 0).1 ?_
  rw [← hadd, add_zero]

theorem isGenericBlock_of_isGeneric (z : PointClass k κ v) {α : Fin (M * N) → κ} (h : IsGeneric k₀ (S.L (S.xi z)) α) :
    IsGenericBlock k₀ (S.L (S.xi z)) fun i j => α (finProdFinEquiv (i, j)) :=
  h.comp (fun x : Fin M × Fin N => finProdFinEquiv (x.1, x.2)) (fun a b e => by simpa using e)

theorem isGeneric_snoc_aeval {z : PointClass k κ v} {ι : Type} {x : ι → κ} (hx : IsGeneric k₀ (S.L (S.xi z)) x)
    (e : Fin (M * N) → ι) (q : MvPolynomial ι (IntermediateField.adjoin k₀ (S.L (S.xi z) : Set κ)))
    (r : ι → MvPolynomial (Fin (M * N + 1)) (IntermediateField.adjoin k₀ (S.L (S.xi z) : Set κ)))
    (hr1 : ∀ i, r (e i) = X (Fin.castSucc i)) (hr2 : bind₁ r q = X (Fin.last _)) :
    IsGeneric k₀ (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) (x ∘ e) (aeval x q)) := by
  have := isGeneric_aeval_of_bind₁_eq_X hx (fun j => Fin.lastCases q (fun i => X (e i)) j) r (fun j => by
    induction j using Fin.lastCases with
    | last => simpa using hr2
    | cast i => simp [hr1])
  convert this using 1
  funext j
  induction j using Fin.lastCases with
  | last => simp
  | cast i => simp

theorem classWord_nil {ι : Type} (x : ι → κ) (y : PointClass k κ v) : St.classWord hc [] x y = y := rfl

include hsh in
theorem classMap_add [IsAlgClosed κ] (hinf : ¬ (algebraicMatroid k₀ κ).IsRkFinite univ) {n0 : ℕ}
    (hn : Algebra.trdeg k K ≤ n0) (z : PointClass k κ v) (α : Fin (M * N) → κ)
    (hα : aeval α (St.reducedDenominator hc z) ≠ 0) (s t : κ) :
    St.classMap hc α (s + t) z = St.classMap hc α s (St.classMap hc α t z) := by
  classical
  let ι := Fin (M * N) ⊕ Fin 2
  obtain ⟨x, hx⟩ := exists_isGeneric hinf (S.L_fin (S.xi z)) ι
  let F := IntermediateField.adjoin k₀ (S.L (S.xi z) : Set κ)
  let l₁ : LetterParams ι (M * N) := (Sum.inl, X (Sum.inr 0) + X (Sum.inr 1))
  let l₂ : LetterParams ι (M * N) := (Sum.inl, X (Sum.inr 0))
  let l₃ : LetterParams ι (M * N) := (Sum.inl, X (Sum.inr 1))
  let x' : ι → κ := Sum.elim α ![s, t]
  have hgα : IsGeneric k₀ (S.L (S.xi z)) (x ∘ Sum.inl) := hx.comp Sum.inl Sum.inl_injective
  have hux : aeval (x ∘ Sum.inl) (St.reducedDenominator hc z) ≠ 0 := aeval_ne_zero_of_isGeneric hgα (St.reducedDenominator_ne_zero hc z)
  let rr : ι → MvPolynomial (Fin (M * N + 1)) F := Sum.elim (fun i => X (Fin.castSucc i)) ![X (Fin.last _), 0]
  let rr' : ι → MvPolynomial (Fin (M * N + 1)) F := Sum.elim (fun i => X (Fin.castSucc i)) ![0, X (Fin.last _)]
  have g1 := isGeneric_snoc_aeval hx Sum.inl (X (Sum.inr 0) + X (Sum.inr 1)) rr (fun i => rfl) (by simp [rr])
  have g3 := isGeneric_snoc_aeval hx Sum.inl (X (Sum.inr 1)) rr' (fun i => rfl) (by simp [rr'])
  have g2 := isGeneric_snoc_aeval hx Sum.inl (X (Sum.inr 0)) rr (fun i => rfl) (by simp [rr])
  simp only [map_add, aeval_X] at g1 g2 g3
  have hxi3 : S.xi (S.evalShape R sh (fun i j => (x ∘ Sum.inl) (finProdFinEquiv (i, j))) (x (Sum.inr 1)) z) =
      S.xi z := ((hsh z _ (isGenericBlock_of_isGeneric z hgα)).1 _).2
  have heq : St.classWord hc [l₁] x z = St.classWord hc [l₂, l₃] x z := by
    simp only [classWord_cons, classWord_nil, l₁, l₂, l₃, map_add, aeval_X]
    rw [St.classMap_eq_evalShape_of_isGeneric hc hsh z _ _ g1, St.classMap_eq_evalShape_of_isGeneric hc hsh z _ _ g3, St.classMap_eq_evalShape_of_isGeneric hc hsh _ _ _ (by rw [hxi3]; exact g2),
      (hsh z _ (isGenericBlock_of_isGeneric z hgα)).2]
  have hsp : ∀ f : MvPolynomial ι (S.L (S.xi z)), aeval x f = 0 → aeval x' f = 0 := fun f hf => by
    rw [algebraicIndependent_iff.1 ((isGeneric_intermediateField_iff_algebraicIndependent _).1 hx) f hf, map_zero]
  have hu : ∀ l ∈ [l₁] ++ [l₂, l₃], aeval (x ∘ l.1) (St.reducedDenominator hc z) ≠ 0 := by
    intro l hl; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil] at hl
    rcases hl with rfl | rfl | rfl | h <;> first | exact hux | exact absurd h id
  have hu' : ∀ l ∈ [l₁] ++ [l₂, l₃], aeval (x' ∘ l.1) (St.reducedDenominator hc z) ≠ 0 := by
    intro l hl; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil] at hl
    rcases hl with rfl | rfl | rfl | h <;> first | exact hα | exact absurd h id
  have := St.classWord_eq_of_specializes hc hinf hn z [l₁] [l₂, l₃] x x' hsp hu hu' heq
  simp only [classWord_cons, classWord_nil, l₁, l₂, l₃, map_add, aeval_X, x', Sum.elim_inr] at this
  exact this

include hsh in
theorem classMap_zero [IsAlgClosed κ] (hinf : ¬ (algebraicMatroid k₀ κ).IsRkFinite univ) {n0 : ℕ}
    (hn : Algebra.trdeg k K ≤ n0) (z : PointClass k κ v) (α : Fin (M * N) → κ)
    (hα : aeval α (St.reducedDenominator hc z) ≠ 0) : St.classMap hc α 0 z = z := by
  classical
  let ι := Fin (M * N) ⊕ Fin 1
  obtain ⟨x, hx⟩ := exists_isGeneric hinf (S.L_fin (S.xi z)) ι
  let F := IntermediateField.adjoin k₀ (S.L (S.xi z) : Set κ)
  have hgα : IsGeneric k₀ (S.L (S.xi z)) (x ∘ Sum.inl) := hx.comp Sum.inl Sum.inl_injective
  have hux : aeval (x ∘ Sum.inl) (St.reducedDenominator hc z) ≠ 0 := aeval_ne_zero_of_isGeneric hgα (St.reducedDenominator_ne_zero hc z)
  let rp : ι → MvPolynomial (Fin (M * N + 1)) F := Sum.elim (fun i => X (Fin.castSucc i)) ![X (Fin.last _)]
  let rm : ι → MvPolynomial (Fin (M * N + 1)) F := Sum.elim (fun i => X (Fin.castSucc i)) ![-X (Fin.last _)]
  have gp := isGeneric_snoc_aeval hx Sum.inl (X (Sum.inr 0)) rp (fun i => rfl) (by simp [rp])
  have gm := isGeneric_snoc_aeval hx Sum.inl (-X (Sum.inr 0)) rm (fun i => rfl) (by simp [rm])
  simp only [map_neg, aeval_X] at gp gm
  have hxi : S.xi (S.evalShape R sh (fun i j => (x ∘ Sum.inl) (finProdFinEquiv (i, j))) (-x (Sum.inr 0)) z) =
      S.xi z := ((hsh z _ (isGenericBlock_of_isGeneric z hgα)).1 _).2
  have hgen : St.classMap hc (x ∘ Sum.inl) 0 z = z := by
    rw [← add_neg_cancel (x (Sum.inr 0)), St.classMap_add hc hsh hinf hn z _ hux, St.classMap_eq_evalShape_of_isGeneric hc hsh z _ _ gm,
      St.classMap_eq_evalShape_of_isGeneric hc hsh _ _ _ (by rw [hxi]; exact gp), ← (hsh z _ (isGenericBlock_of_isGeneric z hgα)).2, add_neg_cancel,
      evalShape_zero_of_isGenericBlock hsh (isGenericBlock_of_isGeneric z hgα)]
  let l₀ : LetterParams ι (M * N) := (Sum.inl, 0)
  let x' : ι → κ := Sum.elim α fun _ => 0
  have hsp : ∀ f : MvPolynomial ι (S.L (S.xi z)), aeval x f = 0 → aeval x' f = 0 := fun f hf => by
    rw [algebraicIndependent_iff.1 ((isGeneric_intermediateField_iff_algebraicIndependent _).1 hx) f hf, map_zero]
  have := St.classWord_eq_of_specializes hc hinf hn z [l₀] [] x x' hsp
    (by intro l hl; simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hl; subst hl; exact hux)
    (by intro l hl; simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hl; subst hl; exact hα)
    (by simp only [classWord_cons, classWord_nil, l₀, map_zero]; exact hgen)
  simp only [classWord_cons, classWord_nil, l₀, map_zero] at this
  exact this

include hsh in
theorem classMap_eq_evalShape_of_algebraicIndependent [IsAlgClosed κ] (hinf : ¬ (algebraicMatroid k₀ κ).IsRkFinite univ) {n0 : ℕ}
    (hn : Algebra.trdeg k K ≤ n0) (z : PointClass k κ v) (α : Fin (M * N) → κ)
    (hα : AlgebraicIndependent (S.L (S.xi z)) α) (s : κ) :
    St.classMap hc α s z = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s z := by
  classical
  have hgα : IsGeneric k₀ (S.L (S.xi z)) α := (isGeneric_intermediateField_iff_algebraicIndependent _).2 hα
  have hL := S.L_fin (S.xi z)
  have hB : (algebraicMatroid k₀ κ).IsRkFinite ((S.L (S.xi z) : Set κ) ∪ range α ∪ {s}) :=
    (hL.union (isRkFinite_range _ α)).union (Matroid.isRkFinite_of_finite _ (finite_singleton s))
  obtain ⟨w, hw⟩ := exists_isGeneric hinf hB Unit
  set s₁ := w ()
  have hsm : s ∈ IntermediateField.adjoin k₀ ((S.L (S.xi z) : Set κ) ∪ range α ∪ {s}) :=
    IntermediateField.subset_adjoin k₀ _ (Or.inr rfl)
  have hw2 := isGeneric_aeval_of_bind₁_eq_X hw (fun _ : Unit => MvPolynomial.C ⟨s, hsm⟩ - X ()) (fun _ : Unit => MvPolynomial.C ⟨s, hsm⟩ - X ())
    (fun _ => by simp)
  simp only [map_sub, aeval_C, aeval_X] at hw2
  have hsub : (S.L (S.xi z) : Set κ) ∪ range α ⊆ (S.L (S.xi z) : Set κ) ∪ range α ∪ {s} :=
    subset_union_left
  have hg1 : IsGeneric k₀ (S.L (S.xi z) ∪ range α) fun _ : Unit => s₁ :=
    (show IsGeneric k₀ _ w from hw).of_subset hB hsub
  have hg2 : IsGeneric k₀ (S.L (S.xi z) ∪ range α) fun _ : Unit => s - s₁ := hw2.of_subset hB hsub
  have snoc_of : ∀ c : κ, IsGeneric k₀ (S.L (S.xi z) ∪ range α) (fun _ : Unit => c) →
      IsGeneric k₀ (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) α c) := fun c hc' => by
    have h1 := (isGeneric_sumElim_iff hL (a := α) (b := fun _ : Unit => c)).2 ⟨hgα, hc'⟩
    have h2 := h1.comp (fun j : Fin (M * N + 1) => Fin.lastCases (Sum.inr ()) Sum.inl j) (by
      intro a b e
      induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp_all)
    convert h2 using 1
    funext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp
  have hu : aeval α (St.reducedDenominator hc z) ≠ 0 := aeval_ne_zero_of_isGeneric hgα (St.reducedDenominator_ne_zero hc z)
  have hxi : S.xi (S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) (s - s₁) z) = S.xi z :=
    ((hsh z _ (isGenericBlock_of_isGeneric z hgα)).1 _).2
  have e : s = s₁ + (s - s₁) := by ring
  rw [e, St.classMap_add hc hsh hinf hn z α hu, St.classMap_eq_evalShape_of_isGeneric hc hsh z α _ (snoc_of _ hg2),
    St.classMap_eq_evalShape_of_isGeneric hc hsh _ α _ (by rw [hxi]; exact snoc_of _ hg1), ← (hsh z _ (isGenericBlock_of_isGeneric z hgα)).2]

end WordSetup
end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
