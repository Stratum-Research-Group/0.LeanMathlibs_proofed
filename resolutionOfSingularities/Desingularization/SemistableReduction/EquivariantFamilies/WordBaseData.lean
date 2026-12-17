import Desingularization.SemistableReduction.EquivariantFamilies.ShapeEvaluation
open Set MvPolynomial

namespace Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure

open Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

theorem exists_nat_trdeg_le (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] : ∃ n : ℕ, Algebra.trdeg k K ≤ n := by
  have : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra k K) K :=
    IsLocalization.isAlgebraic K (Algebra.EssFiniteType.submonoid k K)
  refine ⟨(Algebra.EssFiniteType.finset k K).card, ?_⟩
  have := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := k) (A := K)
    (s := (Algebra.EssFiniteType.finset k K : Set K))
  simpa using this

theorem exists_finset_adjoin_eq_div (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
    (v : AbsoluteValue K ℝ) : ∃ A : Finset K, (∀ a ∈ A, v a ≤ 1) ∧
      ∀ z : K, ∃ a ∈ Algebra.adjoin k (A : Set K), ∃ b ∈ Algebra.adjoin k (A : Set K),
        b ≠ 0 ∧ z = a / b := by
  classical
  obtain ⟨s, hs⟩ := (IntermediateField.fg_top_iff (F := k) (E := K)).2 inferInstance
  let g : K → K := fun a => if v a ≤ 1 then a else a⁻¹
  refine ⟨s.image g, fun a ha => ?_, fun z => ?_⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
    by_cases h : v b ≤ 1
    · simp only [g, if_pos h]; exact h
    · simp only [g, if_neg h, map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))
  · have hsub : (s : Set K) ⊆ IntermediateField.adjoin k ((s.image g : Finset K) : Set K) := by
      intro b hb
      rw [SetLike.mem_coe]
      have hgb : g b ∈ IntermediateField.adjoin k ((s.image g : Finset K) : Set K) :=
        IntermediateField.subset_adjoin k _ (Finset.mem_coe.2 (Finset.mem_image_of_mem g hb))
      by_cases h : v b ≤ 1
      · simpa only [g, if_pos h] using hgb
      · simp only [g, if_neg h] at hgb
        simpa using inv_mem hgb
    have : z ∈ IntermediateField.adjoin k ((s.image g : Finset K) : Set K) := by
      have h1 : IntermediateField.adjoin k (s : Set K) ≤
          IntermediateField.adjoin k ((s.image g : Finset K) : Set K) :=
        IntermediateField.adjoin_le_iff.2 hsub
      rw [hs] at h1
      exact h1 trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 this
    by_cases hb0 : b = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp [hb0]⟩
    · exact ⟨a, ha, b, hb, hb0, rfl⟩

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N)
  (S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS) {i₀ : I} {j₀ : Fin N}
  (R : S.AdditiveFamily i₀ j₀) {M : ℕ} (sh : List (((I × Bool) × Fin M) ⊕ Bool))

structure WordBaseData where
  Ũ : MvPolynomial (Fin (M * N)) K
  B : BaseData k κ v (rename Fin.castSucc Ũ)
  α₀ : Fin (M * N) → κ
  t₀ : κ
  hc₀ : B.c₀ = constantParameters α₀ t₀
  hP₀ : B.P₀ ∈ Desingularization.AbsorbingWords.pointsOver k κ v
  hW₀ : B.W₀ ∈ Desingularization.AbsorbingWords.pointsOver k κ v
  gen : Desingularization.AbsorbingWords.IsGenericOver k (Desingularization.AbsorbingWords.residueFieldImage B.P₀) (Fin.snoc (α := fun _ => κ) α₀ t₀)
  hev : Desingularization.AbsorbingWords.mkPointClassOver B.W₀ hW₀ = S.evalShape R sh (fun i j => α₀ (finProdFinEquiv (i, j))) t₀ (Desingularization.AbsorbingWords.mkPointClassOver B.P₀ hP₀)

end

end Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure
