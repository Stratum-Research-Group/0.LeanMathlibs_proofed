import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.InvertedTranscendenceBases
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.InvariantFieldSeparatingBasis
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isSeparable_of_le {F₁ F₂ : IntermediateField k K} (h : F₁ ≤ F₂) {t : K} (ht : IsSeparable F₁ t) :
    IsSeparable F₂ t := by
  apply isSeparable_of_coeff_mem (f := (minpoly F₁ t).map (algebraMap F₁ K))
  · exact Polynomial.Separable.map ht
  · rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
  · intro n
    rw [Polynomial.coeff_map]
    exact h ((minpoly F₁ t).coeff n).2

theorem exists_isSeparablyGenerated_invariant_and_algebraicIndependent (hA : CoeffSpanProperties vk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (P : List (LocalPresentation vk K)) (p : ℕ) [CharP k p]
    (hp : p.Prime) [Algebra.EssFiniteType k K] (w : K → ℝ) (hw : ∀ y, 1 < w y → w y⁻¹ ≤ 1) :
    ∃ (m e : ℕ) (q : Fin m → K) (v : Fin e → K), IsSeparablyGenerated vk (Sum.elim q v) ∧
      Algebra.trdeg k K = (m + e : ℕ) ∧ (∀ a, q a ∈ invariantSet P) ∧ (∀ a, w (q a) ≤ 1) ∧
      (∀ a, w (v a) ≤ 1) ∧ AlgebraicIndependent (invariantField P) v := by
  classical
  set L := invariantField P
  obtain ⟨s, hs, hss⟩ := exists_separating_transcendenceBasis_invariantField hA P p hp
  let x : s → K := (↑)
  let b : s → Bool := fun i => decide (1 < w (x i))
  have hs' : IsTranscendenceBasis L (invertWhere x b) := isTranscendenceBasis_invertWhere x b hs
  have had : IntermediateField.adjoin L (Set.range (invertWhere x b)) =
      IntermediateField.adjoin L (s : Set K) := by
    rw [adjoin_range_invertWhere]; congr 1; ext z; simp [x]
  have hsep1 : Algebra.IsSeparable (IntermediateField.adjoin L (Set.range (invertWhere x b))) K := by
    rw [had]; exact hss
  obtain ⟨T, hTL, hTs⟩ := exists_finset_isSeparable_adjoin_union L _ hsep1
  obtain ⟨m, q, hqT, hqw, hqi, hqs⟩ := exists_algebraicIndependent_weight_le_one_separating (k := k) T w hw
  have hTL' : IntermediateField.adjoin k (T : Set K) ≤ L := IntermediateField.adjoin_le_iff.2 hTL
  let es := s.equivFin
  let v : Fin s.card → K := fun a => invertWhere x b (es.symm a)
  have hvi : AlgebraicIndependent L v := hs'.1.comp es.symm es.symm.injective
  set F := IntermediateField.adjoin k (Set.range (Sum.elim q v))
  have hqF : ∀ a, q a ∈ F := fun a => IntermediateField.subset_adjoin k _ ⟨Sum.inl a, rfl⟩
  have hvF : ∀ a, v a ∈ F := fun a => IntermediateField.subset_adjoin k _ ⟨Sum.inr a, rfl⟩
  have hFsep : Algebra.IsSeparable F K := by
    rw [← separableClosure.eq_top_iff, ← (IntermediateField.restrictScalars_injective k).eq_iff,
      IntermediateField.restrictScalars_top, eq_top_iff]
    have h1 : (separableClosure (IntermediateField.adjoin k ((T : Set K) ∪ Set.range (invertWhere x b))) K)
        = ⊤ :=
      (separableClosure.eq_top_iff _ _).2 hTs
    have h2 := (separableClosure_le_separableClosure_iff k K F
      (L := IntermediateField.adjoin k ((T : Set K) ∪ Set.range (invertWhere x b)))).2 (by
        rw [IntermediateField.adjoin_le_iff]
        rintro z (hz | ⟨i, rfl⟩)
        · apply (IntermediateField.mem_restrictScalars _).2
          apply (mem_separableClosure_iff).2
          refine isSeparable_of_le ?_ (hqs z (IntermediateField.subset_adjoin k _ hz))
          rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨a, rfl⟩; exact hqF a
        · apply le_restrictScalars_separableClosure F
          have : invertWhere x b i = v (es i) := by simp [v]
          rw [this]; exact hvF _)
    rw [h1, IntermediateField.restrictScalars_top] at h2
    exact h2
  refine ⟨m, s.card, q, v, fun f => hFsep.isSeparable' f, ?_, fun a => hTL' (hqT a), hqw, ?_, hvi⟩
  · have hqL : ∀ a, q a ∈ L := fun a => hTL' (hqT a)
    let qL : Fin m → L := fun a => ⟨q a, hqL a⟩
    have hqLi : AlgebraicIndependent k qL :=
      AlgebraicIndependent.of_comp L.val (by exact hqi)
    have hai := hqLi.sumElim_comp hvi
    have hai' : AlgebraicIndependent k (Sum.elim q v) := by
      have := hai.comp (Equiv.sumComm _ _) (Equiv.injective _)
      convert this using 1; ext (a | a) <;> rfl
    haveI := hFsep
    have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (Sum.elim q v))) K :=
      (IntermediateField.isAlgebraic_adjoin_iff_top).1 inferInstance
    have hIsTrBasis : IsTranscendenceBasis k (Sum.elim q v) :=
      hai'.isTranscendenceBasis_iff_isAlgebraic.2 halg
    have := hIsTrBasis.lift_cardinalMk_eq_trdeg
    simp at this
    rw [← this]; push_cast; rfl
  · intro a
    simp only [v, invertWhere]
    split_ifs with h
    · exact hw _ (by simpa [b] using h)
    · simpa [b] using h

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.InvariantFieldSeparatingBasis
