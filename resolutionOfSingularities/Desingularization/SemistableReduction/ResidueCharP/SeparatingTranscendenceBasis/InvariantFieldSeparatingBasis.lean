import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.InvariantFieldSeparatingBasis
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.InvariantFieldSeparatingBasis
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_isTranscendenceBasis_isSeparable_of_charZero [CharZero k] (P : List (LocalPresentation vk K)) [Algebra.EssFiniteType k K] :
    ∃ s : Finset K, IsTranscendenceBasis (invariantField P) ((↑) : s → K) ∧
      Algebra.IsSeparable (IntermediateField.adjoin (invariantField P) (s : Set K)) K := by
  have : CharZero (invariantField P) :=
    charZero_of_injective_algebraMap (algebraMap k (invariantField P)).injective
  have : Algebra.EssFiniteType (invariantField P) K := Algebra.EssFiniteType.of_comp (R := k) _ _
  exact exists_isTranscendenceBasis_and_isSeparable_of_perfectField (invariantField P) K

theorem exists_isSeparablyGenerated_of_isSeparable_adjoin [PerfectField k] (P : List (LocalPresentation vk K)) [Algebra.EssFiniteType k K]
    (hsb : ∃ s : Finset K, IsTranscendenceBasis (invariantField P) ((↑) : s → K) ∧
      Algebra.IsSeparable (IntermediateField.adjoin (invariantField P) (s : Set K)) K)
    (w : K → ℝ) (hw : ∀ y, 1 < w y → w y⁻¹ ≤ 1) :
    ∃ (m e : ℕ) (q : Fin m → K) (v : Fin e → K), IsSeparablyGenerated vk (Sum.elim q v) ∧
      Algebra.trdeg k K = (m + e : ℕ) ∧ (∀ a, q a ∈ invariantSet P) ∧ (∀ a, w (q a) ≤ 1) ∧
      (∀ a, w (v a) ≤ 1) ∧ AlgebraicIndependent (invariantField P) v := by
  classical
  set L := invariantField P
  obtain ⟨s, hs, hss⟩ := hsb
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
    have h1 : (separableClosure
        (IntermediateField.adjoin k ((T : Set K) ∪ Set.range (invertWhere x b))) K) = ⊤ :=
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
    have := hFsep
    have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (Sum.elim q v))) K :=
      (IntermediateField.isAlgebraic_adjoin_iff_top).1 inferInstance
    have hTranscendenceBasis : IsTranscendenceBasis k (Sum.elim q v) :=
      hai'.isTranscendenceBasis_iff_isAlgebraic.2 halg
    have := hTranscendenceBasis.lift_cardinalMk_eq_trdeg
    simp at this
    rw [← this]; push_cast; rfl
  · intro a
    simp only [v, invertWhere]
    split_ifs with h
    · exact hw _ (by simpa [b] using h)
    · simpa [b] using h

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.InvariantFieldSeparatingBasis

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem invariantFieldSeparatingBasis_of_charZero [CharZero k] (hA : CoeffSpanProperties vk) : InvariantFieldSeparatingBasis vk := by
  intro K _ _ P η hη hfin
  have hw : ∀ y, 1 < η.v y → η.v y⁻¹ ≤ 1 := by
    intro y hy
    have hR : ∀ z : K, z ∈ η.R := fun z => by rw [hη]; trivial
    by_cases h0 : y = 0
    · subst h0
      have h00 := η.mul 0 (hR 0) 0 (hR 0)
      rw [mul_zero] at h00
      nlinarith [η.nonneg 0]
    · have h1 := η.mul y (hR y) y⁻¹ (hR _)
      rw [mul_inv_cancel₀ h0, η.one] at h1
      have hpos : 0 ≤ η.v y⁻¹ := η.nonneg _
      nlinarith
  obtain ⟨m, e, q, v, hsep, htr, hqf, hqw, hvw, hvi⟩ :=
    InvariantFieldSeparatingBasis.exists_isSeparablyGenerated_of_isSeparable_adjoin P (InvariantFieldSeparatingBasis.exists_isTranscendenceBasis_isSeparable_of_charZero P) η.v hw
  obtain ⟨l, hl, hli⟩ := InvariantFieldSeparatingBasis.exists_list_algebraicIndependent_expansionOfList hA P v hvi
  exact ⟨m, e, q, v, hsep, htr, fun p hp a => hqf a p hp, hqw, hvw, l, hl, hli⟩

theorem invariantFieldSeparatingBasis_of_perfectBaseField [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hA : CoeffSpanProperties vk) : InvariantFieldSeparatingBasis vk := by
  rcases CharP.exists' k with h0 | ⟨p, hp, hc⟩
  · exact invariantFieldSeparatingBasis_of_charZero vk hA
  · exact invariantFieldSeparatingBasis_of_coeffSpanProperties vk p hA

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
