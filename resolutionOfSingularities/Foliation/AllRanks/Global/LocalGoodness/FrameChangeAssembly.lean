import Foliation.AllRanks.Global.LocalGoodness.FrameChangeFields
import Foliation.AllRanks.Global.LocalGoodness.InvertiblePi

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Statements

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def FrameChangeUnitsOffResidualLocus : Prop :=
  FoliationSetting K F X π → ∀ (ff ff₁ : FrameData K F X π) (S : FrameChangeData K F X π ff ff₁),
    ∀ R ∈ ff₁.Vξ, ¬ ff.IsOverResidualLocus R →
    (∀ l : Fin S.numCoords, IsUnitIn R (ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.castAdd S.nonunitIndices.card l)))) ∧
    ∀ j : Fin S.nonunitIndices.card, IsUnitIn R (ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.natAdd S.numCoords j)) ^ ff.rootDegree /
      ff.equations (S.nonunitIndices.equivFin.symm j) ^ S.innerRootDegree)

end Statements

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem isOpenIn_of_isFrameOpenIn (ff₁ : FrameData K F X π) {W₂ V₂ : Model k K} (h : ff₁.IsFrameOpenIn W₂ V₂) :
    IsOpenSubspace V₂ W₂ := by
  rcases Set.eq_empty_or_nonempty ff₁.residualLocus with hB | hB
  · obtain ⟨hW, hO⟩ := h.2 hB
    rw [hW]; exact isOpenIn_trans' hO ff₁.isOpenIn_adaptedNbhd
  · exact (h.1 hB).2.1

theorem mem_adaptedNbhd_of_isFrameOpenIn (ff₁ : FrameData K F X π) {W₂ V₂ : Model k K} (h : ff₁.IsFrameOpenIn W₂ V₂)
    {R : Subalgebra k K} (hR : R ∈ V₂) (hn : ¬ ff₁.IsOverResidualLocus R) : R ∈ ff₁.Vξ := by
  rcases Set.eq_empty_or_nonempty ff₁.residualLocus with hB | hB
  · exact (h.2 hB).2.1 hR
  · exact (h.1 hB).2.2 R hR hn

theorem not_isOverResidualLocus_of_residualLocus_eq_empty (ff : FrameData K F X π) (hB : ff.residualLocus = ∅) {W₂ : Model k K}
    (hBM : IsFrameBlowupModel ff.model ff.β W₂) {R : Subalgebra k K} (hR : R ∈ W₂) : ¬ ff.IsOverResidualLocus R := by
  obtain ⟨J, -, rfl⟩ := hBM
  obtain ⟨R₀, hR₀, j, -, -, A, -, -, hdom⟩ := hR
  intro hO
  apply hO
  apply Submodule.subset_span
  refine ⟨R₀, hR₀, hdom, one_mem _, fun R' hR'W _ hξ hV => ?_⟩
  have hmem : R' ∈ ff.residualLocus := ⟨⟨hR'W, hξ⟩, hV⟩
  rw [hB] at hmem
  exact absurd hmem (Set.notMem_empty _)

theorem frameChange_isFrameOpen (ff ff₁ : FrameData K F X π) {W₂ V₂ : Model k K} (h1 : ff₁.IsFrameOpenIn W₂ V₂)
    (hBM : IsFrameBlowupModel ff.model ff.β W₂) (hV : ∀ R ∈ V₂, ¬ ff.IsOverResidualLocus R → R ∈ ff.Vξ) : ff.IsFrameOpen V₂ := by
  have hO := isOpenIn_of_isFrameOpenIn ff₁ h1
  rcases Set.eq_empty_or_nonempty ff.residualLocus with hB | hB
  · refine ⟨ff.model, fun hne => absurd hne (by rw [hB]; exact Set.not_nonempty_empty), fun _ => ⟨rfl, ?_⟩⟩
    exact ⟨fun R hR => hV R hR (not_isOverResidualLocus_of_residualLocus_eq_empty ff hB hBM (hO.1 hR)), hO.2⟩
  · exact ⟨W₂, fun _ => ⟨hBM, hO, hV⟩, fun h => absurd hB (by rw [h]; exact Set.not_nonempty_empty)⟩

theorem frameChange_isFrameList (hsupp : FrameChangeUnitsOffResidualLocus K F X π) (hS : FoliationSetting K F X π) (ff ff₁ : FrameData K F X π)
    (S : FrameChangeData K F X π ff ff₁) {W₂ V₂ : Model k K} (La₂ : DivisorList k K)
    (h1 : ff₁.IsFrameOpenIn W₂ V₂) (hL₂ : IsFrameList ff₁ V₂ La₂) (hBM : IsFrameBlowupModel ff.model ff.β W₂)
    (hV : ∀ R ∈ V₂, ¬ ff.IsOverResidualLocus R → R ∈ ff.Vξ) : IsFrameList ff V₂ (frameChangeList K F X π S La₂) := by
  have hO := isOpenIn_of_isFrameOpenIn ff₁ h1
  have hm1 : 0 < S.innerRootDegree := S.innerRootDegree_eq ▸ ff₁.rootDegree_pos
  refine ⟨frameChange_isFrameOpen ff ff₁ h1 hBM hV, fun a => ?_⟩
  cases a using Fin.addCases with
  | left a =>
    obtain ⟨hC, hZ, he⟩ := hL₂.2 a
    simp only [frameChangeList, DivisorList.concat, Fin.append_left]
    exact ⟨hC, fun R hR hn => hZ R hR (fun h => hn (S.isOverResidualLocus_of_isFrameOpenIn hS h1 hR h)), he⟩
  | right b =>
    cases b using Fin.addCases with
    | left l =>
      simp only [frameChangeList, DivisorList.concat, Fin.append_right, Fin.append_left]
      exact ⟨isCartierOn_principalDivisor hO (ff₁.equations_ne_zero _), fun R hR hn => isDivisorZeroAt_principalDivisor_of_isUnitIn
        ((hsupp hS ff ff₁ S R (mem_adaptedNbhd_of_isFrameOpenIn ff₁ h1 hR (fun h => hn (S.isOverResidualLocus_of_isFrameOpenIn hS h1 hR h))) hn).1 l), hm1⟩
    | right j =>
      simp only [frameChangeList, DivisorList.concat, Fin.append_right]
      exact ⟨isCartierOn_principalDivisor hO (div_ne_zero (pow_ne_zero _ (ff₁.equations_ne_zero _))
          (pow_ne_zero _ (ff.equations_ne_zero _))), fun R hR hn => isDivisorZeroAt_principalDivisor_of_isUnitIn
        ((hsupp hS ff ff₁ S R (mem_adaptedNbhd_of_isFrameOpenIn ff₁ h1 hR (fun h => hn (S.isOverResidualLocus_of_isFrameOpenIn hS h1 hR h))) hn).2 j),
        Nat.mul_pos ff.rootDegree_pos hm1⟩

noncomputable def frameChangeEquations {ff ff₁ : FrameData K F X π} (S : FrameChangeData K F X π ff ff₁) {La₂ : DivisorList k K}
    (h₂ : Fin La₂.length → K) : Fin (frameChangeList K F X π S La₂).length → K :=
  @Fin.append La₂.length (S.numCoords + S.nonunitIndices.card) K h₂ (@Fin.append S.numCoords S.nonunitIndices.card K
    (fun l => ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.castAdd S.nonunitIndices.card l)))
    (fun j => ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.natAdd S.numCoords j)) ^ ff.rootDegree / ff.equations (S.nonunitIndices.equivFin.symm j) ^ S.innerRootDegree))

theorem frameChange_isTrivializedAffine (ff ff₁ : FrameData K F X π) (S : FrameChangeData K F X π ff ff₁) {V₂ : Model k K}
    {La₂ : DivisorList k K} {A : Subalgebra k K} {h₂ : Fin La₂.length → K} (htr₂ : IsTrivializedAffine V₂ La₂ A h₂) :
    IsTrivializedAffine V₂ (frameChangeList K F X π S La₂) A (frameChangeEquations S h₂) := by
  refine ⟨htr₂.1, htr₂.2.1, fun a => ?_⟩
  cases a using Fin.addCases with
  | left a =>
    simp only [frameChangeEquations, frameChangeList, DivisorList.concat, Fin.append_left]
    exact htr₂.2.2 a
  | right b =>
    cases b using Fin.addCases with
    | left l =>
      simp only [frameChangeEquations, frameChangeList, DivisorList.concat, Fin.append_left, Fin.append_right]
      exact ⟨ff₁.equations_ne_zero _, fun R' _ => rfl⟩
    | right j =>
      simp only [frameChangeEquations, frameChangeList, DivisorList.concat, Fin.append_right]
      exact ⟨div_ne_zero (pow_ne_zero _ (ff₁.equations_ne_zero _)) (pow_ne_zero _ (ff.equations_ne_zero _)), fun R' _ => rfl⟩

theorem frameChange_kummerField_le (ff ff₁ : FrameData K F X π) (S : FrameChangeData K F X π ff ff₁) {La₂ : DivisorList k K}
    (h₂ : Fin La₂.length → K) :
    KummerCharts.kummerField K (toEFamily ff₁.equations) ff₁.rootDegree (toEFamily h₂) La₂.order ≤
      KummerCharts.kummerField K (toEFamily ff.equations) ff.rootDegree (toEFamily (frameChangeEquations S h₂)) (frameChangeList K F X π S La₂).order := by
  apply kummerField_le_of_roots K (toEFamily ff.equations) ff.rootDegree ff.roots ff.roots_pow ff.roots_ne_zero
  · intro a
    refine ⟨(Fin.castAdd (S.numCoords + S.nonunitIndices.card) a : Fin (La₂.length + (S.numCoords + S.nonunitIndices.card))), ?_, ?_⟩
    · simp [toEFamily, frameChangeEquations, Fin.append_left]
    · simp [frameChangeList, DivisorList.concat, Fin.append_left]
  · intro i
    obtain ⟨i₀, rfl⟩ : ∃ i₀, i = Fin.cast S.innerNumEquations_eq.symm i₀ := ⟨Fin.cast S.innerNumEquations_eq i, by ext; simp⟩
    cases i₀ using Fin.addCases with
    | left l =>
      refine Or.inl ⟨(Fin.natAdd La₂.length (Fin.castAdd S.nonunitIndices.card l) : Fin (La₂.length + (S.numCoords + S.nonunitIndices.card))), ?_, ?_⟩
      · simp [toEFamily, frameChangeEquations, Fin.append_left, Fin.append_right]
      · simp [frameChangeList, DivisorList.concat, Fin.append_left, Fin.append_right, S.innerRootDegree_eq]
    | right j =>
      refine Or.inr ⟨(S.nonunitIndices.equivFin.symm j : Fin ff.numEquations), (Fin.natAdd La₂.length (Fin.natAdd S.numCoords j) : Fin (La₂.length + (S.numCoords + S.nonunitIndices.card))), ?_, ?_⟩
      · simp [toEFamily, frameChangeEquations, Fin.append_right, S.innerRootDegree_eq]
      · simp [frameChangeList, DivisorList.concat, Fin.append_right, S.innerRootDegree_eq]

theorem frameChange_isListedPiece_of_units (hKD : TrivializedAffineKummerData K F X π) (hsupp : FrameChangeUnitsOffResidualLocus K F X π)
    (hL0a : ListedPieceOfGoodStarCover K F X π) (hg1 : GoodStarFinerCover K F X π) : ListedPieceChangeOfFrame K F X π := by
  intro hS ff ff₁ S W₂ V₂ La₂ h1 hP₂ hBM hV
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hL := frameChange_isFrameList hsupp hS ff ff₁ S La₂ h1 hP₂.1 hBM hV
  refine ⟨hL.1, hL, hL0a hS ff V₂ _ hL (fun R hR => ?_)⟩
  obtain ⟨A, h₂, htr₂, hRA⟩ := exists_trivialisedAffine (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k) ff₁ hP₂.1 hR
  have htr := frameChange_isTrivializedAffine ff ff₁ S htr₂
  refine ⟨A, frameChangeEquations S h₂, htr, hRA, ?_⟩
  have hKD₁ := hKD hS ff₁ V₂ La₂ A h₂ hP₂.1 htr₂
  have hKD₂ := hKD hS ff V₂ _ A _ hL htr
  have hadm₁ := KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (piGens K X π A) _ _ _ _ hKD₁ (piGens_subset K X π A)
  have hadm₂ := KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (piGens K X π A) _ _ _ _ hKD₂ (piGens_subset K X π A)
  let N : InvariantIdeals.EtaleNeighborhood K V₂ := ⟨A, Statement.mapToExtension K A, htr₂.1, htr₂.2.1, le_refl _, InvariantIdeals.isEtaleInclusion_refl _,
    (Local.Uniformization.toE_fg_isIntegrallyClosed_of_isChart htr₂.1).2.2.2⟩
  have hfr : InvariantIdeals.fractionFieldIn (frameKummerChart ff₁ A La₂ h₂) ≤
      InvariantIdeals.fractionFieldIn (frameKummerChart ff A (frameChangeList K F X π S La₂) (frameChangeEquations S h₂)) := by
    intro x hx
    rw [frameKummerChart, KummerCharts.mem_fractionFieldIn_kummerChart_iff K _ _ _ _ _ _ hKD₁] at hx
    rw [frameKummerChart, KummerCharts.mem_fractionFieldIn_kummerChart_iff K _ _ _ _ _ _ hKD₂]
    exact frameChange_kummerField_le ff ff₁ S h₂ hx
  exact (hg1 hS V₂ (pull_invertible_of_isFrameOpen hS ff hL.1) N _ _ hadm₁ hadm₂ hfr (hP₂.2 A h₂ htr₂)).1

end Foliation.AllRanks.Global.LocalGoodness
