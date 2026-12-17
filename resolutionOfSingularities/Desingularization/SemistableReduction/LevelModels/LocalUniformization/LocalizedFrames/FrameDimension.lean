import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PointwiseModelSystem
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex)
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

noncomputable def familyOfDimLE (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (h0 : HasCodimDimAddRank vk) (n : ℕ) :
    ValuationSpaceFamilies.FamilyOfValuationSpaces.{u, u+1} where
  Fr := {Y : CubeSystem vk // (Y.A ∅).degreeZeroTrdeg ≤ n}
  n Y := (Y.1.A ∅).degreeZeroTrdeg
  j Y := (Y.1.A ∅).rank
  cod Y m := (Y.1.A ∅).CodimLE m
  cod_dim Y := h0 _
  G Y := toPointwiseModelSystem L Fm C Y.1
  noPrinc _ _ _ _ _ h := h

theorem log_div_one_sub_log_div_one_le_log_iff {a b x : ℝ} (pa : 0 < a) (pb : 0 < b) (hx : 0 < x) :
    Real.log a / ((1 : ℕ) : ℝ) - Real.log b / ((1 : ℕ) : ℝ) ≤ Real.log x ↔ a ≤ x * b := by
  simp only [Nat.cast_one, div_one]
  rw [sub_le_iff_le_add, ← Real.log_mul hx.ne' pb.ne', Real.log_le_log_iff pa (mul_pos hx pb)]

theorem frame_dim_eq (Fm : CubeFamilyProperties vk) (Y : CubeSystem vk) (S : Finset VariableIndex) : (Y.A S).degreeZeroTrdeg = (Y.A ∅).degreeZeroTrdeg :=
  (Fm.cube_properties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).1

theorem frame_rank_eq_add_card (Fm : CubeFamilyProperties vk) (Y : CubeSystem vk) (S : Finset VariableIndex) : (Y.A S).rank = (Y.A ∅).rank + S.card := by
  rw [(Fm.cube_properties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).2.1, Fintype.card_coe, Finset.sdiff_empty]

theorem frame_codim_of_codim_empty (Fm : CubeFamilyProperties vk) (Y : CubeSystem vk) (S : Finset VariableIndex) {m : ℕ} (h : (Y.A ∅).CodimLE m) : (Y.A S).CodimLE m :=
  (Fm.cube_properties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).2.2.1 m h

theorem extensionProperty_frame_empty (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (h0 : HasCodimDimAddRank vk) (n : ℕ) (Y : (familyOfDimLE L Fm C h0 n).Fr) (H : (familyOfDimLE L Fm C h0 n).RelativeExtensionProperty Y) : (Y.1.A ∅).ExtendsEquivalenceOnSector := by
  intro J a b I₀ x' x hJ ha hb hI hx' hxx hnear
  have H' : ∀ (J a b : StableRationalIdeal (Y.1.A ∅)) (x' x : ℝ) (s₀ : StableModel (Y.1.A ∅)), x' < x →
      (∀ w : NormalizedTubeSpace (Y.1.A ∅), logNorm a w - logNorm b w ≤ x → w ∈ interior (dominanceLocus s₀ J ∩ dominanceLocus s₀ a ∩ dominanceLocus s₀ b)) →
      ∃ s : StableModel (Y.1.A ∅), dominanceLocus s J = Set.univ ∧
        ∀ w, logNorm a w - logNorm b w ≤ x' → w ∈ interior (dominanceLocus s (toRationalIdeal s₀) ∩ dominanceLocus s₀ (toRationalIdeal s)) := H
  let qJ : StableRationalIdeal (Y.1.A ∅) := ⟨(J, 1), hJ, one_pos⟩
  let qa : StableRationalIdeal (Y.1.A ∅) := ⟨(a, 1), ha, one_pos⟩
  let qb : StableRationalIdeal (Y.1.A ∅) := ⟨(b, 1), hb, one_pos⟩
  let s₀ : StableModel (Y.1.A ∅) := ⟨I₀, hI⟩
  have key : ∀ (w : NormalizedTubeSpace (Y.1.A ∅)) (y : ℝ), 0 < y →
      (logNorm qa w - logNorm qb w ≤ Real.log y ↔ (Y.1.A ∅).idealNorm a w.1 ≤ y * (Y.1.A ∅).idealNorm b w.1) := fun w y hy =>
    log_div_one_sub_log_div_one_le_log_iff (idealNorm_pos L ha.1 w.2.1) (idealNorm_pos L hb.1 w.2.1) hy
  obtain ⟨s, hs, heq⟩ := H' qJ qa qb (Real.log x') (Real.log x) s₀ (Real.log_lt_log hx' hxx) (by
    intro w hw
    have := (hasNormalizedTubeNeighborhood_iff_mem_interior _ w).1 (hnear w.1 w.2 ((key w x (hx'.trans hxx)).1 hw))
    refine interior_mono ?_ this
    intro u hu
    exact ⟨⟨hu.1, hu.2.1⟩, hu.2.2⟩)
  refine ⟨s.1, s.2, fun w hw => ?_, fun w hw hle => ?_⟩
  · have : (⟨w, hw⟩ : NormalizedTubeSpace (Y.1.A ∅)) ∈ dominanceLocus s qJ := by rw [hs]; trivial
    exact this
  · exact (hasNormalizedTubeNeighborhood_iff_mem_interior _ ⟨w, hw⟩).2 (heq ⟨w, hw⟩ ((key ⟨w, hw⟩ x' hx').2 hle))

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
