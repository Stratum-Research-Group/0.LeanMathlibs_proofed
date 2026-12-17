import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.PointwiseCalculus
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open Desingularization.Patching (Variable)
namespace Desingularization.SemistableReduction.Cubes.LogNorm
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

noncomputable def germFamilyOfDimLE (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (C : NormCalculus k) (h0 : CodimLeDimAddRank k) (n : ℕ) :
    GermFamilies.GermFamily.{u, u+1} where
  Fr := {Y : CubeSystem k // (Y.A ∅).effectiveDim ≤ n}
  n Y := (Y.1.A ∅).effectiveDim
  j Y := (Y.1.A ∅).rank
  cod Y m := (Y.1.A ∅).CodimLE m
  cod_dim Y := h0 _
  G Y := pointwiseCalculus L Fm C Y.1
  noPrinc _ _ _ _ _ h := h

theorem log_div_one_sub_log_div_one_le_iff {a b x : ℝ} (pa : 0 < a) (pb : 0 < b) (hx : 0 < x) :
    Real.log a / ((1 : ℕ) : ℝ) - Real.log b / ((1 : ℕ) : ℝ) ≤ Real.log x ↔ a ≤ x * b := by
  simp only [Nat.cast_one, div_one]
  rw [sub_le_iff_le_add, ← Real.log_mul hx.ne' pb.ne', Real.log_le_log_iff pa (mul_pos hx pb)]

theorem dim_frame_eq_dim_frame_empty (Fm : CubeTorusBallProperties k) (Y : CubeSystem k) (S : Finset Desingularization.Patching.Variable) : (Y.A S).effectiveDim = (Y.A ∅).effectiveDim :=
  (Fm.cubeProperties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).1

theorem rank_frame_eq_rank_frame_empty_add_card (Fm : CubeTorusBallProperties k) (Y : CubeSystem k) (S : Finset Desingularization.Patching.Variable) : (Y.A S).rank = (Y.A ∅).rank + S.card := by
  rw [(Fm.cubeProperties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).2.1, Fintype.card_coe,
    Finset.sdiff_empty]

theorem codim_frame_of_codim_frame_empty (Fm : CubeTorusBallProperties k) (Y : CubeSystem k) (S : Finset Desingularization.Patching.Variable) {m : ℕ} (h : (Y.A ∅).CodimLE m) :
    (Y.A S).CodimLE m :=
  (Fm.cubeProperties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).2.2.1 m h

theorem localRefinement_frame_empty (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (C : NormCalculus k) (h0 : CodimLeDimAddRank k) (n : ℕ) (Y : (germFamilyOfDimLE L Fm C h0 n).Fr) (H : (germFamilyOfDimLE L Fm C h0 n).WeakRelativeExtension Y) : (Y.1.A ∅).ExistsIdealSeeingOnRegion := by
  intro J a b I₀ x' x hJ ha hb hI hx' hxx hnear
  have H' : ∀ (J a b : StableQIdeal (Y.1.A ∅)) (x' x : ℝ) (s₀ : StableModel (Y.1.A ∅)), x' < x →
      (∀ w : LocusPoint (Y.1.A ∅), logNorm a w - logNorm b w ≤ x → w ∈ interior (dominatedLocus s₀ J ∩ dominatedLocus s₀ a ∩ dominatedLocus s₀ b)) →
      ∃ s : StableModel (Y.1.A ∅), dominatedLocus s J = Set.univ ∧
        ∀ w, logNorm a w - logNorm b w ≤ x' → w ∈ interior (dominatedLocus s (qIdealOfModel s₀) ∩ dominatedLocus s₀ (qIdealOfModel s)) := H
  let qJ : StableQIdeal (Y.1.A ∅) := ⟨(J, 1), hJ, one_pos⟩
  let qa : StableQIdeal (Y.1.A ∅) := ⟨(a, 1), ha, one_pos⟩
  let qb : StableQIdeal (Y.1.A ∅) := ⟨(b, 1), hb, one_pos⟩
  let s₀ : StableModel (Y.1.A ∅) := ⟨I₀, hI⟩
  have key : ∀ (w : LocusPoint (Y.1.A ∅)) (y : ℝ), 0 < y →
      (logNorm qa w - logNorm qb w ≤ Real.log y ↔ (Y.1.A ∅).idealNorm a w.1 ≤ y * (Y.1.A ∅).idealNorm b w.1) :=
    fun w y hy => log_div_one_sub_log_div_one_le_iff (idealNorm_pos L ha.1 w.2.1) (idealNorm_pos L hb.1 w.2.1) hy
  obtain ⟨s, hs, heq⟩ := H' qJ qa qb (Real.log x') (Real.log x) s₀
    (Real.log_lt_log hx' hxx) (by
      intro w hw
      have := (hasNeighborhoodOnLink_iff_mem_interior _ w).1 (hnear w.1 w.2 ((key w x (hx'.trans hxx)).1 hw))
      refine interior_mono ?_ this
      intro u hu
      exact ⟨⟨hu.1, hu.2.1⟩, hu.2.2⟩)
  refine ⟨s.1, s.2, fun w hw => ?_, fun w hw hle => ?_⟩
  · have : (⟨w, hw⟩ : LocusPoint (Y.1.A ∅)) ∈ dominatedLocus s qJ := by rw [hs]; trivial
    exact this
  · exact (hasNeighborhoodOnLink_iff_mem_interior _ ⟨w, hw⟩).2 (heq ⟨w, hw⟩ ((key ⟨w, hw⟩ x' hx').2 hle))

end Desingularization.SemistableReduction.Cubes.LogNorm
