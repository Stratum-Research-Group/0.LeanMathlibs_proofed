import Desingularization.SemistableReduction.LocalDominatingModels.GermFamily
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.PointwiseCalculus
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open Desingularization.Patching (Variable)
namespace Desingularization.SemistableReduction.Cubes.LogNorm
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

noncomputable def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.germFamilyOfDimLE (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h0 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CodimLeDimAddRank k) (n : ℕ) :
    GermFamilies.GermFamily.{u, u+1} where
  Fr := {Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k // (Y.A ∅).effectiveDim ≤ n}
  n Y := (Y.1.A ∅).effectiveDim
  j Y := (Y.1.A ∅).rank
  cod Y m := (Y.1.A ∅).CodimLE m
  cod_dim Y := h0 _
  G Y := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y.1
  noPrinc _ _ _ _ _ h := h

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dim_frame_eq_dim_frame_empty (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k) (S : Finset Desingularization.Patching.Variable) : (Y.A S).effectiveDim = (Y.A ∅).effectiveDim :=
  (Fm.cubeProperties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.rank_frame_eq_rank_frame_empty_add_card (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k) (S : Finset Desingularization.Patching.Variable) : (Y.A S).rank = (Y.A ∅).rank + S.card := by
  rw [(Fm.cubeProperties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).2.1, Fintype.card_coe,
    Finset.sdiff_empty]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.codim_frame_of_codim_frame_empty (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k) (S : Finset Desingularization.Patching.Variable) {m : ℕ} (h : (Y.A ∅).CodimLE m) :
    (Y.A S).CodimLE m :=
  (Fm.cubeProperties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).2.2.1 m h

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.localRefinement_frame_empty (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h0 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CodimLeDimAddRank k) (n : ℕ) (Y : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.germFamilyOfDimLE L Fm C h0 n).Fr) (H : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.germFamilyOfDimLE L Fm C h0 n).WeakRelativeExtension Y) : (Y.1.A ∅).ExistsIdealSeeingOnRegion := by
  intro J a b I₀ x' x hJ ha hb hI hx' hxx hnear
  have H' : ∀ (J a b : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.1.A ∅)) (x' x : ℝ) (s₀ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel (Y.1.A ∅)), x' < x →
      (∀ w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.1.A ∅), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm a w - _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm b w ≤ x → w ∈ interior (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s₀ J ∩ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s₀ a ∩ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s₀ b)) →
      ∃ s : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel (Y.1.A ∅), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s J = Set.univ ∧
        ∀ w, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm a w - _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm b w ≤ x' → w ∈ interior (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.qIdealOfModel s₀) ∩ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s₀ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.qIdealOfModel s)) := H
  let qJ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.1.A ∅) := ⟨(J, 1), hJ, one_pos⟩
  let qa : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.1.A ∅) := ⟨(a, 1), ha, one_pos⟩
  let qb : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.1.A ∅) := ⟨(b, 1), hb, one_pos⟩
  let s₀ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableModel (Y.1.A ∅) := ⟨I₀, hI⟩
  have key : ∀ (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.1.A ∅)) (y : ℝ), 0 < y →
      (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm qa w - _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm qb w ≤ Real.log y ↔ (Y.1.A ∅).idealNorm a w.1 ≤ y * (Y.1.A ∅).idealNorm b w.1) :=
    fun w y hy => log_div_one_sub_log_div_one_le_iff (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pos L ha.1 w.2.1) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pos L hb.1 w.2.1) hy
  obtain ⟨s, hs, heq⟩ := H' qJ qa qb (Real.log x') (Real.log x) s₀
    (Real.log_lt_log hx' hxx) (by
      intro w hw
      have := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.hasNeighborhoodOnLink_iff_mem_interior _ w).1 (hnear w.1 w.2 ((key w x (hx'.trans hxx)).1 hw))
      refine interior_mono ?_ this
      intro u hu
      exact ⟨⟨hu.1, hu.2.1⟩, hu.2.2⟩)
  refine ⟨s.1, s.2, fun w hw => ?_, fun w hw hle => ?_⟩
  · have : (⟨w, hw⟩ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.1.A ∅)) ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dominatedLocus s qJ := by rw [hs]; trivial
    exact this
  · exact (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.hasNeighborhoodOnLink_iff_mem_interior _ ⟨w, hw⟩).2 (heq ⟨w, hw⟩ ((key ⟨w, hw⟩ x' hx').2 hle))

end Desingularization.SemistableReduction.Cubes.LogNorm
