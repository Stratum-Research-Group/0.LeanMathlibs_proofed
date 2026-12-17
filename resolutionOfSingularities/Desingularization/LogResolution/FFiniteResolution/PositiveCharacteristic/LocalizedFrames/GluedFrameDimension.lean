import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.PullbackRationalIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

noncomputable def boundedDimSystems (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h0 : HasCodimLEEffectiveDimAddRank k) (n : ℕ) :
    CubeVariables.FrameFamily.{u, u+1} where
  Fr := {Y : CubeSystem k // (Y.A ∅).effectiveDim ≤ n}
  n Y := (Y.1.A ∅).effectiveDim
  j Y := (Y.1.A ∅).rank
  cod Y m := (Y.1.A ∅).HasCodimLE m
  cod_dim Y := h0 _
  G Y := toPointwiseCalculus L Fm C Y.1
  noPrinc _ _ _ _ _ h := h
  adm Y := (Y.1.A ∅).IsAdmissible

theorem log_div_one_sub_le_log_iff {a b x : ℝ} (pa : 0 < a) (pb : 0 < b) (hx : 0 < x) :
    Real.log a / ((1 : ℕ) : ℝ) - Real.log b / ((1 : ℕ) : ℝ) ≤ Real.log x ↔ a ≤ x * b := by
  simp only [Nat.cast_one, div_one]
  rw [sub_le_iff_le_add, ← Real.log_mul hx.ne' pb.ne', Real.log_le_log_iff pa (mul_pos hx pb)]

theorem effectiveDim_frame_eq (Fm : FamilyProperties k) (Y : CubeSystem k) (S : Finset Variable) : (Y.A S).effectiveDim = (Y.A ∅).effectiveDim :=
  (Fm.cubeProperties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).1

theorem rank_frame_eq_add_card (Fm : FamilyProperties k) (Y : CubeSystem k) (S : Finset Variable) : (Y.A S).rank = (Y.A ∅).rank + S.card := by
  rw [(Fm.cubeProperties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).2.1, Fintype.card_coe,
    Finset.sdiff_empty]

theorem codim_frame_of_codim_frame_empty (Fm : FamilyProperties k) (Y : CubeSystem k) (S : Finset Variable) {m : ℕ} (h : (Y.A ∅).HasCodimLE m) :
    (Y.A S).HasCodimLE m :=
  (Fm.cubeProperties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).2.2.1 m h

theorem relativeResolution_frame_empty_of_glued (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h0 : HasCodimLEEffectiveDimAddRank k) (n : ℕ) (Y : (boundedDimSystems L Fm C h0 n).Fr) (H : (boundedDimSystems L Fm C h0 n).HasRelativeExtension Y) : (Y.1.A ∅).HasRelativeResolution := by
  intro J a b I₀ x' x hJ ha hb hI hx' hxx hnear
  have H' : ∀ (J a b : StableRationalIdeal (Y.1.A ∅)) (x' x : ℝ) (s₀ : StableIdeal (Y.1.A ∅)), x' < x →
      (∀ w : NormalizedTube (Y.1.A ∅), logNorm a w - logNorm b w ≤ x →
        w ∈ interior (dominatedLocus s₀ J ∩ dominatedLocus s₀ a ∩ dominatedLocus s₀ b)) →
      ∃ s : StableIdeal (Y.1.A ∅), dominatedLocus s J = Set.univ ∧
        ∀ w, logNorm a w - logNorm b w ≤ x' → w ∈ interior (dominatedLocus s (toRationalIdeal s₀) ∩ dominatedLocus s₀ (toRationalIdeal s)) := H
  let qJ : StableRationalIdeal (Y.1.A ∅) := ⟨(J, 1), hJ, one_pos⟩
  let qa : StableRationalIdeal (Y.1.A ∅) := ⟨(a, 1), ha, one_pos⟩
  let qb : StableRationalIdeal (Y.1.A ∅) := ⟨(b, 1), hb, one_pos⟩
  let s₀ : StableIdeal (Y.1.A ∅) := ⟨I₀, hI⟩
  have key : ∀ (w : NormalizedTube (Y.1.A ∅)) (y : ℝ), 0 < y →
      (logNorm qa w - logNorm qb w ≤ Real.log y ↔ (Y.1.A ∅).idealNorm a w.1 ≤ y * (Y.1.A ∅).idealNorm b w.1) :=
    fun w y hy => log_div_one_sub_le_log_iff (idealNorm_pos L ha.1 w.2.1) (idealNorm_pos L hb.1 w.2.1) hy
  obtain ⟨s, hs, heq⟩ := H' qJ qa qb (Real.log x') (Real.log x) s₀ (Real.log_lt_log hx' hxx) (by
    intro w hw
    have h1 := (near_iff_mem_interior _ w).1 (hnear w.1 w.2 ((key w x (hx'.trans hxx)).1 hw))
    refine interior_mono ?_ h1
    intro u hu
    exact ⟨⟨hu.1, hu.2.1⟩, hu.2.2⟩)
  refine ⟨s.1, s.2, fun w hw => ?_, fun w hw hle => ?_⟩
  · have h2 : (⟨w, hw⟩ : NormalizedTube (Y.1.A ∅)) ∈ dominatedLocus s qJ := by rw [hs]; trivial
    exact h2
  · exact (near_iff_mem_interior _ ⟨w, hw⟩).2 (heq ⟨w, hw⟩ ((key ⟨w, hw⟩ x' hx').2 hle))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
