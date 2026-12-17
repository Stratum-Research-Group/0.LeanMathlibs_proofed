import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.GluedPointsCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h0 : HasCodimLEEffectiveDimAddRank k) (n : ℕ)

theorem hasRelativeResolutionOnWall_of_hasRelativeExtensionOnWall (Y : (boundedDimSystems L Fm C h0 n).Fr) (H : (boundedDimSystems L Fm C h0 n).HasRelativeExtensionOnIrrationalWall Y) : (Y.1.A ∅).HasRelativeResolutionOnWall := by
  intro a₀ b₀ x₀ ha₀ hb₀ hx₀ J a b I₀ x' x hJ ha hb hI hx' hxx hnear
  let qa₀ : StableRationalIdeal (Y.1.A ∅) := ⟨(a₀, 1), ha₀, one_pos⟩
  let qb₀ : StableRationalIdeal (Y.1.A ∅) := ⟨(b₀, 1), hb₀, one_pos⟩
  have H' : ∀ (J a b : StableRationalIdeal (Y.1.A ∅)) (x' x : ℝ) (s₀ : StableIdeal (Y.1.A ∅)), x' < x →
      (∀ w : NormalizedTube (Y.1.A ∅), logNorm qa₀ w - logNorm qb₀ w = x₀ → logNorm a w - logNorm b w ≤ x →
        w ∈ interior (dominatedLocus s₀ J ∩ dominatedLocus s₀ a ∩ dominatedLocus s₀ b)) →
      ∃ s : StableIdeal (Y.1.A ∅), ∀ w, logNorm qa₀ w - logNorm qb₀ w = x₀ → w ∈ interior (dominatedLocus s J) ∧
        (logNorm a w - logNorm b w ≤ x' → w ∈ interior (dominatedLocus s (toRationalIdeal s₀) ∩ dominatedLocus s₀ (toRationalIdeal s))) := H qa₀ qb₀ x₀ hx₀
  have wall : ∀ w : NormalizedTube (Y.1.A ∅), logNorm qa₀ w - logNorm qb₀ w = (Y.1.A ∅).logIdealNorm a₀ w.1 - (Y.1.A ∅).logIdealNorm b₀ w.1 := fun w => by
    simp [logNorm, qa₀, qb₀]
  let qJ : StableRationalIdeal (Y.1.A ∅) := ⟨(J, 1), hJ, one_pos⟩
  let qa : StableRationalIdeal (Y.1.A ∅) := ⟨(a, 1), ha, one_pos⟩
  let qb : StableRationalIdeal (Y.1.A ∅) := ⟨(b, 1), hb, one_pos⟩
  let s₀ : StableIdeal (Y.1.A ∅) := ⟨I₀, hI⟩
  have key : ∀ (w : NormalizedTube (Y.1.A ∅)) (y : ℝ), 0 < y →
      (logNorm qa w - logNorm qb w ≤ Real.log y ↔ (Y.1.A ∅).idealNorm a w.1 ≤ y * (Y.1.A ∅).idealNorm b w.1) := fun w y hy =>
    log_div_one_sub_le_log_iff (idealNorm_pos L ha.1 w.2.1) (idealNorm_pos L hb.1 w.2.1) hy
  obtain ⟨s, hs⟩ := H' qJ qa qb (Real.log x') (Real.log x) s₀ (Real.log_lt_log hx' hxx) (by
    intro w hw₀ hw
    have := (near_iff_mem_interior _ w).1 (hnear w.1 ⟨w.2, (wall w).symm.trans hw₀⟩ ((key w x (hx'.trans hxx)).1 hw))
    refine interior_mono ?_ this
    intro u hu
    exact ⟨⟨hu.1, hu.2.1⟩, hu.2.2⟩)
  refine ⟨s.1, s.2, fun w hw => ?_, fun w hw hle => ?_⟩
  · exact (near_iff_mem_interior _ ⟨w, hw.1⟩).2 (hs ⟨w, hw.1⟩ ((wall _).trans hw.2)).1
  · exact (near_iff_mem_interior _ ⟨w, hw.1⟩).2 ((hs ⟨w, hw.1⟩ ((wall _).trans hw.2)).2 ((key ⟨w, hw.1⟩ x' hx').2 hle))

theorem hasRelativeExtension_of_hasRelativeResolution (Y : (boundedDimSystems L Fm C h0 n).Fr) (H : (Y.1.A ∅).HasRelativeResolution) : (boundedDimSystems L Fm C h0 n).HasRelativeExtension Y := by
  show ∀ (J a b : StableRationalIdeal (Y.1.A ∅)) (x' x : ℝ) (s₀ : StableIdeal (Y.1.A ∅)), x' < x →
      (∀ w : NormalizedTube (Y.1.A ∅), logNorm a w - logNorm b w ≤ x → w ∈ interior (dominatedLocus s₀ J ∩ dominatedLocus s₀ a ∩ dominatedLocus s₀ b)) →
      ∃ s : StableIdeal (Y.1.A ∅), dominatedLocus s J = Set.univ ∧
        ∀ w, logNorm a w - logNorm b w ≤ x' → w ∈ interior (dominatedLocus s (toRationalIdeal s₀) ∩ dominatedLocus s₀ (toRationalIdeal s))
  intro J a b x' x s₀ hx hs
  have hM : (0 : ℝ) < ((a.1.2 * b.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos a.2.2 b.2.2)
  obtain ⟨I, hI, h1, h2⟩ := H J.1.1 (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2) s₀.1
    (Real.exp (x' * ((a.1.2 * b.1.2 : ℕ) : ℝ))) (Real.exp (x * ((a.1.2 * b.1.2 : ℕ) : ℝ))) J.2.1
    (isStable_powIdeal C a.2.1 _) (isStable_powIdeal C b.2.1 _) s₀.2 (Real.exp_pos _)
    (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hx hM)) (fun w hw hle =>
      near_of_mem_interior _ _ (fun z hz => ⟨hz.1.1, (isDominatedAt_powIdeal_iff L C a.2.1 b.2.2).2 hz.1.2, (isDominatedAt_powIdeal_iff L C b.2.1 a.2.2).2 hz.2⟩)
        ⟨w, hw⟩ (hs ⟨w, hw⟩ ((logNorm_sub_le_iff L a b ⟨w, hw⟩ x).2 hle)))
  refine ⟨⟨I, hI⟩, Set.eq_univ_of_forall fun w => h1 w.1 w.2, fun w hw => ?_⟩
  exact mem_interior_of_near _ _ (fun z hz => hz) w (h2 w.1 w.2 ((logNorm_sub_le_iff L a b w x').1 hw))

theorem relativeExtensionOfIrrationalWall_boundedDimSystems (hS : ExistsCubeSystem k) (h8 : ResolutionOfRankSuccResolution k) : (boundedDimSystems L Fm C h0 n).RelativeExtensionOfIrrationalWall := by
  intro X m hc hW
  refine hasRelativeExtension_of_hasRelativeResolution L Fm C h0 n X (h8 _ m hc fun B hA hn hj hBc => ?_)
  obtain ⟨Y', e⟩ := hS B
  have hn' : (Y'.A ∅).effectiveDim ≤ n := by rw [e, hn]; exact X.2
  have := hasRelativeResolutionOnWall_of_hasRelativeExtensionOnWall L Fm C h0 n ⟨Y', hn'⟩ (hW ⟨Y', hn'⟩ (by show (Y'.A ∅).IsAdmissible; rw [e]; exact hA)
    (by show (Y'.A ∅).effectiveDim = (X.1.A ∅).effectiveDim; rw [e]; exact hn) (by show (Y'.A ∅).rank = (X.1.A ∅).rank + 1; rw [e]; exact hj)
    (by show (Y'.A ∅).HasCodimLE m; rw [e]; exact hBc))
  exact e ▸ this
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
